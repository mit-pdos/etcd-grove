package leasehttpclientdo

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/url"
	"os"
	"os/exec"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	"go.etcd.io/etcd/server/v3/lease"
	"go.etcd.io/etcd/server/v3/lease/leasehttp"
)

// ---------------------------------------------------------------------------------------------
// Helpers.

func listen(t *testing.T, h http.Handler) string {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	srv := &http.Server{Handler: h}
	go srv.Serve(l)
	t.Cleanup(func() { srv.Close() })
	return l.Addr().String()
}

func body() io.Reader { return bytes.NewBuffer([]byte{8, 1}) }

// chain lists the dynamic types of err's Unwrap chain.
func chain(err error) string {
	var ts []string
	for e := err; e != nil; e = errors.Unwrap(e) {
		ts = append(ts, fmt.Sprintf("%T", e))
	}
	return strings.Join(ts, " > ")
}

// checkErr: the error arm of doResp, as Go measures it: a *url.Error, Error() returns, and
// errors.Is(err, lease.ErrLeaseNotFound) returns false without panicking.
func checkErr(t *testing.T, name string, resp *http.Response, err error) {
	t.Helper()
	if (resp == nil) == (err == nil) {
		t.Fatalf("%s: resp %v and err %v: not exactly one", name, resp != nil, err)
	}
	if err == nil {
		t.Fatalf("%s: expected an error, got status %d", name, resp.StatusCode)
	}
	var ue *url.Error
	if !errors.As(err, &ue) {
		t.Fatalf("%s: not a *url.Error: %T", name, err)
	}
	if errors.Is(err, lease.ErrLeaseNotFound) {
		t.Fatalf("%s: errors.Is(err, ErrLeaseNotFound) is true", name)
	}
	t.Logf("%-34s err %q  [%s]  Is(Canceled)=%v Is(DeadlineExceeded)=%v Is(NoLeader)=%v", name, err.Error(), chain(err),
		errors.Is(err, context.Canceled), errors.Is(err, context.DeadlineExceeded), errors.Is(err, rpctypes.ErrGRPCNoLeader))
}

// cancellableContext: etcd's (server/etcdserver/api/v3rpc/interceptor.go:270-305), copied: Err
// returns the stored reason (ErrGRPCNoLeader from monitorLeader) once cancelled.
type cancellableContext struct {
	context.Context
	lock         sync.RWMutex
	cancel       context.CancelFunc
	cancelReason error
}

func newCancellableContext(parent context.Context) *cancellableContext {
	ctx, cancel := context.WithCancel(parent)
	return &cancellableContext{Context: ctx, cancel: cancel}
}

func (c *cancellableContext) Cancel(reason error) {
	c.lock.Lock()
	c.cancelReason = reason
	c.lock.Unlock()
	c.cancel()
}

func (c *cancellableContext) Err() error {
	c.lock.RLock()
	defer c.lock.RUnlock()
	if c.cancelReason != nil {
		return c.cancelReason
	}
	return c.Context.Err()
}

// ---------------------------------------------------------------------------------------------
// Claims of the axiom, measured.

// TestRedirects: a 3xx is returned as it is, its Location never requested; without Location the
// same; an unparsable Location is a *url.Error and no response. Never both a response and an error.
func TestRedirects(t *testing.T) {
	var target atomic.Int32
	mux := http.NewServeMux()
	for _, st := range []int{301, 302, 303, 307, 308} {
		st := st
		mux.HandleFunc(fmt.Sprintf("/r%d", st), func(w http.ResponseWriter, r *http.Request) {
			io.ReadAll(r.Body)
			w.Header().Set("Location", "/target")
			w.WriteHeader(st)
			io.WriteString(w, "redirect body")
		})
	}
	mux.HandleFunc("/noloc", func(w http.ResponseWriter, r *http.Request) {
		w.WriteHeader(302)
		io.WriteString(w, "no location")
	})
	mux.HandleFunc("/badloc", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Location", "http://[::1")
		w.WriteHeader(302)
	})
	mux.HandleFunc("/otherhost", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Location", "http://127.0.0.1:1/elsewhere")
		w.WriteHeader(307)
	})
	mux.HandleFunc("/target", func(w http.ResponseWriter, r *http.Request) {
		target.Add(1)
		w.WriteHeader(200)
	})
	a := listen(t, mux)
	for _, p := range []string{"/r301", "/r302", "/r303", "/r307", "/r308", "/noloc", "/otherhost"} {
		resp, err := Post(context.Background(), &http.Transport{}, "http://"+a+p, body(), nil)
		if err != nil || resp == nil {
			t.Fatalf("%s: resp %v err %v", p, resp, err)
		}
		b, rerr := io.ReadAll(resp.Body)
		resp.Body.Close()
		t.Logf("%-10s status %d Location %q body %q (read err %v)", p, resp.StatusCode, resp.Header.Get("Location"), b, rerr)
	}
	resp, err := Post(context.Background(), &http.Transport{}, "http://"+a+"/badloc", body(), nil)
	checkErr(t, "/badloc", resp, err)
	if n := target.Load(); n != 0 {
		t.Fatalf("/target requested %d times", n)
	}
	t.Logf("/target requested 0 times")
}

// stall answers after d (headers late), or when the request's context is done.
func stall(d time.Duration) http.HandlerFunc {
	return func(w http.ResponseWriter, r *http.Request) {
		select {
		case <-time.After(d):
		case <-r.Context().Done():
		}
		w.WriteHeader(200)
	}
}

// TestErrors: every error Do returns over leasehttp's client at the contexts leasehttp's callers
// pass is a *url.Error for which errors.Is(err, lease.ErrLeaseNotFound) is false; never with a
// response.
func TestErrors(t *testing.T) {
	a := listen(t, stall(2*time.Second))
	dead, _ := net.Listen("tcp", "127.0.0.1:0")
	deadAddr := dead.Addr().String()
	dead.Close()
	rt := &http.Transport{}

	resp, err := Post(context.Background(), rt, "http://"+deadAddr+"/x", body(), nil)
	checkErr(t, "refused", resp, err)

	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	resp, err = Post(ctx, rt, "http://"+a+"/x", body(), nil)
	checkErr(t, "cancelled before Do", resp, err)

	ctx, cancel = context.WithCancel(context.Background())
	time.AfterFunc(100*time.Millisecond, cancel)
	resp, err = Post(ctx, rt, "http://"+a+"/x", body(), nil)
	checkErr(t, "cancelled awaiting headers", resp, err)

	ctx, cancel = context.WithTimeout(context.Background(), 100*time.Millisecond)
	resp, err = Post(ctx, rt, "http://"+a+"/x", body(), nil)
	cancel()
	checkErr(t, "timeout awaiting headers", resp, err)

	// etcd's cancellable context cancelled with ErrGRPCNoLeader (monitorLeader), directly ...
	cc := newCancellableContext(context.Background())
	time.AfterFunc(100*time.Millisecond, func() { cc.Cancel(rpctypes.ErrGRPCNoLeader) })
	resp, err = Post(cc, rt, "http://"+a+"/x", body(), nil)
	checkErr(t, "noleader awaiting headers", resp, err)

	cc = newCancellableContext(context.Background())
	cc.Cancel(rpctypes.ErrGRPCNoLeader)
	resp, err = Post(cc, rt, "http://"+a+"/x", body(), nil)
	checkErr(t, "noleader before Do", resp, err)

	// ... and under LeaseRenew's / leaseTimeToLive's WithTimeout (v3_server.go: cctx), both ways.
	cc = newCancellableContext(context.Background())
	tctx, tcancel := context.WithTimeout(cc, 5*time.Second)
	time.AfterFunc(100*time.Millisecond, func() { cc.Cancel(rpctypes.ErrGRPCNoLeader) })
	resp, err = Post(tctx, rt, "http://"+a+"/x", body(), nil)
	tcancel()
	checkErr(t, "timeout ctx, parent noleader", resp, err)

	cc = newCancellableContext(context.Background())
	cc.Cancel(rpctypes.ErrGRPCNoLeader)
	tctx, tcancel = context.WithTimeout(cc, 5*time.Second)
	t.Logf("WithTimeout of a done noleader parent: Err()=%v Cause=%v", tctx.Err(), context.Cause(tctx))
	resp, err = Post(tctx, rt, "http://"+a+"/x", body(), nil)
	tcancel()
	checkErr(t, "timeout ctx of done noleader", resp, err)

	cc = newCancellableContext(context.Background())
	tctx, tcancel = context.WithTimeout(cc, 100*time.Millisecond)
	resp, err = Post(tctx, rt, "http://"+a+"/x", body(), nil)
	tcancel()
	checkErr(t, "timeout ctx expires", resp, err)

	// The real senders, over the same contexts.
	cc = newCancellableContext(context.Background())
	tctx, tcancel = context.WithTimeout(cc, 5*time.Second)
	time.AfterFunc(100*time.Millisecond, func() { cc.Cancel(rpctypes.ErrGRPCNoLeader) })
	_, err = leasehttp.TimeToLiveHTTP(tctx, 1, false, "http://"+a+"/leases/internal", rt)
	tcancel()
	checkErr(t, "TimeToLiveHTTP, parent noleader", nil, err)
	cc = newCancellableContext(context.Background())
	tctx, tcancel = context.WithTimeout(cc, 100*time.Millisecond)
	_, err = leasehttp.RenewHTTP(tctx, 1, "http://"+a+"/leases", rt)
	tcancel()
	checkErr(t, "RenewHTTP, timeout", nil, err)
}

// TestLateCancel: a context cancelled after the headers came: Do returned the response (the
// docstring's "a cancelled or expired call returns a *url.Error ..., never a response" is of a
// context done before the headers); the body read then fails with the context's error.
func TestLateCancel(t *testing.T) {
	a := listen(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.WriteHeader(200)
		w.(http.Flusher).Flush()
		<-r.Context().Done()
	}))
	cc := newCancellableContext(context.Background())
	tctx, tcancel := context.WithTimeout(cc, 5*time.Second)
	defer tcancel()
	resp, err := Post(tctx, &http.Transport{}, "http://"+a+"/x", body(), nil)
	if err != nil {
		t.Fatalf("err %v", err)
	}
	cc.Cancel(rpctypes.ErrGRPCNoLeader)
	_, rerr := io.ReadAll(resp.Body)
	t.Logf("response %d, then the body read: %v [%s]; Is(LeaseNotFound)=%v", resp.StatusCode, rerr, chain(rerr), errors.Is(rerr, lease.ErrLeaseNotFound))
}

// keyCtx records the dynamic types of the keys Value is called with; with strict, it panics at
// every key but the four the premises cover (&cancelCtxKey, a *int; httptrace's and nettrace's).
type keyCtx struct {
	context.Context
	strict bool
	mu     sync.Mutex
	keys   map[string]int
}

var covered = map[string]bool{
	"*int":                            true,
	"httptrace.clientEventContextKey": true,
	"nettrace.TraceKey":               true,
	"nettrace.LookupIPAltResolverKey": true,
}

func (c *keyCtx) Value(k any) any {
	ty := fmt.Sprintf("%T", k)
	c.mu.Lock()
	c.keys[ty]++
	c.mu.Unlock()
	if c.strict && !covered[ty] {
		panic("keyCtx: Value at " + ty)
	}
	return c.Context.Value(k)
}

// TestValueKeys: the keys Do reads of the request's context, over a successful call, a refused one
// and a cancelled one: only the four the premises cover (ctxDoneErr's "#HValue" at &cancelCtxKey,
// a *int; http.netCtxOk's three). net/http's `tLogKey{}` (transport.go:3149) is read only under the
// constant `debugRoundTrip = false` (:3056). A context that panics at every other key: Do returns.
func TestValueKeys(t *testing.T) {
	a := listen(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { w.WriteHeader(200) }))
	dead, _ := net.Listen("tcp", "127.0.0.1:0")
	deadAddr := dead.Addr().String()
	dead.Close()
	for _, u := range []string{"http://" + a + "/x", "http://" + deadAddr + "/x", "cancel"} {
		base, cancel := context.WithCancel(context.Background())
		target := u
		if u == "cancel" {
			cancel()
			target = "http://" + a + "/x"
		}
		ks := &keyCtx{Context: base, keys: map[string]int{}, strict: true}
		var pv any
		var err error
		func() {
			defer func() { pv = recover() }()
			var resp *http.Response
			resp, err = Post(ks, &http.Transport{}, target, body(), nil)
			if resp != nil {
				resp.Body.Close()
			}
		}()
		cancel()
		t.Logf("%-28s keys %v, err %v, panic %v", u, ks.keys, err, pv)
		if pv != nil {
			t.Fatalf("Do read a key outside the premises: %v", pv)
		}
	}
}

// ---------------------------------------------------------------------------------------------
// The three programs.

func runChild(t *testing.T, name, env string, main func(), want string) {
	if os.Getenv(env) == "1" {
		main()
		return
	}
	cmd := exec.Command(os.Args[0], "-test.run=^"+name+"$")
	cmd.Env = append(os.Environ(), env+"=1")
	out, err := cmd.CombinedOutput()
	t.Logf("child: %v\n%s", err, firstLines(string(out), 8))
	if err == nil || !strings.Contains(string(out), want) {
		t.Fatalf("Main did not panic as expected:\n%s", out)
	}
}

// TestMainStreamErr: form 1 with a streamed body failing with ErrLeaseNotFound.
func TestMainStreamErr(t *testing.T) {
	runChild(t, "TestMainStreamErr", "LHCD_STREAMERR", MainStreamErr,
		"leasehttpclientdo: Do's error is lease.ErrLeaseNotFound")
}

// TestMainStreamClose: form 1 with a streamed body whose Close panics (in net/http's writeLoop).
func TestMainStreamClose(t *testing.T) {
	runChild(t, "TestMainStreamClose", "LHCD_STREAMCLOSE", MainStreamClose,
		"leasehttpclientdo: the request body's Close")
}

// TestMainRawAddr: form 2 at a raw TCP program's address.
func TestMainRawAddr(t *testing.T) {
	runChild(t, "TestMainRawAddr", "LHCD_RAWADDR", MainRawAddr,
		"leasehttpclientdo: the raw server read bytes its protocol excludes")
}

// TestFixedBodyNoProgramError: with a fixed body (*bytes.Buffer, what the narrowed form 1 takes),
// the same server and protocol give a response, no error of the program's.
func TestFixedBodyNoProgramError(t *testing.T) {
	a := listen(t, readAllHandler{})
	resp, err := Post(context.Background(), &http.Transport{}, "http://"+a+"/x", body(), nil)
	if err != nil {
		t.Fatal(err)
	}
	resp.Body.Close()
	t.Logf("fixed body: status %d", resp.StatusCode)
}

func firstLines(s string, n int) string {
	ls := strings.SplitN(s, "\n", n+1)
	if len(ls) > n {
		ls = ls[:n]
	}
	return strings.Join(ls, "\n")
}
