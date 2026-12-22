// Package reqctx checks, at go1.27.3, what `http.ReqContext_isContext_interim`
// (`Proof/net/http/ReqContextInterim.lean`) claims of `r.Context()` for a request
// `http.Serve` hands a handler, and why its premise must be a server-handed request
// (`srvHanded`, `notes/axiom-review/http-reqcontext-interim.md`, `http-srvhanded.md`).
//
// TestHTTP1 and TestHTTP2OverTLSListener: the context is a `*context.cancelCtx` with no
// deadline, a non-nil Done channel, a nil Err while the handler runs, and Canceled (its
// cause too, and a child's Err) once ServeHTTP returns; every method `context.isContext`
// specifies returns, also after the handler returned.
//
// TestValuesHTTP1 and TestValuesHTTP2 (etcd-grove#102 item 9, T5: `srvReqCtxVals`): the
// context answers nil to Value at keys of several types (a string, an int, a *int, a struct,
// a key type of the program's, a pointer to one, nil), and a handler that panics otherwise
// does not panic. TestValuesServerKeys is the control: at net/http's own two keys, which
// `notSrvCtxKey` excludes, the same handler panics.
//
// TestProgramBuiltRequest: a request the program builds itself (a struct literal, no
// context) answers `context.Background()`, whose Done channel is nil, so a program that
// panics on a nil Done channel panics. `context.isContext` gives a non-nil Done channel
// (`HDone`, `isContextDone`, `isChan_ne_nil`), so with `srvHandedRaw := True` (and `reqAt`
// buildable from the struct literal's fields) the interim axiom would let that program be
// proved panic-free: `srvHanded` is load-bearing.
package reqctx

import (
	"context"
	"crypto/tls"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"net/url"
	"testing"
	"time"
)

type obs struct {
	typ                  string
	dlOK                 bool
	errIn                error
	doneNil              bool
	srvOK                bool
	sameAcrossCalls      bool
	errAfter, causeAfter error
	childErrAfter        error
}

func handler(ch chan<- obs) http.HandlerFunc {
	return func(w http.ResponseWriter, r *http.Request) {
		ctx := r.Context()
		var o obs
		o.typ = fmt.Sprintf("%T", ctx)
		_, o.dlOK = ctx.Deadline()
		o.errIn = ctx.Err()
		o.doneNil = ctx.Done() == nil
		_, o.srvOK = ctx.Value(http.ServerContextKey).(*http.Server)
		o.sameAcrossCalls = r.Context() == ctx
		child, cancel := context.WithCancel(ctx)
		go func() {
			<-ctx.Done() // closed once ServeHTTP returns
			<-child.Done()
			o.errAfter = ctx.Err()
			o.causeAfter = context.Cause(ctx)
			o.childErrAfter = child.Err()
			_, _ = ctx.Deadline()
			_ = ctx.Value("other")
			_ = r.Context() == ctx
			cancel()
			ch <- o
		}()
		io.WriteString(w, "ok")
	}
}

func check(t *testing.T, o obs, proto string) {
	t.Logf("%s: type=%s deadline=%v errIn=%v doneNil=%v srvKey=%v same=%v errAfter=%v cause=%v childErr=%v",
		proto, o.typ, o.dlOK, o.errIn, o.doneNil, o.srvOK, o.sameAcrossCalls, o.errAfter, o.causeAfter, o.childErrAfter)
	if o.typ != "*context.cancelCtx" || o.dlOK || o.errIn != nil || o.doneNil || !o.srvOK || !o.sameAcrossCalls ||
		o.errAfter != context.Canceled || o.causeAfter != context.Canceled || o.childErrAfter != context.Canceled {
		t.Fatalf("%s: unexpected", proto)
	}
}

func TestHTTP1(t *testing.T) {
	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	ch := make(chan obs, 1)
	go http.Serve(ln, handler(ch))
	resp, err := http.Get("http://" + ln.Addr().String() + "/x")
	if err != nil {
		t.Fatal(err)
	}
	io.ReadAll(resp.Body)
	resp.Body.Close()
	select {
	case o := <-ch:
		check(t, o, resp.Proto)
	case <-time.After(5 * time.Second):
		t.Fatal("request context never canceled")
	}
}

func TestHTTP2OverTLSListener(t *testing.T) {
	ts := httptest.NewTLSServer(http.NotFoundHandler())
	cert := ts.TLS.Certificates
	ts.Close()
	raw, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	ln := tls.NewListener(raw, &tls.Config{Certificates: cert, NextProtos: []string{"h2", "http/1.1"}})
	ch := make(chan obs, 1)
	go http.Serve(ln, handler(ch))
	c := &http.Client{Transport: &http.Transport{TLSClientConfig: &tls.Config{InsecureSkipVerify: true}, ForceAttemptHTTP2: true}}
	resp, err := c.Get("https://" + raw.Addr().String() + "/x")
	if err != nil {
		t.Fatal(err)
	}
	io.ReadAll(resp.Body)
	resp.Body.Close()
	if resp.ProtoMajor != 2 {
		t.Fatalf("not HTTP/2: %s", resp.Proto)
	}
	select {
	case o := <-ch:
		check(t, o, resp.Proto)
	case <-time.After(5 * time.Second):
		t.Fatal("request context never canceled")
	}
}

// programBuilt is the program of TestProgramBuiltRequest: every field `reqAt` names is set
// (Method, URL with its Path, Header, RemoteAddr, a non-nil Body), the context is not.
func programBuilt() {
	r := &http.Request{Method: "GET", URL: &url.URL{Path: "/"}, Header: http.Header{},
		RemoteAddr: "1.2.3.4:5", Body: http.NoBody}
	if r.Context().Done() == nil {
		panic("Done() of a program-built request's context is nil")
	}
}

func TestProgramBuiltRequest(t *testing.T) {
	defer func() {
		if p := recover(); p == nil {
			t.Fatal("expected the program to panic")
		} else {
			t.Logf("panics: %v", p)
		}
	}()
	programBuilt()
}

type progKey string
type structKey struct {
	a int
	b string
}
type ptrKey struct{ name string }

// progKeys are keys `notSrvCtxKey` allows, and a *int, which it leaves out only because the
// context package's own &cancelCtxKey is one (no program can name that one).
func progKeys() []any {
	return []any{"http-server", "", 0, 7, new(int), structKey{1, "x"}, struct{}{}, progKey("http-server"),
		&ptrKey{"http-server"}, nil}
}

// valuesHandler panics if the request's context has a value at any of keys.
func valuesHandler(keys []any) http.HandlerFunc {
	return func(w http.ResponseWriter, r *http.Request) {
		for _, k := range keys {
			if v := r.Context().Value(k); v != nil {
				panic(fmt.Sprintf("Value(%T %v) = %v, want nil", k, k, v))
			}
		}
		io.WriteString(w, "all nil")
	}
}

// getValues has http.Serve run valuesHandler(keys) on one request, over TLS (HTTP/2) if h2, and
// returns what the handler panicked with (net/http recovers it, so the handler is wrapped).
func getValues(t *testing.T, h2 bool, keys []any) any {
	t.Helper()
	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer ln.Close()
	url, c := "http://"+ln.Addr().String()+"/x", &http.Client{Timeout: 5 * time.Second}
	srv := ln
	if h2 {
		ts := httptest.NewTLSServer(http.NotFoundHandler())
		cert := ts.TLS.Certificates
		ts.Close()
		srv = tls.NewListener(ln, &tls.Config{Certificates: cert, NextProtos: []string{"h2", "http/1.1"}})
		url = "https://" + ln.Addr().String() + "/x"
		c.Transport = &http.Transport{TLSClientConfig: &tls.Config{InsecureSkipVerify: true}, ForceAttemptHTTP2: true}
	}
	ch := make(chan any, 1)
	h := valuesHandler(keys)
	go http.Serve(srv, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		defer func() {
			p := recover()
			ch <- p
			if p != nil {
				w.WriteHeader(http.StatusInternalServerError)
			}
		}()
		h(w, r)
	}))
	resp, err := c.Get(url)
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	body, err := io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	if (resp.ProtoMajor == 2) != h2 {
		t.Fatalf("protocol %s, want HTTP/2: %v", resp.Proto, h2)
	}
	p := <-ch
	if p == nil && string(body) != "all nil" {
		t.Fatalf("answer %d %q", resp.StatusCode, body)
	}
	return p
}

func TestValuesHTTP1(t *testing.T) {
	if p := getValues(t, false, progKeys()); p != nil {
		t.Fatal(p)
	}
}

func TestValuesHTTP2(t *testing.T) {
	if p := getValues(t, true, progKeys()); p != nil {
		t.Fatal(p)
	}
}

func TestValuesServerKeys(t *testing.T) {
	for _, h2 := range []bool{false, true} {
		for _, k := range []any{http.ServerContextKey, http.LocalAddrContextKey} {
			if p := getValues(t, h2, []any{k}); p == nil {
				t.Fatalf("no value at %v (HTTP/2: %v)", k, h2)
			}
		}
	}
}
