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
