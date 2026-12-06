// Package bytesnewreader checks, against the real go1.27.3 bytes and net/http, what the trust-boundary
// axiom bytes.NewReader.wp_proof (Spec/bytes/NewReader.lean, bytes.readerAt in Proof/bytes/Reader.lean)
// and http.readerHas's *bytes.Reader case (Proof/net/http/Boundary.lean, NewRequest_spec's fixed body)
// claim: notes/axiom-review/bytes-newreader.md.
package bytesnewreader

import (
	"bytes"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"reflect"
	"sync"
	"testing"
)

// recv is what a server handler saw of one request.
type recv struct {
	body []byte
	cl   int64
	te   []string
}

type recorder struct {
	mu   sync.Mutex
	reqs []recv
}

func (rc *recorder) add(r *http.Request) recv {
	b, err := io.ReadAll(r.Body)
	if err != nil {
		b = append(b, []byte("<read error: "+err.Error()+">")...)
	}
	x := recv{body: b, cl: r.ContentLength, te: r.TransferEncoding}
	rc.mu.Lock()
	rc.reqs = append(rc.reqs, x)
	rc.mu.Unlock()
	return x
}

func (rc *recorder) all() []recv {
	rc.mu.Lock()
	defer rc.mu.Unlock()
	return append([]recv(nil), rc.reqs...)
}

func echoServer(t *testing.T) (*httptest.Server, *recorder) {
	rc := &recorder{}
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		rc.add(r)
		w.WriteHeader(200)
	}))
	t.Cleanup(srv.Close)
	return srv, rc
}

// noRedirect is leasehttp's client: CheckRedirect answers ErrUseLastResponse.
func noRedirect(*http.Request, []*http.Request) error { return http.ErrUseLastResponse }

// TestLayout: bytes.Reader's fields are s []byte, i int64, prevRune int, in that order (Perennial's
// translated bytes.Reader: s', i' (go.int64), prevRune' (go.int)).
func TestLayout(t *testing.T) {
	ty := reflect.TypeOf(bytes.Reader{})
	want := []struct {
		name string
		ty   reflect.Type
	}{{"s", reflect.TypeOf([]byte(nil))}, {"i", reflect.TypeOf(int64(0))}, {"prevRune", reflect.TypeOf(int(0))}}
	if ty.NumField() != len(want) {
		t.Fatalf("NumField = %d", ty.NumField())
	}
	for k, w := range want {
		f := ty.Field(k)
		if f.Name != w.name || f.Type != w.ty {
			t.Fatalf("field %d = %s %v, want %s %v", k, f.Name, f.Type, w.name, w.ty)
		}
	}
}

// TestFresh: NewReader allocates a new *Reader each call, also for the same slice and for nil.
func TestFresh(t *testing.T) {
	b := []byte("abc")
	seen := map[*bytes.Reader]bool{}
	for k := 0; k < 1000; k++ {
		for _, s := range [][]byte{b, nil, b[:0]} {
			r := bytes.NewReader(s)
			if r == nil || seen[r] {
				t.Fatalf("NewReader returned %p again (or nil)", r)
			}
			seen[r] = true
		}
	}
}

// TestBodyExact: POST with bytes.NewReader(b): ContentLength = len(b), GetBody set, the server
// receives exactly b with that Content-Length and no Transfer-Encoding; b itself unchanged.
// Through RoundTrip and through leasehttp's Client.Do; sizes 1, 13, 64 KiB + 1, 1 MiB.
func TestBodyExact(t *testing.T) {
	srv, rc := echoServer(t)
	for _, n := range []int{1, 13, 64<<10 + 1, 1 << 20} {
		b := make([]byte, n)
		for k := range b {
			b[k] = byte(k*7 + 3)
		}
		orig := append([]byte(nil), b...)
		for _, via := range []string{"rt", "do"} {
			req, err := http.NewRequest("POST", srv.URL+"/x", bytes.NewReader(b))
			if err != nil {
				t.Fatal(err)
			}
			if req.ContentLength != int64(n) || req.GetBody == nil || req.Body == http.NoBody {
				t.Fatalf("n=%d: ContentLength=%d GetBody=%v", n, req.ContentLength, req.GetBody != nil)
			}
			var resp *http.Response
			if via == "rt" {
				resp, err = http.DefaultTransport.RoundTrip(req)
			} else {
				resp, err = (&http.Client{Transport: http.DefaultTransport, CheckRedirect: noRedirect}).Do(req)
			}
			if err != nil {
				t.Fatal(err)
			}
			resp.Body.Close()
			got := rc.all()[len(rc.all())-1]
			if !bytes.Equal(got.body, b) || got.cl != int64(n) || len(got.te) != 0 {
				t.Fatalf("n=%d %s: server got %d bytes, CL=%d, TE=%v", n, via, len(got.body), got.cl, got.te)
			}
			if !bytes.Equal(b, orig) {
				t.Fatalf("b changed")
			}
		}
	}
}

// TestEmpty: an empty (and a nil) slice: ContentLength 0, Body = NoBody, the server receives no bytes.
func TestEmpty(t *testing.T) {
	srv, rc := echoServer(t)
	for _, b := range [][]byte{{}, nil} {
		req, _ := http.NewRequest("POST", srv.URL+"/", bytes.NewReader(b))
		if req.ContentLength != 0 || req.Body != http.NoBody {
			t.Fatalf("CL=%d Body=%T", req.ContentLength, req.Body)
		}
		resp, err := http.DefaultTransport.RoundTrip(req)
		if err != nil {
			t.Fatal(err)
		}
		resp.Body.Close()
		got := rc.all()[len(rc.all())-1]
		if len(got.body) != 0 || got.cl != 0 || len(got.te) != 0 {
			t.Fatalf("server got %q CL=%d TE=%v", got.body, got.cl, got.te)
		}
	}
}

// TestPartlyRead: a reader already advanced (i > 0; unreachable from the Lean, where only NewReader
// makes a readerAt, at i = 0): Go sends exactly the Len() unread bytes s[i:], the readerAt claim.
func TestPartlyRead(t *testing.T) {
	srv, rc := echoServer(t)
	b := []byte("0123456789")
	for _, skip := range []int{1, 3, 9, 10} {
		r := bytes.NewReader(b)
		io.ReadFull(r, make([]byte, skip))
		req, _ := http.NewRequest("POST", srv.URL+"/", r)
		if req.ContentLength != int64(len(b)-skip) {
			t.Fatalf("skip=%d: CL=%d", skip, req.ContentLength)
		}
		resp, err := http.DefaultTransport.RoundTrip(req)
		if err != nil {
			t.Fatal(err)
		}
		resp.Body.Close()
		got := rc.all()[len(rc.all())-1]
		if !bytes.Equal(got.body, b[skip:]) {
			t.Fatalf("skip=%d: server got %q", skip, got.body)
		}
		// GetBody replays from the same offset.
		gb, _ := req.GetBody()
		again, _ := io.ReadAll(gb)
		if !bytes.Equal(again, b[skip:]) {
			t.Fatalf("skip=%d: GetBody gave %q", skip, again)
		}
	}
}

// TestRedirect: a 307/308 followed by Go's default client (not leasehttp's, which stops at the 3xx)
// resends the same bytes through GetBody's snapshot, though the original reader is at EOF by then.
func TestRedirect(t *testing.T) {
	rc := &recorder{}
	mux := http.NewServeMux()
	var code int
	mux.HandleFunc("/from", func(w http.ResponseWriter, r *http.Request) {
		rc.add(r)
		http.Redirect(w, r, "/to", code)
	})
	mux.HandleFunc("/to", func(w http.ResponseWriter, r *http.Request) { rc.add(r) })
	srv := httptest.NewServer(mux)
	defer srv.Close()
	b := []byte("redirected body")
	for _, c := range []int{307, 308} {
		code = c
		rc.reqs = nil
		r := bytes.NewReader(b)
		req, _ := http.NewRequest("POST", srv.URL+"/from", r)
		resp, err := http.DefaultClient.Do(req)
		if err != nil {
			t.Fatal(err)
		}
		resp.Body.Close()
		got := rc.all()
		if len(got) != 2 || !bytes.Equal(got[0].body, b) || !bytes.Equal(got[1].body, b) ||
			got[1].cl != int64(len(b)) {
			t.Fatalf("%d: %+v", c, got)
		}
		if r.Len() != 0 {
			t.Fatalf("%d: original reader not drained (%d left)", c, r.Len())
		}
	}
	// leasehttp's client returns the 307 itself, the body sent once.
	code = 307
	rc.reqs = nil
	req, _ := http.NewRequest("POST", srv.URL+"/from", bytes.NewReader(b))
	resp, err := (&http.Client{CheckRedirect: noRedirect}).Do(req)
	if err != nil || resp.StatusCode != 307 || len(rc.all()) != 1 {
		t.Fatalf("leasehttp client: %v %v %d", err, resp, len(rc.all()))
	}
	resp.Body.Close()
}

// TestRetry: the transport's own retry of a request on a reused connection the server closed
// (shouldRetryRequest; a POST is replayable only with an Idempotency-Key header) rewinds the body with
// GetBody: the server receives the same bytes.
func TestRetry(t *testing.T) {
	rc := &recorder{}
	var mu sync.Mutex
	n := 0
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		mu.Lock()
		n++
		k := n
		mu.Unlock()
		if k == 2 {
			// the second request on the kept-alive connection: drop it before answering
			c, _, err := w.(http.Hijacker).Hijack()
			if err == nil {
				c.(*net.TCPConn).SetLinger(0)
				c.Close()
			}
			return
		}
		rc.add(r)
	}))
	defer srv.Close()
	tr := &http.Transport{}
	defer tr.CloseIdleConnections()
	cl := &http.Client{Transport: tr, CheckRedirect: noRedirect}
	b := []byte("retried body")
	for k := 0; k < 2; k++ {
		req, _ := http.NewRequest("POST", srv.URL+"/", bytes.NewReader(b))
		req.Header.Set("Idempotency-Key", "x")
		resp, err := cl.Do(req)
		if err != nil {
			t.Fatalf("request %d: %v", k, err)
		}
		io.Copy(io.Discard, resp.Body)
		resp.Body.Close()
	}
	got := rc.all()
	mu.Lock()
	total := n
	mu.Unlock()
	if total != 3 || len(got) != 2 || !bytes.Equal(got[0].body, b) || !bytes.Equal(got[1].body, b) {
		t.Fatalf("handler runs %d, recorded %+v", total, got)
	}
	t.Logf("handler runs %d (one dropped, retried with GetBody's bytes)", total)
}

// TestReused: the same *Request sent twice (roundTripperOk gives reqOwn back, so the Lean allows a
// second RoundTrip of it, with a fresh ticket): the reader is at EOF, so Go's second RoundTrip fails
// (ContentLength n with body length 0) instead of sending other bytes; the server never sees a
// complete body other than b.
func TestReused(t *testing.T) {
	srv, rc := echoServer(t)
	b := []byte("sent once")
	req, _ := http.NewRequest("POST", srv.URL+"/", bytes.NewReader(b))
	tr := &http.Transport{}
	defer tr.CloseIdleConnections()
	resp, err := tr.RoundTrip(req)
	if err != nil {
		t.Fatal(err)
	}
	resp.Body.Close()
	resp, err = tr.RoundTrip(req)
	if err == nil {
		resp.Body.Close()
		t.Logf("second RoundTrip: status %d", resp.StatusCode)
	} else {
		t.Logf("second RoundTrip: %v", err)
	}
	for k, g := range rc.all() {
		t.Logf("server request %d: %q CL=%d", k, g.body, g.cl)
		if !bytes.HasPrefix(b, g.body) {
			t.Fatalf("request %d: server got %q, not a prefix of b", k, g.body)
		}
		if k > 0 && bytes.Equal(g.body, b) && err != nil {
			t.Fatalf("request %d: full body but RoundTrip failed", k)
		}
	}
	if len(rc.all()) > 1 && err == nil && !bytes.Equal(rc.all()[1].body, b) {
		t.Fatalf("second RoundTrip succeeded with body %q", rc.all()[1].body)
	}
}

// TestAliasWrite: the reader aliases b, so a write to b after NewRequest changes what is sent (here,
// and what GetBody replays). The Lean excludes such a write: readerAt keeps the share dq of b's
// elements that NewReader took, NewRequest consumes readerAt, and no spec gives it back, so the
// caller's 1 - dq is read-only forever. This test records the Go behaviour that discipline is for.
func TestAliasWrite(t *testing.T) {
	srv, rc := echoServer(t)
	b := []byte("aaaa")
	req, _ := http.NewRequest("POST", srv.URL+"/", bytes.NewReader(b))
	copy(b, "zzzz")
	resp, err := http.DefaultTransport.RoundTrip(req)
	if err != nil {
		t.Fatal(err)
	}
	resp.Body.Close()
	got := rc.all()[0]
	if string(got.body) != "zzzz" || got.cl != 4 {
		t.Fatalf("server got %q", got.body)
	}
}
