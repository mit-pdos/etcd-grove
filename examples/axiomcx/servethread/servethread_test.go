// Package servethread checks the claim #85 S1 adds to `http.Serve_spec` (`Proof/net/http/Boundary.lean`,
// axiom `http.Serve_ok`): `http.Serve(l, h)` runs each invocation of `h.ServeHTTP` on a goroutine
// that Serve forked for it (go1.27.3 `net/http/server.go:3604`, `go c.serve(connCtx)` per accepted
// connection; HTTP/2, `internal/http2/server.go`, `go sc.runHandler(...)` per stream), not on the
// goroutine that called Serve, so the handler may be lent that goroutine's thread token:
//
//   - HTTP/1, one keep-alive connection: its requests run one after the other on one goroutine,
//     created by `(*Server).Serve`, never the caller's;
//   - HTTP/1, two connections at once: two distinct goroutines, both handlers running at the same
//     time (a barrier both must reach);
//   - HTTP/2 (`http.Serve` over a TLS listener negotiating h2): two concurrent streams of one
//     connection on two distinct goroutines, both handlers running at the same time, and a later
//     stream of the same connection on a third, none of them the connection's serving goroutine.
//
// Deterministic: the concurrency is forced by barriers (channels), not by timing; a step that does
// not happen fails the test after a timeout instead of hanging. Run with GOTOOLCHAIN=go1.27.3.
package servethread

import (
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"io"
	"math/big"
	"net"
	"net/http"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"
)

// gor is the calling goroutine's id and the "created by" line of its stack.
type gor struct {
	id      uint64
	created string
}

func current() gor {
	buf := make([]byte, 1<<16)
	s := string(buf[:runtime.Stack(buf, false)])
	f := strings.Fields(s) // "goroutine N [running]:"
	id, err := strconv.ParseUint(f[1], 10, 64)
	if err != nil {
		panic(s)
	}
	created := ""
	for _, ln := range strings.Split(s, "\n") {
		if strings.HasPrefix(ln, "created by ") {
			created = ln
		}
	}
	return gor{id, created}
}

// rec is one handler invocation: its goroutine, and the request's connection and protocol.
type rec struct {
	g      gor
	remote string
	major  int
	path   string
}

type recorder struct {
	mu   sync.Mutex
	recs []rec
	// barrier: a request for a path in wait blocks until n handlers have reached it
	wait    map[string]bool
	n       int
	arrived int
	release chan struct{}
}

func (h *recorder) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	g := current()
	h.mu.Lock()
	h.recs = append(h.recs, rec{g, r.RemoteAddr, r.ProtoMajor, r.URL.Path})
	block := h.wait[r.URL.Path]
	if block {
		h.arrived++
		if h.arrived == h.n {
			close(h.release)
		}
	}
	h.mu.Unlock()
	if block {
		select {
		case <-h.release:
		case <-time.After(10 * time.Second):
			http.Error(w, "barrier not reached", 500)
			return
		}
	}
	io.WriteString(w, "ok")
}

func newRecorder(n int, paths ...string) *recorder {
	h := &recorder{wait: map[string]bool{}, n: n, release: make(chan struct{})}
	for _, p := range paths {
		h.wait[p] = true
	}
	return h
}

// serve runs http.Serve(l, h) on a goroutine of its own and returns that goroutine's id.
func serve(t *testing.T, l net.Listener, h http.Handler) uint64 {
	ch := make(chan uint64, 1)
	go func() {
		ch <- current().id
		http.Serve(l, h)
	}()
	t.Cleanup(func() { l.Close() })
	return <-ch
}

func get(t *testing.T, c *http.Client, url string, major int) {
	resp, err := c.Get(url)
	if err != nil {
		t.Errorf("GET %s: %v", url, err)
		return
	}
	defer resp.Body.Close()
	b, _ := io.ReadAll(resp.Body)
	if resp.StatusCode != 200 || string(b) != "ok" || resp.ProtoMajor != major {
		t.Errorf("GET %s: %d %q HTTP/%d", url, resp.StatusCode, b, resp.ProtoMajor)
	}
}

func TestHTTP1KeepAliveOneGoroutine(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	h := newRecorder(0)
	sid := serve(t, l, h)
	tr := &http.Transport{MaxConnsPerHost: 1, MaxIdleConnsPerHost: 1}
	defer tr.CloseIdleConnections()
	c := &http.Client{Transport: tr}
	for i := 0; i < 5; i++ {
		get(t, c, "http://"+l.Addr().String()+"/k"+strconv.Itoa(i), 1)
	}
	if len(h.recs) != 5 {
		t.Fatalf("%d handler runs, want 5", len(h.recs))
	}
	r0 := h.recs[0]
	for _, r := range h.recs {
		if r.remote != r0.remote {
			t.Errorf("requests on two connections: %s, %s", r0.remote, r.remote)
		}
		if r.g.id != r0.g.id {
			t.Errorf("one connection's requests on goroutines %d and %d", r0.g.id, r.g.id)
		}
		if r.g.id == sid || !strings.HasPrefix(r.g.created, "created by net/http.(*Server).Serve in goroutine "+strconv.FormatUint(sid, 10)) {
			t.Errorf("handler on goroutine %d (%s), Serve's caller %d", r.g.id, r.g.created, sid)
		}
	}
	t.Logf("HTTP/1: 5 requests on %s, all on goroutine %d (%s); Serve's goroutine %d", r0.remote, r0.g.id, r0.g.created, sid)
}

func TestHTTP1ConnectionsDistinctGoroutines(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	h := newRecorder(2, "/a", "/b")
	sid := serve(t, l, h)
	var wg sync.WaitGroup
	for _, p := range []string{"/a", "/b"} {
		wg.Add(1)
		go func() {
			defer wg.Done()
			tr := &http.Transport{DisableKeepAlives: true} // a client, and so a connection, of its own
			get(t, &http.Client{Transport: tr}, "http://"+l.Addr().String()+p, 1)
		}()
	}
	wg.Wait()
	if len(h.recs) != 2 {
		t.Fatalf("%d handler runs, want 2", len(h.recs))
	}
	a, b := h.recs[0], h.recs[1]
	pfx := "created by net/http.(*Server).Serve in goroutine " + strconv.FormatUint(sid, 10)
	if a.remote == b.remote || a.g.id == b.g.id || a.g.id == sid || b.g.id == sid ||
		!strings.HasPrefix(a.g.created, pfx) || !strings.HasPrefix(b.g.created, pfx) {
		t.Errorf("concurrent connections: %+v, %+v, Serve's goroutine %d", a, b, sid)
	}
	t.Logf("HTTP/1: two concurrent connections %s, %s on goroutines %d, %d (both in the handler at once); Serve's goroutine %d", a.remote, b.remote, a.g.id, b.g.id, sid)
}

func selfSigned(t *testing.T) tls.Certificate {
	key, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	tmpl := &x509.Certificate{
		SerialNumber: big.NewInt(1),
		Subject:      pkix.Name{CommonName: "127.0.0.1"},
		IPAddresses:  []net.IP{net.ParseIP("127.0.0.1")},
		NotBefore:    time.Now().Add(-time.Hour),
		NotAfter:     time.Now().Add(time.Hour),
		KeyUsage:     x509.KeyUsageDigitalSignature,
		ExtKeyUsage:  []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth},
	}
	der, err := x509.CreateCertificate(rand.Reader, tmpl, tmpl, &key.PublicKey, key)
	if err != nil {
		t.Fatal(err)
	}
	return tls.Certificate{Certificate: [][]byte{der}, PrivateKey: key}
}

func TestHTTP2StreamsDistinctGoroutines(t *testing.T) {
	inner, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	l := tls.NewListener(inner, &tls.Config{
		Certificates: []tls.Certificate{selfSigned(t)},
		NextProtos:   []string{"h2", "http/1.1"},
	})
	h := newRecorder(2, "/s1", "/s2")
	sid := serve(t, l, h)
	tr := &http.Transport{
		TLSClientConfig:   &tls.Config{InsecureSkipVerify: true},
		ForceAttemptHTTP2: true,
		MaxConnsPerHost:   1,
	}
	defer tr.CloseIdleConnections()
	c := &http.Client{Transport: tr}
	base := "https://" + inner.Addr().String()
	get(t, c, base+"/s0", 2) // opens the one connection
	var wg sync.WaitGroup
	for _, p := range []string{"/s1", "/s2"} {
		wg.Add(1)
		go func() {
			defer wg.Done()
			get(t, c, base+p, 2)
		}()
	}
	wg.Wait()
	get(t, c, base+"/s3", 2)
	if len(h.recs) != 4 {
		t.Fatalf("%d handler runs, want 4", len(h.recs))
	}
	ids := map[uint64]bool{}
	for _, r := range h.recs {
		if r.major != 2 || r.remote != h.recs[0].remote {
			t.Errorf("not one HTTP/2 connection: %+v", r)
		}
		if ids[r.g.id] || r.g.id == sid || !strings.HasPrefix(r.g.created, "created by net/http/internal/http2.(*serverConn).") {
			t.Errorf("stream %s on goroutine %d (%s), Serve's goroutine %d", r.path, r.g.id, r.g.created, sid)
		}
		ids[r.g.id] = true
		t.Logf("HTTP/2 stream %s on %s: goroutine %d (%s)", r.path, r.remote, r.g.id, r.g.created)
	}
}
