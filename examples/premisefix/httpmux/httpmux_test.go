// Package httpmux checks what net/http's ServeMux does with literal path patterns (premise fixes 4,
// fix 3, 2026-11-10), the behavior http.mux_handlerOk_spec (Proof/net/http/Boundary.lean) states:
// a request whose path is not in ServeMux's clean form (method not CONNECT), or whose path p lacks
// a trailing slash while p is no pattern and p+"/" is one, gets a 307 redirect and runs no handler;
// any other request runs the handler of the longest matching pattern (`route`), or gets a 404. Go
// 1.27 redirects with 307 (StatusTemporaryRedirect), not 301 as the statement said until then.
// Found by the round-2 premise attack (http-mux-redirect-307).
package httpmux

import (
	"bufio"
	"fmt"
	"io"
	"net"
	"net/http"
	"strings"
	"testing"
)

type h struct {
	name string
	got  *string
}

func (x h) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	*x.got = x.name
	w.WriteHeader(200)
}

// do sends one raw request line (so the path reaches the server as written) and returns the status,
// the Location header, and the pattern whose handler ran ("" for none).
func do(t *testing.T, pats []string, method, path string) (int, string, string) {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	got := ""
	m := http.NewServeMux()
	for _, p := range pats {
		m.Handle(p, h{p, &got})
	}
	go http.Serve(l, m)
	c, err := net.Dial("tcp", l.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	fmt.Fprintf(c, "%s %s HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n", method, path)
	resp, err := http.ReadResponse(bufio.NewReader(c), nil)
	if err != nil {
		t.Fatal(err)
	}
	resp.Body.Close()
	return resp.StatusCode, resp.Header.Get("Location"), got
}

var raftPats = []string{"/raft", "/raft/stream/", "/raft/snapshot", "/raft/probing"}

func TestServeMux(t *testing.T) {
	for _, c := range []struct {
		pats         []string
		method, path string
		status       int
		loc, handler string
	}{
		// clean and routed: the longest matching pattern's handler
		{raftPats, "GET", "/raft", 200, "", "/raft"},
		{raftPats, "POST", "/raft/stream/msgapp/1", 200, "", "/raft/stream/"},
		{raftPats, "POST", "/raft/snapshot", 200, "", "/raft/snapshot"},
		{[]string{"/a/", "/a/b/"}, "GET", "/a/b/c", 200, "", "/a/b/"},
		{[]string{"/a/"}, "GET", "/a/b", 200, "", "/a/"},
		// clean, routed nowhere: 404
		{raftPats, "GET", "/raft/x", 404, "", ""},
		{raftPats, "GET", "/", 404, "", ""},
		// the trailing-slash redirect: p not a pattern, p+"/" one: 307, no handler
		{raftPats, "GET", "/raft/stream", 307, "/raft/stream/", ""},
		{[]string{"/a/", "/a/b/"}, "GET", "/a/b", 307, "/a/b/", ""},
		{[]string{"/a/"}, "GET", "/a", 307, "/a/", ""},
		// not clean (an empty, `.` or `..` segment): 307 to the clean path, no handler, even where
		// `route` of the raw path would find a pattern
		{[]string{"/a/"}, "GET", "/a/./b", 307, "/a/b", ""},
		{[]string{"/a/"}, "GET", "/a//b", 307, "/a/b", ""},
		{[]string{"/a/"}, "GET", "/a/b/../c", 307, "/a/c", ""},
		{raftPats, "POST", "/raft/stream/../snapshot", 307, "/raft/snapshot", ""},
		// ... but a CONNECT request's path is not cleaned: routed as it is
		{[]string{"/a/"}, "CONNECT", "/a//b", 200, "", "/a/"},
		{[]string{"/a/"}, "CONNECT", "/a", 307, "/a/", ""},
	} {
		st, loc, hd := do(t, c.pats, c.method, c.path)
		if st != c.status || loc != c.loc || hd != c.handler {
			t.Errorf("pats=%q %s %q: got status %d, Location %q, handler %q; want %d, %q, %q",
				c.pats, c.method, c.path, st, loc, hd, c.status, c.loc, c.handler)
		}
		if st == 301 || strings.Contains(loc, "://") {
			t.Errorf("unexpected: %d %q", st, loc)
		}
	}
}

// doBody is do, returning the status and the response body.
func doBody(t *testing.T, pats []string, method, path string) (int, string) {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	got := ""
	m := http.NewServeMux()
	for _, p := range pats {
		m.Handle(p, h{p, &got})
	}
	go http.Serve(l, m)
	c, err := net.Dial("tcp", l.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	fmt.Fprintf(c, "%s %s HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n", method, path)
	resp, err := http.ReadResponse(bufio.NewReader(c), nil)
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	b, err := io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	return resp.StatusCode, string(b)
}

// TestMuxBodies checks the bodies of the mux's own answers (#84 O-2, 2026-12-04), which
// http.mux_handlerOk_spec now states: the 404 is http.NotFound's "404 page not found\n" (notFoundBody),
// whatever the method; a 307 is http.Redirect's, an HTML anchor for a GET and empty otherwise
// (muxRedirBody). Neither is a JSON array, so neither holds a null member (membersBodyOk), e.g. for
// bootstrap's GET /members routed nowhere by rafthttp's own mux.
func TestMuxBodies(t *testing.T) {
	for _, m := range []string{"GET", "POST", "PUT"} {
		st, body := doBody(t, raftPats, m, "/members")
		if st != 404 || body != "404 page not found\n" {
			t.Errorf("%s /members: %d %q, want 404 %q", m, st, body, "404 page not found\n")
		}
	}
	for _, p := range []string{"/raft/stream", "/raft/../members"} {
		st, body := doBody(t, raftPats, "GET", p)
		if st != 307 || !strings.HasPrefix(body, "<a href=\"") {
			t.Errorf("GET %s: %d %q, want 307 and an anchor", p, st, body)
		}
	}
	for _, m := range []string{"POST", "PUT"} {
		st, body := doBody(t, raftPats, m, "/raft/stream")
		if st != 307 || body != "" {
			t.Errorf("%s /raft/stream: %d %q, want 307 and no body", m, st, body)
		}
	}
}

// doReq is do with a request body (Content-Length), as HashByRev's GET carries its JSON request.
func doReq(t *testing.T, pats []string, method, path, body string) (int, string, string) {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	got := ""
	m := http.NewServeMux()
	for _, p := range pats {
		m.Handle(p, h{p, &got})
	}
	go http.Serve(l, m)
	c, err := net.Dial("tcp", l.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	fmt.Fprintf(c, "%s %s HTTP/1.1\r\nHost: x\r\nConnection: close\r\nContent-Type: application/json\r\nContent-Length: %d\r\n\r\n%s",
		method, path, len(body), body)
	resp, err := http.ReadResponse(bufio.NewReader(c), nil)
	if err != nil {
		t.Fatal(err)
	}
	resp.Body.Close()
	return resp.StatusCode, resp.Header.Get("Location"), got
}

// The peer mux of etcdhttp.newPeerHandler (server/etcdserver/api/etcdhttp/peer.go:63-78), with and
// without the optional handlers.
var peerPats = []string{"/", "/raft", "/raft/", "/members", "/members/promote/", "/leases",
	"/leases/internal", "/downgrade/enabled", "/members/hashkv", "/version"}
var peerPatsNoHashKV = []string{"/", "/raft", "/raft/", "/members", "/members/promote/", "/version"}

// TestHashKVNoRedirect is the Go evidence for narrowing http.mux_handlerOk_spec's 307 to the requests
// Go's ServeMux actually redirects (#99, helper "http", 2026-12-19): a clean path that is no pattern
// and whose path+"/" is no pattern is never redirected. A GET or POST of /members/hashkv, with a body
// (HashByRev's request), gets 404 from the raft transport's mux (which routes no such path), the
// hashKV handler from the peer mux, and the "/" handler (etcd's http.NotFound) from a peer mux without
// it: never a 307. The redirects the narrowed condition keeps: an unclean path, and a path whose
// path+"/" is a pattern.
func TestHashKVNoRedirect(t *testing.T) {
	body := `{"revision":5}`
	for _, c := range []struct {
		pats         []string
		method, path string
		status       int
		loc, handler string
	}{
		{raftPats, "GET", "/members/hashkv", 404, "", ""},
		{raftPats, "POST", "/members/hashkv", 404, "", ""},
		{peerPats, "GET", "/members/hashkv", 200, "", "/members/hashkv"},
		{peerPats, "POST", "/members/hashkv", 200, "", "/members/hashkv"},
		{peerPatsNoHashKV, "GET", "/members/hashkv", 200, "", "/"},
		{peerPatsNoHashKV, "POST", "/members/hashkv", 200, "", "/"},
		// kept by the narrowed condition: unclean paths
		{raftPats, "GET", "/members//hashkv", 307, "/members/hashkv", ""},
		{peerPats, "GET", "/members/./hashkv", 307, "/members/hashkv", ""},
		// kept: a path whose path+"/" is a pattern
		{raftPats, "GET", "/raft/stream", 307, "/raft/stream/", ""},
		{peerPats, "POST", "/members/promote", 307, "/members/promote/", ""},
	} {
		st, loc, hd := doReq(t, c.pats, c.method, c.path, body)
		if st != c.status || loc != c.loc || hd != c.handler {
			t.Errorf("pats=%q %s %q: got status %d, Location %q, handler %q; want %d, %q, %q",
				c.pats, c.method, c.path, st, loc, hd, c.status, c.loc, c.handler)
		}
		t.Logf("%s %s (%d pats): %d %q handler %q", c.method, c.path, len(c.pats), st, loc, hd)
	}
}
