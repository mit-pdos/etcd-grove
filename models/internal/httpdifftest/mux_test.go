package httpdifftest

import (
	"fmt"
	"net/http"
	"strings"
	"sync"
	"testing"
)

// A mux registered under an outer mux's patterns (Proof/net/http/Boundary.lean's
// mux_handlerFor_spec, #90 R2): the inner mux sees only the requests the outer mux routes to it,
// and a request routed to it that it leaves unrouted gets the inner mux's own 404. The shape is
// etcd's peer handler (etcdhttp.newPeerHandler: "/", "/leases", "/raft", "/raft/" on the outer
// mux) over rafthttp's transport mux ("/raft", "/raft/stream/", "/raft/snapshot", "/raft/probing").
// Go 1.27.3's ServeMux.ServeHTTP (server.go:2909-2924) runs the handler findHandler picks
// (server.go:2731-2785) on the same request, so the inner mux's own routing runs only there.
func TestNestedMux(t *testing.T) {
	var mu sync.Mutex
	var seen []string // the paths of the requests that reached the inner mux
	inner := http.NewServeMux()
	for _, p := range []string{"/raft", "/raft/stream/", "/raft/snapshot", "/raft/probing"} {
		p := p
		inner.HandleFunc(p, func(w http.ResponseWriter, r *http.Request) { fmt.Fprintf(w, "inner %s", p) })
	}
	// The inner mux as the outer mux's handler, with a record of what reaches it (the record's
	// wrapper calls the inner mux's ServeHTTP and does nothing else).
	rec := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		mu.Lock()
		seen = append(seen, r.Method+" "+r.URL.Path)
		mu.Unlock()
		inner.ServeHTTP(w, r)
	})
	outer := http.NewServeMux()
	outer.HandleFunc("/", http.NotFound)
	outer.HandleFunc("/leases", func(w http.ResponseWriter, r *http.Request) { w.Write([]byte("leases")) })
	outer.Handle("/raft", rec)
	outer.Handle("/raft/", rec)
	addr := serve(t, &http.Server{Handler: outer, ErrorLog: quietLog()})

	cases := []struct {
		name, req string
		inner     bool // routed to the inner mux by the outer one
	}{
		// unrouted by the inner mux, routed elsewhere by the outer mux: never reach the inner mux
		{"leases-post", "POST /leases HTTP/1.1\r\n" + host + "Content-Length: 0\r\n\r\n", false},
		{"leases-get", "GET /leases HTTP/1.1\r\n" + host + "\r\n", false},
		{"other", "GET /members HTTP/1.1\r\n" + host + "\r\n", false},
		{"root", "GET / HTTP/1.1\r\n" + host + "\r\n", false},
		// routed to the inner mux, and by it
		{"raft", "POST /raft HTTP/1.1\r\n" + host + "Content-Length: 0\r\n\r\n", true},
		{"raft-stream", "GET /raft/stream/msgapp/1 HTTP/1.1\r\n" + host + "\r\n", true},
		{"raft-probing", "GET /raft/probing HTTP/1.1\r\n" + host + "\r\n", true},
		// routed to the inner mux, unrouted by it: the inner mux's 404
		{"raft-unrouted", "GET /raft/unknown HTTP/1.1\r\n" + host + "\r\n", true},
		{"raft-slash", "GET /raft/ HTTP/1.1\r\n" + host + "\r\n", true},
	}
	var out strings.Builder
	for i, c := range cases {
		mu.Lock()
		seen = nil
		mu.Unlock()
		got := exchange(t, addr, []string{c.req}, false)
		mu.Lock()
		s := append([]string(nil), seen...)
		mu.Unlock()
		if i > 0 {
			out.WriteString("\n=== ")
		}
		fmt.Fprintf(&out, "%s\n%q\ninner=%q", c.name, got, s)
		if !c.inner && len(s) != 0 {
			t.Errorf("%s: the outer mux does not route it to the inner mux, which saw %q", c.name, s)
		}
		if c.inner && len(s) != 1 {
			t.Errorf("%s: routed to the inner mux, which saw %q", c.name, s)
		}
		if strings.HasPrefix(c.name, "raft-") && strings.Contains(c.name, "unrouted") || c.name == "raft-slash" {
			if !strings.HasPrefix(got, "HTTP/1.1 404 Not Found\r\n") || !strings.HasSuffix(got, "404 page not found\n") {
				t.Errorf("%s: not the inner mux's 404: %q", c.name, got)
			}
		}
	}
	golden(t, "nestedmux.golden", out.String())
}
