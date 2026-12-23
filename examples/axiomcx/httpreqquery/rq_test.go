// Package httpreqquery is the Go evidence that a handler sees no query in this model (`reqAt`, Proof/net/http/Boundary.lean;
// the independent review of #102 item 9, 2026-12-22): requests from every kind of URL a modelled client sends, by
// NewRequest, by Client.Get and through a mux; queries hidden in bodies and headers; and, as controls, what does
// give a query: a followed redirect, and raw targets no spec builds.
package httpreqquery

import (
	"bufio"
	"fmt"
	"io"
	"math/rand"
	"net"
	"net/http"
	"net/url"
	"strings"
	"sync"
	"testing"
)

type seen struct {
	n                      int
	method, path, raw, uri string
	force                  bool
}

type rec struct {
	mu sync.Mutex
	s  seen
}

func (h *rec) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	h.mu.Lock()
	h.s = seen{h.s.n + 1, r.Method, r.URL.Path, r.URL.RawQuery, r.RequestURI, r.URL.ForceQuery}
	h.mu.Unlock()
}
func (h *rec) take() seen { h.mu.Lock(); defer h.mu.Unlock(); s := h.s; h.s = seen{}; return s }

func serve(t *testing.T, h http.Handler) string {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go http.Serve(l, h)
	t.Cleanup(func() { l.Close() })
	return l.Addr().String()
}

func noRedir() *http.Client {
	return &http.Client{CheckRedirect: func(*http.Request, []*http.Request) error { return http.ErrUseLastResponse }}
}

// NewRequest_spec: u = URL{http, host, path}.String(), path any string starting with "/".
func TestNewRequestAnyPath(t *testing.T) {
	h := &rec{}
	a := serve(t, h)
	c := noRedir()
	var paths []string
	for b := 0; b < 256; b++ {
		for _, f := range []string{"/%s", "/a%sb", "//%sb", "/%s%[1]s", "/x/../%s?q=1"} {
			paths = append(paths, fmt.Sprintf(f, string([]byte{byte(b)})))
		}
	}
	paths = append(paths, "/?", "/??", "/a?b=c", "/a%3Fb", "/a%3fb?c", "//evil?x", "/#?", "/a;b?c;d", "/%", "/%zz?", "/*?")
	rng := rand.New(rand.NewSource(1))
	al := "?#%/;&=.a3Ff \x00\x7f\xff+:@*"
	for i := 0; i < 20000; i++ {
		n := rng.Intn(9)
		p := []byte{'/'}
		for j := 0; j < n; j++ {
			p = append(p, al[rng.Intn(len(al))])
		}
		paths = append(paths, string(p))
	}
	ran, missed := 0, 0
	for _, m := range []string{"GET", "POST"} {
		for _, p := range paths {
			u := (&url.URL{Scheme: "http", Host: a, Path: p}).String()
			req, err := http.NewRequest(m, u, strings.NewReader("?b=1"))
			if err != nil {
				t.Fatalf("NewRequest %q: %v", p, err)
			}
			resp, err := c.Do(req)
			if err != nil {
				t.Fatalf("Do %q: %v", p, err)
			}
			io.Copy(io.Discard, resp.Body)
			resp.Body.Close()
			s := h.take()
			if s.n == 0 {
				missed++
				continue
			}
			ran++
			if s.raw != "" || s.path != p {
				t.Errorf("%s %q: %+v", m, p, s)
			}
		}
	}
	t.Logf("%d paths x 2 methods: handler ran %d, no handler %d", len(paths), ran, missed)
}

// ClientGet_spec: "http://"+a+path, path without ? # %; and the two literal NewRequest URLs, behind a mux.
func TestClientGetPlainPath(t *testing.T) {
	h := &rec{}
	a := serve(t, h)
	c := noRedir()
	ran, refused := 0, 0
	for b := 0; b < 256; b++ {
		if b == '?' || b == '#' || b == '%' {
			continue
		}
		for b2 := 0; b2 < 256; b2 += 1 {
			if b2 == '?' || b2 == '#' || b2 == '%' {
				continue
			}
			p := "/" + string([]byte{byte(b), byte(b2)})
			resp, err := c.Get("http://" + a + p)
			if err != nil {
				refused++
				continue
			}
			resp.Body.Close()
			s := h.take()
			if s.n > 0 {
				ran++
			}
			if s.n > 0 && (s.raw != "" || s.path != p) {
				t.Errorf("%q: %+v", p, s)
			}
		}
	}
	t.Logf("handler ran %d, refused by client %d", ran, refused)
}

func raw(t *testing.T, a, s string) string {
	c, err := net.Dial("tcp", a)
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	io.WriteString(c, s)
	l, _ := bufio.NewReader(c).ReadString('\n')
	return strings.TrimSpace(l)
}

// Request targets no spec builds (but PRI): what the handler sees.
func TestRawTargets(t *testing.T) {
	h := &rec{}
	a := serve(t, h)
	for _, l := range []string{"PRI * HTTP/2.0", "OPTIONS * HTTP/1.1", "GET http://a:1/version HTTP/1.1", "CONNECT a:1 HTTP/1.1",
		"CONNECT a:1?q HTTP/1.1", "GET /health? HTTP/1.1", "GET /health?serializable=true HTTP/1.1", "GET http://a:1/x?q=1 HTTP/1.1"} {
		tail := "\r\nHost: a\r\n\r\n"
		if strings.HasPrefix(l, "PRI") {
			tail = "\r\n\r\nSM\r\n\r\n"
		}
		st := raw(t, a, l+tail)
		t.Logf("%-45s -> %q handler %+v", l, st, h.take())
	}
}

// The mux hands the handler the same *Request and *URL; a wrapper that writes r.URL is seen by the inner handler.
func TestMuxSameURL(t *testing.T) {
	var outer, inner *http.Request
	var ou, iu *url.URL
	var rq string
	m := http.NewServeMux()
	m.Handle("/x/", http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { inner, iu, rq = r, r.URL, r.URL.RawQuery }))
	write := false
	a := serve(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		outer, ou = r, r.URL
		if write {
			r.URL.RawQuery = "w=1"
		}
		m.ServeHTTP(w, r)
	}))
	for _, write = range []bool{false, true} {
		resp, err := noRedir().Get("http://" + a + "/x/y")
		if err != nil {
			t.Fatal(err)
		}
		resp.Body.Close()
		t.Logf("write=%v same request %v same URL %v inner RawQuery %q", write, outer == inner, ou == iu, rq)
		if outer != inner || ou != iu {
			t.Error("copy")
		}
	}
}

// Control: a client that follows redirects reaches a handler with a query, though every URL it was given has none.
func TestFollowedRedirectHasQuery(t *testing.T) {
	h := &rec{}
	b := serve(t, h)
	a := serve(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Location", "http://"+b+"/version?x=1")
		w.WriteHeader(307)
	}))
	for _, c := range []*http.Client{noRedir(), {}} {
		resp, err := c.Get("http://" + a + "/version")
		if err != nil {
			t.Fatal(err)
		}
		resp.Body.Close()
		t.Logf("CheckRedirect set %v: status %d, B's handler %+v", c.CheckRedirect != nil, resp.StatusCode, h.take())
	}
}
