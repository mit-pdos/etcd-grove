package clientget

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/url"
	"strings"
	"sync"
	"testing"
	"time"
)

// seen records the requests the server's handlers received.
type seen struct {
	mu   sync.Mutex
	reqs []string
}

func (s *seen) add(r *http.Request) {
	s.mu.Lock()
	defer s.mu.Unlock()
	var keys []string
	for k := range r.Header {
		keys = append(keys, k)
	}
	s.reqs = append(s.reqs, fmt.Sprintf("%s %s hdr=%v", r.Method, r.URL.Path, keys))
}

func (s *seen) count(path string) int {
	s.mu.Lock()
	defer s.mu.Unlock()
	n := 0
	for _, r := range s.reqs {
		if strings.HasPrefix(r, "GET "+path+" ") {
			n++
		}
	}
	return n
}

// server starts a real net/http server (http.Serve on a loopback listener, as Serve_spec's) with
// the handlers below, and returns its address `127.0.0.1:port`.
func server(t *testing.T, s *seen) string {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	mux := http.NewServeMux()
	h := func(p string, f func(w http.ResponseWriter, r *http.Request)) {
		mux.HandleFunc(p, func(w http.ResponseWriter, r *http.Request) { s.add(r); f(w, r) })
	}
	h("/members", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json")
		w.Header().Set("X-Etcd-Cluster-ID", "cdf818194e3a8c32")
		w.Write([]byte(`[{"id":1,"name":"a","peerURLs":["http://127.0.0.1:2380"]}]` + "\n"))
	})
	for _, st := range []int{201, 204, 400, 403, 404, 410, 412, 500, 503} {
		st := st
		h(fmt.Sprintf("/status/%d", st), func(w http.ResponseWriter, r *http.Request) {
			w.Header().Set("X-Etcd-Cluster-ID", "1")
			w.WriteHeader(st)
			fmt.Fprintf(w, "body of %d", st)
		})
	}
	h("/big", func(w http.ResponseWriter, r *http.Request) {
		w.Write(bytes.Repeat([]byte("x"), 1<<20))
	})
	// over-long: declares 5 bytes, writes 10 in one Write (the server refuses the whole Write:
	// ErrContentLength, 0 bytes), or 5 then 5 (the second refused).
	h("/overlong", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Length", "5")
		n, err := w.Write([]byte("0123456789"))
		overlongWrite.Store(fmt.Sprint(n, " ", err))
	})
	h("/overlong2", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Length", "5")
		w.Write([]byte("01234"))
		n, err := w.Write([]byte("56789"))
		overlongWrite2.Store(fmt.Sprint(n, " ", err))
	})
	// truncated, fixed length: declares 100 bytes, writes 10, flushes, then aborts the connection.
	h("/trunc", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Length", "100")
		w.Write([]byte("0123456789"))
		w.(http.Flusher).Flush()
		panic(http.ErrAbortHandler)
	})
	// truncated, chunked: writes and flushes 10 bytes, then aborts the connection.
	h("/truncchunked", func(w http.ResponseWriter, r *http.Request) {
		w.Write([]byte("0123456789"))
		w.(http.Flusher).Flush()
		panic(http.ErrAbortHandler)
	})
	for _, st := range []int{301, 302, 303, 307, 308} {
		st := st
		h(fmt.Sprintf("/redir/%d", st), func(w http.ResponseWriter, r *http.Request) {
			w.Header().Set("Location", "/target")
			w.WriteHeader(st)
			fmt.Fprintf(w, "redirect %d", st)
		})
	}
	h("/redirnoloc", func(w http.ResponseWriter, r *http.Request) {
		w.WriteHeader(302)
		w.Write([]byte("no location"))
	})
	h("/redirbadloc", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Location", "http://[::1") // url.Parse fails
		w.WriteHeader(302)
		w.Write([]byte("bad location"))
	})
	h("/target", func(w http.ResponseWriter, r *http.Request) {
		w.Write([]byte("TARGET"))
	})
	// timeout before the headers.
	h("/slowhdr", func(w http.ResponseWriter, r *http.Request) {
		time.Sleep(600 * time.Millisecond)
		w.Write([]byte("late"))
	})
	// timeout in the body: headers and 5 bytes, then a pause past the client's Timeout.
	h("/slowbody", func(w http.ResponseWriter, r *http.Request) {
		w.Write([]byte("01234"))
		w.(http.Flusher).Flush()
		time.Sleep(600 * time.Millisecond)
		w.Write([]byte("56789"))
	})
	go http.Serve(l, mux)
	return l.Addr().String()
}

var overlongWrite, overlongWrite2 atomicString

type atomicString struct {
	mu sync.Mutex
	s  string
}

func (a *atomicString) Store(s string) { a.mu.Lock(); a.s = s; a.mu.Unlock() }
func (a *atomicString) Load() string   { a.mu.Lock(); defer a.mu.Unlock(); return a.s }

// obs is what the caller of Get sees.
type obs struct {
	err     error
	resp    *http.Response
	body    []byte
	readErr error
}

func get(t *testing.T, c *http.Client, u string) obs {
	resp, err := c.Get(u)
	o := obs{err: err, resp: resp}
	if err != nil {
		if resp != nil {
			t.Errorf("%s: err %v with a non-nil response", u, err)
		}
		// The error's Error() returns (errStrOk).
		_ = err.Error()
		return o
	}
	if resp.Body == nil {
		t.Errorf("%s: nil Body", u)
		return o
	}
	o.body, o.readErr = io.ReadAll(resp.Body)
	// Close: any number of times, after the reads.
	resp.Body.Close()
	resp.Body.Close()
	if n, err := resp.Body.Read(make([]byte, 1)); n != 0 || err == nil {
		t.Errorf("%s: Read after Close gave %d %v", u, n, err)
	}
	return o
}

func TestClientGet(t *testing.T) {
	s := &seen{}
	a := server(t, s)
	base := "http://" + a
	for _, tmo := range []time.Duration{0, 300 * time.Millisecond} {
		c := NewClient(NewTransport(), tmo)
		t.Run(fmt.Sprintf("tmo=%v", tmo), func(t *testing.T) {
			// 1. A normal 200 with a body: err nil, status 200, the handler's bytes, its headers.
			o := get(t, c, base+"/members")
			if o.err != nil || o.resp.StatusCode != 200 || o.readErr != nil ||
				!strings.HasPrefix(string(o.body), `[{"id":1`) ||
				o.resp.Header.Get("X-Etcd-Cluster-ID") != "cdf818194e3a8c32" {
				t.Fatalf("200: %+v %q", o, o.body)
			}
			t.Logf("200: body type %T, headers %v", o.resp.Body, o.resp.Header)

			// 2. Other statuses: the handler's status and bytes, err nil.
			for _, st := range []int{201, 204, 400, 403, 404, 410, 412, 500, 503} {
				o := get(t, c, fmt.Sprintf("%s/status/%d", base, st))
				want := fmt.Sprintf("body of %d", st)
				if st == 204 {
					want = "" // the server drops a 204's body (bodyAllowedForStatus): a prefix
				}
				if o.err != nil || o.resp.StatusCode != st || string(o.body) != want || o.readErr != nil {
					t.Errorf("status %d: err %v resp %v body %q readErr %v", st, o.err, o.resp, o.body, o.readErr)
				}
			}
			// The mux's own 404 (no pattern).
			o = get(t, c, base+"/nosuchpath")
			if o.err != nil || o.resp.StatusCode != 404 || string(o.body) != "404 page not found\n" {
				t.Errorf("mux 404: %+v %q", o, o.body)
			}

			// 3. A large body is read whole; an over-long one (more bytes written than the
			// declared Content-Length) is cut by the server: the client reads a prefix.
			o = get(t, c, base+"/big")
			if o.err != nil || len(o.body) != 1<<20 || o.readErr != nil {
				t.Errorf("big: %v %d %v", o.err, len(o.body), o.readErr)
			}
			o = get(t, c, base+"/overlong")
			if o.err != nil || o.resp.StatusCode != 200 || string(o.body) != "" || o.readErr == nil {
				t.Errorf("overlong: %v %q %v", o.err, o.body, o.readErr)
			}
			t.Logf("overlong (one Write): the handler's Write returned %s; the client read %q, then %v",
				overlongWrite.Load(), o.body, o.readErr)
			o = get(t, c, base+"/overlong2")
			if o.err != nil || o.resp.StatusCode != 200 || string(o.body) != "01234" || o.readErr != nil {
				t.Errorf("overlong2: %v %q %v", o.err, o.body, o.readErr)
			}
			t.Logf("overlong (two Writes): the second Write returned %s; the client read %q, then %v",
				overlongWrite2.Load(), o.body, o.readErr)

			// 4. A truncated body: err nil, status 200, the bytes written so far, then a read error.
			for _, p := range []string{"/trunc", "/truncchunked"} {
				o = get(t, c, base+p)
				if o.err != nil || o.resp.StatusCode != 200 || string(o.body) != "0123456789" ||
					o.readErr == nil {
					t.Errorf("%s: %v %q %v", p, o.err, o.body, o.readErr)
				}
				t.Logf("%s: read error %v (%T)", p, o.readErr, o.readErr)
			}

			// 5. Redirects: the 3xx itself, err nil, its body; the target is never requested.
			before := s.count("/target")
			for _, st := range []int{301, 302, 303, 307, 308} {
				o = get(t, c, fmt.Sprintf("%s/redir/%d", base, st))
				if o.err != nil || o.resp.StatusCode != st || string(o.body) != fmt.Sprintf("redirect %d", st) ||
					o.resp.Header.Get("Location") != "/target" {
					t.Errorf("redirect %d: %v %v %q", st, o.err, o.resp, o.body)
				}
			}
			o = get(t, c, base+"/redirnoloc")
			if o.err != nil || o.resp.StatusCode != 302 || string(o.body) != "no location" {
				t.Errorf("redirect without Location: %v %v %q", o.err, o.resp, o.body)
			}
			// An unparsable Location: an error (the response is closed, not returned).
			o = get(t, c, base+"/redirbadloc")
			if o.err == nil {
				t.Errorf("redirect with a bad Location: no error, %v", o.resp)
			}
			t.Logf("bad Location: %v (%T)", o.err, o.err)
			if after := s.count("/target"); after != before {
				t.Errorf("redirect target requested %d times", after-before)
			}

			// 6. Timeout (only with a Timeout): before the headers, an error; in the body, err nil
			// and a read error after the bytes sent so far.
			if tmo != 0 {
				o = get(t, c, base+"/slowhdr")
				var ue *url.Error
				if o.err == nil || !errors.As(o.err, &ue) || !ue.Timeout() {
					t.Errorf("slow headers: %v", o.err)
				}
				t.Logf("slow headers: %v", o.err)
				o = get(t, c, base+"/slowbody")
				if o.err != nil || o.resp.StatusCode != 200 || string(o.body) != "01234" || o.readErr == nil {
					t.Errorf("slow body: %v %q %v", o.err, o.body, o.readErr)
				}
				t.Logf("slow body: body type %T, read error %v", o.resp.Body, o.readErr)
			}
		})
	}
	// 7. What the server received: GETs of the paths, with only Go's client's own headers
	// (User-Agent, Accept-Encoding), no Authorization, no Referer.
	s.mu.Lock()
	for _, r := range s.reqs {
		if !strings.HasPrefix(r, "GET /") || strings.Contains(r, "Authorization") || strings.Contains(r, "Referer") {
			t.Errorf("request %s", r)
		}
	}
	t.Logf("%d requests; first: %s", len(s.reqs), s.reqs[0])
	s.mu.Unlock()
}

// TestClientGetNoServer: a refused connection is an error.
func TestClientGetNoServer(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	a := l.Addr().String()
	l.Close()
	c := NewClient(NewTransport(), time.Second)
	resp, err := c.Get("http://" + a + "/members")
	if err == nil || resp != nil {
		t.Fatalf("no server: %v %v", resp, err)
	}
	t.Logf("no server: %v", err)
}

// TestCheckRedirectValue: the closure's error is ErrUseLastResponse itself (the comparison in
// Client.do is `err == ErrUseLastResponse`), and a wrapped one is not taken as it.
func TestCheckRedirectValue(t *testing.T) {
	s := &seen{}
	a := server(t, s)
	c := &http.Client{Transport: NewTransport(), CheckRedirect: func(*http.Request, []*http.Request) error {
		return fmt.Errorf("w: %w", http.ErrUseLastResponse)
	}}
	resp, err := c.Get("http://" + a + "/redir/302")
	// Go 1 compatibility: both the response (body closed) and an error.
	if err == nil || resp == nil {
		t.Fatalf("wrapped ErrUseLastResponse: %v %v", resp, err)
	}
	t.Logf("wrapped ErrUseLastResponse: resp %d and err %v (so redirLastOk must return the variable's value)", resp.StatusCode, err)
}

// TestPathFidelity: for a path starting with `/` with no `?`, `#` or `%` (urlPathPlain), the
// handler's r.URL.Path is the path, or Get fails (a control byte: url.Parse refuses it). Every
// single byte 0x00-0xff after "/p", and a few longer paths.
func TestPathFidelity(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	var mu sync.Mutex
	var got string
	go http.Serve(l, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		mu.Lock()
		got = r.URL.Path
		mu.Unlock()
	}))
	c := NewClient(NewTransport(), time.Second)
	paths := []string{"/members", "/", "//x", "/a/../b", "/a b", "/é", "/\xff\xfe", "/a;b", "/*", "/a+b", "/\"<>", "/~!$&'()*,=:@[]"}
	for b := 0; b < 256; b++ {
		if b == '?' || b == '#' || b == '%' {
			continue
		}
		paths = append(paths, "/p"+string([]byte{byte(b)}))
	}
	nerr := 0
	for _, p := range paths {
		resp, err := c.Get("http://" + l.Addr().String() + p)
		if err != nil {
			nerr++
			if !strings.ContainsAny(p, "\x00\x01\x02\x03\x04\x05\x06\x07\x08\x09\x0a\x0b\x0c\x0d\x0e\x0f\x10\x11\x12\x13\x14\x15\x16\x17\x18\x19\x1a\x1b\x1c\x1d\x1e\x1f\x7f") {
				t.Errorf("path %q: %v", p, err)
			}
			continue
		}
		io.ReadAll(resp.Body)
		resp.Body.Close()
		mu.Lock()
		g := got
		mu.Unlock()
		if g != p {
			t.Errorf("path %q: the handler saw %q", p, g)
		}
	}
	t.Logf("%d paths, %d refused by url.Parse (control bytes), the rest seen unchanged", len(paths), nerr)
}
