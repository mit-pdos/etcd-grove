// Package srvbody (review of #88 F1's bodyStream clause): the dynamic type of the request body a
// go1.27.3 net/http server hands a handler, after the handler has read at least one byte, for each
// kind of request body: whether it has WriteTo (io.WriterTo), SyscallConn (syscall.Conn), or is an
// *io.LimitedReader (the three things io.Copy -> *os.File.ReadFrom looks at besides Read).
package srvbodytypes

import (
	"bufio"
	"bytes"
	"crypto/tls"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"strings"
	"syscall"
	"testing"
)

type obs struct {
	typ             string
	n               int
	wt, sc, limited bool
}

func handler(out chan<- obs) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		var b [1]byte
		n, _ := io.ReadFull(r.Body, b[:])
		_, wt := r.Body.(io.WriterTo)
		_, sc := r.Body.(syscall.Conn)
		_, lim := any(r.Body).(*io.LimitedReader)
		out <- obs{fmt.Sprintf("%T", r.Body), n, wt, sc, lim}
		io.Copy(io.Discard, r.Body)
	})
}

func check(t *testing.T, name string, o obs) {
	t.Logf("%-28s %-28s read=%d WriteTo=%v SyscallConn=%v LimitedReader=%v", name, o.typ, o.n, o.wt, o.sc, o.limited)
	if o.n > 0 && (o.wt || o.sc || o.limited) {
		t.Errorf("%s: a body that yielded a byte has WriteTo/SyscallConn/LimitedReader", name)
	}
}

// raw HTTP/1.1 requests over a TCP connection to http.Serve(l, h).
func TestHTTP1(t *testing.T) {
	out := make(chan obs, 1)
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go http.Serve(l, handler(out))
	reqs := map[string]string{
		"content-length":          "POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 5\r\n\r\nhello",
		"chunked":                 "POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n\r\n",
		"expect-100 content-len":  "POST / HTTP/1.1\r\nHost: x\r\nExpect: 100-continue\r\nContent-Length: 5\r\n\r\nhello",
		"expect-100 chunked":      "POST / HTTP/1.1\r\nHost: x\r\nExpect: 100-continue\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n\r\n",
		"empty (no length)":       "POST / HTTP/1.1\r\nHost: x\r\n\r\n",
		"content-length 0":        "POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 0\r\n\r\n",
		"chunked empty":           "POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n",
		"HTTP/1.0 content-length": "POST / HTTP/1.0\r\nHost: x\r\nContent-Length: 5\r\n\r\nhello",
	}
	for name, raw := range reqs {
		c, err := net.Dial("tcp", l.Addr().String())
		if err != nil {
			t.Fatal(err)
		}
		c.Write([]byte(raw))
		check(t, name, <-out)
		bufio.NewReader(c).ReadString('\n')
		c.Close()
	}
}

// HTTP/2 over TLS (ALPN h2) and unencrypted HTTP/2 (prior knowledge).
func TestHTTP2(t *testing.T) {
	out := make(chan obs, 1)
	s := httptest.NewUnstartedServer(handler(out))
	s.EnableHTTP2 = true
	s.StartTLS()
	defer s.Close()
	c := s.Client()
	for _, body := range []io.Reader{strings.NewReader("hello"), bytes.NewReader(nil), io.MultiReader(strings.NewReader("hello"))} {
		resp, err := c.Post(s.URL, "x", body)
		if err != nil {
			t.Fatal(err)
		}
		if resp.ProtoMajor != 2 {
			t.Fatalf("not HTTP/2: %s", resp.Proto)
		}
		resp.Body.Close()
		check(t, fmt.Sprintf("h2 TLS %T", body), <-out)
	}

	out2 := make(chan obs, 1)
	var p http.Protocols
	p.SetUnencryptedHTTP2(true)
	srv := &http.Server{Handler: handler(out2), Protocols: &p}
	l, _ := net.Listen("tcp", "127.0.0.1:0")
	go srv.Serve(l)
	defer srv.Close()
	tr := &http.Transport{Protocols: &p}
	cl := &http.Client{Transport: tr}
	resp, err := cl.Post("http://"+l.Addr().String(), "x", io.MultiReader(strings.NewReader("hello")))
	if err != nil {
		t.Fatal(err)
	}
	if resp.ProtoMajor != 2 {
		t.Fatalf("not HTTP/2: %s", resp.Proto)
	}
	resp.Body.Close()
	check(t, "h2c prior knowledge", <-out2)
	_ = tls.VersionTLS13
}
