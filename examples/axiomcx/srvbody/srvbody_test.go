package srvbody

import (
	"bytes"
	"io"
	"net"
	"net/http"
	"strconv"
	"strings"
	"sync/atomic"
	"testing"
	"time"
)

// raw sends req on a fresh connection to a and returns the status and the body (the bytes after
// the head, until the server closes the connection or Content-Length bytes).
func raw(t *testing.T, a string, req []byte) (int, string, string) {
	c, err := net.Dial("tcp", a)
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	c.SetDeadline(time.Now().Add(2 * time.Second))
	go c.Write(req) // the server may answer (and close) before reading it all (431)
	out, _ := io.ReadAll(c)
	i := bytes.Index(out, []byte("\r\n\r\n"))
	if i < 0 {
		return 0, "", string(out)
	}
	head := string(out[:i])
	body := string(out[i+4:])
	var st int
	if f := strings.Fields(head); len(f) >= 2 {
		st, _ = strconv.Atoi(f[1])
	}
	return st, body, head
}

// srvBodies is the exact set of bodies go1.27.3's server writes itself at each status of
// http.srvStatuses (the proposed `http.srvBodies`).
var srvBodies = map[int][]string{
	400: {"400 Bad Request", "400 Bad Request: missing required Host header",
		"400 Bad Request: malformed Host header", "400 Bad Request: invalid header name",
		"400 Bad Request: invalid header value"},
	417: {""},
	431: {"431 Request Header Fields Too Large"},
	501: {"Unsupported transfer encoding"},
	505: {"505 HTTP Version Not Supported: unsupported protocol version"},
}

func in(s string, l []string) bool {
	for _, x := range l {
		if s == x {
			return true
		}
	}
	return false
}

func TestServerOwnBodies(t *testing.T) {
	var handled atomic.Int64
	a, err := Serve(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		handled.Add(1)
		io.ReadAll(r.Body)
		w.Write([]byte("[null]"))
	}))
	if err != nil {
		t.Fatal(err)
	}
	big := strings.Repeat("a", http.DefaultMaxHeaderBytes+8192)
	cases := []struct {
		name string
		req  string
		st   int
	}{
		// 400: readRequest's parse errors (the default case, "400 Bad Request")
		{"garbage request line", "GARBAGE\r\n\r\n", 400},
		{"bad method token", "G(T / HTTP/1.1\r\nHost: x\r\n\r\n", 400},
		{"bad version", "GET / HTTP/x.y\r\nHost: x\r\n\r\n", 400},
		{"bad Content-Length", "POST / HTTP/1.1\r\nHost: x\r\nContent-Length: -1\r\n\r\n", 400},
		{"two Content-Lengths", "POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 1\r\nContent-Length: 2\r\n\r\n", 400},
		{"header without colon", "GET / HTTP/1.1\r\nHost: x\r\nbad header\r\n\r\n", 400},
		{"header line continuation", "GET / HTTP/1.1\r\nHost: x\r\n foo\r\n\r\n", 400},
		{"TLS ClientHello to plain HTTP", "\x16\x03\x01\x00\xa5\x01\x00\x00\xa1\x03\x03" + strings.Repeat("\x00", 40) + "\r\n\r\n", 400},
		{"bad request URI", "GET http://[::1 HTTP/1.1\r\nHost: x\r\n\r\n", 400},
		{"CRLF then EOF", "\r\n", 400},
		// 400: readRequest's statusErrors (badRequestError)
		{"missing Host", "GET / HTTP/1.1\r\n\r\n", 400},
		{"malformed Host", "GET / HTTP/1.1\r\nHost: a b\r\n\r\n", 400},
		{"invalid header name", "GET / HTTP/1.1\r\nHost: x\r\nA\x01B: v\r\n\r\n", 400},
		{"invalid header value", "GET / HTTP/1.1\r\nHost: x\r\nA: v\x01\r\n\r\n", 400},
		// 417: an Expect other than 100-continue (sendExpectationFailed)
		{"Expect other", "GET / HTTP/1.1\r\nHost: x\r\nExpect: foo\r\n\r\n", 417},
		{"Expect other POST", "POST / HTTP/1.1\r\nHost: x\r\nExpect: 200-ok\r\nContent-Length: 3\r\n\r\nabc", 417},
		// 431: headers over MaxHeaderBytes (errTooLarge)
		{"headers too large", "GET / HTTP/1.1\r\nHost: x\r\nX: " + big + "\r\n\r\n", 431},
		{"request line too large", "GET /" + big + " HTTP/1.1\r\nHost: x\r\n\r\n", 431},
		// 501: an unsupported transfer coding (unsupportedTEError)
		{"TE gzip", "POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: gzip\r\n\r\n", 501},
		{"TE identity", "POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: identity\r\n\r\n", 501},
		{"TE gzip, chunked", "POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: gzip, chunked\r\n\r\n", 501},
		// 505: an unsupported protocol version
		{"HTTP/2.0 GET", "GET / HTTP/2.0\r\nHost: x\r\n\r\n", 505},
		{"HTTP/3.0", "GET / HTTP/3.0\r\nHost: x\r\n\r\n", 505},
		{"HTTP/0.9", "GET / HTTP/0.9\r\nHost: x\r\n\r\n", 505},
	}
	for _, c := range cases {
		before := handled.Load()
		st, body, head := raw(t, a, []byte(c.req))
		ran := handled.Load() != before
		digits := strings.HasPrefix(body, strconv.Itoa(st))
		t.Logf("%-28s -> %d body %q (starts with the status digits: %v)", c.name, st, body, digits)
		if st != c.st || ran {
			t.Errorf("%s: status %d (want %d), handler ran %v; head %q", c.name, st, c.st, ran, head)
		}
		if !in(body, srvBodies[st]) {
			t.Errorf("%s: body %q not in srvBodies[%d]", c.name, body, st)
		}
	}
}

// TestNotServerOwn: requests that look like attacks but reach the handler (or the mux), or get no
// answer: so their answers are a handler's, not the server's.
func TestNotServerOwn(t *testing.T) {
	var handled atomic.Int64
	h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		handled.Add(1)
		io.ReadAll(r.Body)
		w.WriteHeader(400)
		w.Write([]byte("[null]"))
	})
	a, err := Serve(h)
	if err != nil {
		t.Fatal(err)
	}
	mux := http.NewServeMux()
	mux.Handle("/", h)
	am, err := Serve(mux)
	if err != nil {
		t.Fatal(err)
	}
	cases := []struct {
		name, addr, req string
	}{
		// Expect: 100-continue: the server writes `100 Continue` (informational) and runs the handler.
		{"Expect 100-continue", a, "POST / HTTP/1.1\r\nHost: x\r\nExpect: 100-continue\r\nContent-Length: 3\r\n\r\nabc"},
		// The HTTP/2 preface to a server with no unencrypted HTTP/2 (http.Serve's default): the
		// handler runs (grpcpri); a mux answers "*" with its own 400, empty body.
		{"h2 preface, handler", a, "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"},
		{"h2 preface, mux", am, "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"},
		{"GET * mux", am, "GET * HTTP/1.1\r\nHost: x\r\n\r\n"},
		// OPTIONS *: the server's globalOptionsHandler, 200 with an empty body (no srvStatus).
		{"OPTIONS *", a, "OPTIONS * HTTP/1.1\r\nHost: x\r\n\r\n"},
		// An h2c upgrade request: served as HTTP/1.1 (no unencrypted HTTP/2).
		{"h2c upgrade", a, "GET / HTTP/1.1\r\nHost: x\r\nConnection: Upgrade, HTTP2-Settings\r\nUpgrade: h2c\r\nHTTP2-Settings: AAMAAABkAARAAAAAAAIAAAAA\r\n\r\n"},
		// HTTP/1.0 without Host: accepted.
		{"HTTP/1.0 no Host", a, "GET / HTTP/1.0\r\n\r\n"},
		// Content-Length with chunked: Go drops the Content-Length and runs the handler (which here
		// waits for the chunked body: the read times out).
		{"CL and chunked", a, "POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 1\r\nTransfer-Encoding: chunked\r\n\r\n"},
	}
	for _, c := range cases {
		before := handled.Load()
		st, body, head := raw(t, c.addr, []byte(c.req))
		ran := handled.Load() != before
		t.Logf("%-20s -> %d body %q, handler ran %v; head %q", c.name, st, body, ran, strings.SplitN(head, "\r\n", 2)[0])
		isSrv := false
		for k := range srvBodies {
			if st == k && !ran && c.addr == a {
				isSrv = true
			}
		}
		if isSrv {
			t.Errorf("%s: a server-made %d", c.name, st)
		}
	}
}
