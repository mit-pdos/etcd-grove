// Package httphdrcanon is the evidence for hdrsCanon (Proof/net/http/Boundary.lean: respHdrsOk's
// canonical-key clause, through hdrsReady, and reqOwn's; #85, 2026-12-04,
// notes/axiom-review/http-hdr-canonical.md). A header map is a plain Go map: a program may store a key
// as it likes (h["content-encoding"] = ...). Go's server and client write such a key as stored
// (Header.writeSubset) and canonicalize it on reading (textproto), while their own lookups are by the
// canonical key. So a raw key the boundary tests as stored escapes respNoKeys/reqTpKeys and hdrGet:
//
//   - response, raw "content-encoding: gzip": the client (which asked for gzip itself) decompresses, so
//     its reads are not a prefix of what the handler wrote (respRead_spec, ReadFull_resp_spec);
//   - response, raw "transfer-encoding: chunked": the server frames the body with a Content-Length,
//     the client dechunks the handler's bytes;
//   - response, raw "x-foo": the client sees it at X-Foo (srvView: hdrGet of the raw list says "");
//   - request, raw "x-foo": the handler sees it at X-Foo (reqHdrView says "");
//   - request, raw "transfer-encoding: chunked": the server dechunks the client's body.
//
// TestRaw* show each (they PASS when Go behaves so). TestCanon* check the fixed claim: with the same keys
// set canonically (Header.Set), the body a peer reads is a prefix of (or equal to) what was written and
// the header view holds, over Go's Transport, etcd's NewTimeoutTransport (rafthttp's) and HTTP/2.
//
// Run: cd examples && GOTOOLCHAIN=go1.27.3 GOWORK=off go test ./premisefix/httphdrcanon/ -v
package httphdrcanon

import (
	"bytes"
	"compress/gzip"
	"io"
	"net/http"
	"net/http/httptest"
	"testing"
	"time"

	"go.etcd.io/etcd/client/pkg/v3/transport"
)

var chunkedHello = []byte("5\r\nhello\r\n0\r\n\r\n")

func gz(b []byte) []byte {
	var G bytes.Buffer
	zw := gzip.NewWriter(&G)
	zw.Write(b)
	zw.Close()
	return G.Bytes()
}

type client struct {
	name string
	h2   bool
	mk   func(ts *httptest.Server) http.RoundTripper
}

var clients = []client{
	{name: "h1", mk: func(ts *httptest.Server) http.RoundTripper { return &http.Transport{} }},
	{name: "etcd", mk: func(ts *httptest.Server) http.RoundTripper {
		rt, err := transport.NewTimeoutTransport(transport.TLSInfo{}, time.Second, 0, 0)
		if err != nil {
			panic(err)
		}
		return rt
	}},
	{name: "h2", h2: true, mk: func(ts *httptest.Server) http.RoundTripper { return ts.Client().Transport }},
}

// result of one exchange: what the handler saw and wrote, what the client read.
type result struct {
	srvHdr  http.Header
	srvBody []byte
	wrote   []byte
	rtErr   error
	cliHdr  http.Header
	cliBody []byte
}

// exchange serves h (which returns the bytes its writes reported written), sends a POST of body with
// setReq applied to the request's header map, and reads the whole response body.
func exchange(t *testing.T, cl client, setReq func(http.Header), body []byte, h func(w http.ResponseWriter) []byte) result {
	var res result
	done := make(chan struct{})
	ts := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		defer close(done)
		res.srvHdr = r.Header.Clone()
		res.srvBody, _ = io.ReadAll(r.Body)
		res.wrote = h(w)
	}))
	if cl.h2 {
		ts.EnableHTTP2 = true
		ts.StartTLS()
	} else {
		ts.Start()
	}
	defer ts.Close()
	req, _ := http.NewRequest("POST", ts.URL+"/x", bytes.NewReader(body))
	setReq(req.Header)
	resp, err := cl.mk(ts).RoundTrip(req)
	if err != nil {
		res.rtErr = err
	} else {
		res.cliHdr = resp.Header
		res.cliBody, _ = io.ReadAll(resp.Body)
		resp.Body.Close()
	}
	select {
	case <-done:
	case <-time.After(10 * time.Second):
		t.Fatalf("handler not done")
	}
	return res
}

func write(w http.ResponseWriter, b []byte) []byte {
	n, _ := w.Write(b)
	return b[:n]
}

func noReq(http.Header) {}

// --- the gaps (raw keys) ---

func TestRawRespContentEncoding(t *testing.T) {
	g := gz([]byte("hello"))
	for _, cl := range clients[:2] {
		r := exchange(t, cl, noReq, nil, func(w http.ResponseWriter) []byte {
			w.Header()["content-encoding"] = []string{"gzip"}
			return write(w, g)
		})
		t.Logf("%s: wrote % x, read %q", cl.name, r.wrote, r.cliBody)
		if string(r.cliBody) != "hello" || bytes.HasPrefix(r.wrote, r.cliBody) {
			t.Errorf("%s: expected the decompressed body", cl.name)
		}
	}
}

func TestRawRespTransferEncoding(t *testing.T) {
	for _, cl := range clients[:2] {
		r := exchange(t, cl, noReq, nil, func(w http.ResponseWriter) []byte {
			w.Header()["transfer-encoding"] = []string{"chunked"}
			return write(w, chunkedHello)
		})
		t.Logf("%s: wrote %q, read %q", cl.name, r.wrote, r.cliBody)
		if string(r.cliBody) != "hello" || bytes.HasPrefix(r.wrote, r.cliBody) {
			t.Errorf("%s: expected the dechunked body", cl.name)
		}
	}
}

func TestRawRespView(t *testing.T) {
	for _, cl := range clients {
		r := exchange(t, cl, noReq, nil, func(w http.ResponseWriter) []byte {
			w.Header()["x-foo"] = []string{"v"}
			return write(w, []byte("ok"))
		})
		if r.cliHdr.Get("X-Foo") != "v" {
			t.Errorf("%s: client Get(X-Foo) = %q", cl.name, r.cliHdr.Get("X-Foo"))
		}
	}
}

func TestRawReqView(t *testing.T) {
	for _, cl := range clients {
		r := exchange(t, cl, func(h http.Header) { h["x-foo"] = []string{"v"} }, []byte("b"),
			func(w http.ResponseWriter) []byte { return nil })
		if r.rtErr != nil || r.srvHdr.Get("X-Foo") != "v" {
			t.Errorf("%s: server Get(X-Foo) = %q (%v)", cl.name, r.srvHdr.Get("X-Foo"), r.rtErr)
		}
	}
}

func TestRawReqTransferEncoding(t *testing.T) {
	for _, cl := range clients[:2] {
		r := exchange(t, cl, func(h http.Header) { h["transfer-encoding"] = []string{"chunked"} }, chunkedHello,
			func(w http.ResponseWriter) []byte { return nil })
		t.Logf("%s: sent %q, the handler read %q (%v)", cl.name, chunkedHello, r.srvBody, r.rtErr)
		if r.rtErr != nil || string(r.srvBody) != "hello" {
			t.Errorf("%s: expected the dechunked request body", cl.name)
		}
	}
}

// --- the fixed claim (canonical keys) ---

// The response: keys set with Header.Set; the client reads a prefix of what the handler wrote, and sees
// the handler's value at every key Go does not set itself (srvKeys: Content-Length, Transfer-Encoding, ...).
func TestCanonResp(t *testing.T) {
	g := gz([]byte("hello"))
	type tc struct {
		k, v string
		body []byte
	}
	cases := []tc{{"X-Foo", "v", []byte("ok")}, {"X-Etcd-Cluster-Id", "abc", g},
		{"Transfer-Encoding", "chunked", chunkedHello}, {"Transfer-Encoding", "identity", chunkedHello},
		{"Transfer-Encoding", "gzip", chunkedHello}, {"Content-Length", "3", chunkedHello},
		{"Content-Length", "7", chunkedHello}, {"Content-Length", "x", chunkedHello}}
	for _, cl := range clients {
		for _, c := range cases {
			r := exchange(t, cl, noReq, nil, func(w http.ResponseWriter) []byte {
				w.Header().Set(c.k, c.v)
				return write(w, c.body)
			})
			t.Logf("%s %s: %q: wrote %d, read %d (%v)", cl.name, c.k, c.v, len(r.wrote), len(r.cliBody), r.rtErr)
			if r.rtErr != nil {
				continue // no response: allowed
			}
			if !bytes.HasPrefix(r.wrote, r.cliBody) {
				t.Errorf("%s %s: %q: read %q, not a prefix of %q", cl.name, c.k, c.v, r.cliBody, r.wrote)
			}
			if c.k == "X-Foo" || c.k == "X-Etcd-Cluster-Id" {
				if r.cliHdr.Get(c.k) != c.v {
					t.Errorf("%s: client Get(%s) = %q", cl.name, c.k, r.cliHdr.Get(c.k))
				}
			}
		}
	}
}

// The request: keys set with Header.Set; the handler reads the client's body, and sees the client's value
// at every key but reqTpKeys (Transfer-Encoding among them: Go's client writes it from the request's
// fields, not the map).
func TestCanonReq(t *testing.T) {
	for _, cl := range clients {
		for _, kv := range [][2]string{{"X-Foo", "v"}, {"X-Etcd-Cluster-Id", "abc"}, {"Transfer-Encoding", "chunked"}, {"Content-Encoding", "gzip"}} {
			r := exchange(t, cl, func(h http.Header) { h.Set(kv[0], kv[1]) }, chunkedHello,
				func(w http.ResponseWriter) []byte { return nil })
			t.Logf("%s %s: %q: handler read %q, saw %q (%v)", cl.name, kv[0], kv[1], r.srvBody, r.srvHdr.Get(kv[0]), r.rtErr)
			if r.rtErr != nil {
				t.Errorf("%s: %v", cl.name, r.rtErr)
				continue
			}
			if !bytes.Equal(r.srvBody, chunkedHello) {
				t.Errorf("%s %s: the handler read %q", cl.name, kv[0], r.srvBody)
			}
			if kv[0] != "Transfer-Encoding" && r.srvHdr.Get(kv[0]) != kv[1] {
				t.Errorf("%s: server Get(%s) = %q", cl.name, kv[0], r.srvHdr.Get(kv[0]))
			}
		}
	}
}
