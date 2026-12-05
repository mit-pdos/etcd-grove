package bodyreadfail

import (
	"bytes"
	"context"
	"crypto/tls"
	"encoding/binary"
	"errors"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"strings"
	"testing"
	"time"
)

// A hand-written HTTP/2 client (h2c, prior knowledge), so that the frames are the test's: the
// server's frames are drained and ignored.

func frame(c net.Conn, typ, flags byte, sid uint32, payload []byte) {
	h := make([]byte, 9)
	h[0], h[1], h[2] = byte(len(payload)>>16), byte(len(payload)>>8), byte(len(payload))
	h[3], h[4] = typ, flags
	binary.BigEndian.PutUint32(h[5:], sid)
	c.Write(append(h, payload...))
}

// hpack literal header field without indexing, new name, no Huffman (lengths < 127).
func hfield(b *bytes.Buffer, name, value string) {
	b.WriteByte(0)
	b.WriteByte(byte(len(name)))
	b.WriteString(name)
	b.WriteByte(byte(len(value)))
	b.WriteString(value)
}

const (
	fData     = 0
	fHeaders  = 1
	fRST      = 3
	fSettings = 4
	flEnd     = 0x1 // END_STREAM
	flEndHdrs = 0x4
)

// h2cStart opens a connection, sends the preface, SETTINGS and the HEADERS of a POST on stream 1
// (with content-length cl if cl >= 0).
func h2cStart(t *testing.T, a string, cl string) net.Conn {
	t.Helper()
	c := dial(t, a)
	c.Write([]byte("PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"))
	frame(c, fSettings, 0, 0, nil)
	go io.Copy(io.Discard, c)
	var hb bytes.Buffer
	hfield(&hb, ":method", "POST")
	hfield(&hb, ":scheme", "http")
	hfield(&hb, ":path", "/")
	hfield(&hb, ":authority", "x")
	if cl != "" {
		hfield(&hb, "content-length", cl)
	}
	frame(c, fHeaders, flEndHdrs, 1, hb.Bytes())
	return c
}

func h2probe(t *testing.T, extra int, pre func(http.ResponseWriter, *http.Request, *rec)) (string, chan rec) {
	got := make(chan rec, 1)
	a := serve(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		var o rec
		defer func() { o.panicked = recover(); got <- o }()
		o.note = r.Proto
		if pre != nil {
			pre(w, r, &o)
		}
		readLoop(&o, r.Body, extra)
		doClose(&o, r.Body)
	}), true)
	return a, got
}

// END_STREAM short of the declared content-length: the body fails ("request declared a
// Content-Length of 100 but only wrote 10 bytes", server.go endStream), sticky (pipe.err): never
// EOF; Close nil.
func TestH2ShortOfContentLength(t *testing.T) {
	a, got := h2probe(t, 3, nil)
	c := h2cStart(t, a, "100")
	frame(c, fData, 0, 1, pattern(10))
	frame(c, fData, flEnd, 1, nil)
	o := wait(t, got)
	t.Logf("%v", o)
	first := o.reads[o.firstErr()].err
	if o.note != "HTTP/2.0" || first == io.EOF || !strings.Contains(first.Error(), "declared a Content-Length") {
		t.Fatalf("expected the Content-Length error over HTTP/2, got %v (%s)", first, o.note)
	}
	allErr(t, "h2 short", o.after(), is(first))
	if o.closeErr != nil || !bytes.Equal(o.data, pattern(10)) {
		t.Fatalf("Close %v, data %d", o.closeErr, len(o.data))
	}
}

// Exact content-length, and none: EOF at the end of the stream, and again.
func TestH2Complete(t *testing.T) {
	for _, cl := range []string{"10", ""} {
		a, got := h2probe(t, 2, nil)
		c := h2cStart(t, a, cl)
		frame(c, fData, 0, 1, pattern(10))
		frame(c, fData, flEnd, 1, nil)
		o := wait(t, got)
		t.Logf("cl=%q: %v", cl, o)
		if o.reads[o.firstErr()].err != io.EOF || !bytes.Equal(o.data, pattern(10)) {
			t.Fatalf("not EOF at the end")
		}
		allErr(t, "h2 complete", o.after(), is(io.EOF))
	}
}

// RST_STREAM mid-body: a stream error, sticky; Close nil.
func TestH2Reset(t *testing.T) {
	for _, cl := range []string{"100", ""} {
		a, got := h2probe(t, 3, nil)
		c := h2cStart(t, a, cl)
		frame(c, fData, 0, 1, pattern(10))
		frame(c, fRST, 0, 1, []byte{0, 0, 0, 8}) // CANCEL
		o := wait(t, got)
		t.Logf("cl=%q: %v", cl, o)
		first := o.reads[o.firstErr()].err
		if first == io.EOF {
			t.Fatalf("EOF on a reset stream")
		}
		allErr(t, "h2 reset", o.after(), is(first))
		if o.closeErr != nil {
			t.Fatalf("Close: %v", o.closeErr)
		}
	}
}

// The response header first: HTTP/2 does not discard the body; the reads go on, EOF at the end.
func TestH2HeaderFirst(t *testing.T) {
	a, got := h2probe(t, 1, flushFirst(4096))
	c := h2cStart(t, a, "10")
	frame(c, fData, 0, 1, pattern(10))
	frame(c, fData, flEnd, 1, nil)
	o := wait(t, got)
	t.Logf("%v", o)
	if o.reads[o.firstErr()].err != io.EOF || !bytes.Equal(o.data, pattern(10)) {
		t.Fatalf("not the whole body then EOF")
	}
}

// A read deadline in the past: an error wrapping os.ErrDeadlineExceeded, sticky.
func TestH2Deadline(t *testing.T) {
	a, got := h2probe(t, 2, func(w http.ResponseWriter, r *http.Request, o *rec) {
		if err := http.NewResponseController(w).SetReadDeadline(time.Now().Add(-time.Second)); err != nil {
			o.note += " SetReadDeadline: " + err.Error()
		}
	})
	h2cStart(t, a, "100")
	o := wait(t, got)
	t.Logf("%v", o)
	first := o.reads[o.firstErr()].err
	if !errors.Is(first, os.ErrDeadlineExceeded) {
		t.Fatalf("expected a deadline error, got %v", first)
	}
	allErr(t, "h2 deadline", o.after(), is(first))
}

// MaxBytesReader over an HTTP/2 body failing: the wrapper's error is the wrapped one, sticky, and
// the wrapped reader is not called again.
func TestH2MaxBytes(t *testing.T) {
	got := make(chan mbRec, 1)
	a := serve(t, mbProbe(got, 100), true)
	c := h2cStart(t, a, "100")
	frame(c, fData, 0, 1, pattern(10))
	frame(c, fData, flEnd, 1, nil)
	o := <-got
	t.Logf("%v; wrapped calls %d, error %v, after error %v", o.rec, o.g.calls, o.g.failed, o.g.afterFail)
	if o.panicked != nil || o.g.afterFail {
		t.Fatalf("panicked or wrapped read after its error")
	}
	allErr(t, "h2 maxbytes", o.after(), is(o.reads[o.firstErr()].err))
}

// slowBody yields first, then blocks until ctx is done (then fails, a cancelled upload).
type slowBody struct {
	first []byte
	ctx   context.Context
}

func (s *slowBody) Read(p []byte) (int, error) {
	if len(s.first) > 0 {
		n := copy(p, s.first)
		s.first = s.first[n:]
		return n, nil
	}
	<-s.ctx.Done()
	return 0, s.ctx.Err()
}

// HTTP/2 over TLS with Go's own client, its request cancelled mid-upload (with and without a
// Content-Length): the client resets the stream; the handler's Read fails, sticky; Close nil.
func TestH2TLSCancelled(t *testing.T) {
	for _, cl := range []int64{1000, -1} {
		got := make(chan rec, 1)
		firstBytes := make(chan struct{})
		srv := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			var o rec
			defer func() { o.panicked = recover(); got <- o }()
			o.note = r.Proto
			p := make([]byte, 10)
			_, err := io.ReadFull(r.Body, p)
			o.data = append(o.data, p...)
			close(firstBytes)
			if err != nil {
				o.note += " ReadFull: " + err.Error()
			}
			readLoop(&o, r.Body, 3)
			doClose(&o, r.Body)
		}))
		srv.EnableHTTP2 = true
		srv.StartTLS()
		cli := srv.Client()
		cli.Transport.(*http.Transport).TLSClientConfig = &tls.Config{InsecureSkipVerify: true}
		cli.Transport.(*http.Transport).ForceAttemptHTTP2 = true
		ctx, cancel := context.WithCancel(context.Background())
		req, _ := http.NewRequestWithContext(ctx, "POST", srv.URL, &slowBody{first: pattern(10), ctx: ctx})
		req.ContentLength = cl
		go func() { <-firstBytes; cancel() }()
		_, err := cli.Do(req)
		o := wait(t, got)
		srv.Close()
		t.Logf("cl=%d: client %v; handler %v", cl, err, o)
		if o.note[:8] != "HTTP/2.0" {
			t.Fatalf("not HTTP/2: %s", o.note)
		}
		first := o.reads[o.firstErr()].err
		if first == io.EOF {
			t.Fatalf("EOF on a cancelled upload")
		}
		allErr(t, "h2 tls cancelled", o.after(), is(first))
		if o.closeErr != nil {
			t.Fatalf("Close: %v", o.closeErr)
		}
	}
}
