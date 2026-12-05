// Package readallclose is the Go check behind http.ReadAll_spec's post giving back the reader's
// state (#85 hashkv3, 2026-12-04; Proof/net/http/Boundary.lean; review
// notes/axiom-review/http-readall-src.md): a handler doing etcd's hashKVHandler.ServeHTTP pattern
// (server/etcdserver/corrupt.go: `defer r.Body.Close()`, then `b, err := io.ReadAll(r.Body)`), on a
// real go1.27.3 net/http server, after a full read and after failed ones.
//
// What the review claims, checked here:
//   - io.ReadAll returns nil only after the body's last byte, with all of it (TestFullRead);
//   - on a failed read (the connection ends before the declared Content-Length, from a raw client
//     or from Go's own client cancelled mid-upload) it returns an error and a prefix of what was
//     sent, the bytes of a Read returning n > 0 with an error included (TestTruncated*,
//     TestReadAllKeepsBytesWithError);
//   - the deferred Close then returns without panicking, with nil or an error whose Error()
//     returns, and the handler returns.
//
// And the review's finding against http.bodyRead_spec (not against ReadAll_spec):
// TestReadAfterUnexpectedEOF shows that a Read of an HTTP/1 body after io.ErrUnexpectedEOF returns
// (0, io.EOF) (go1.27.3 net/http/transfer.go:861-885: sawEOF is set before the error is replaced),
// at a state short of the request's bytes, where bodyRead_spec promises EOF only at the end.
package readallclose

import (
	"bufio"
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"testing"
	"time"
)

// What the handler saw.
type obs struct {
	b        []byte
	err      error
	closeErr error
	closeMsg string // closeErr.Error(), called inside the handler
	panicked any
	// The extra Read after a failed ReadAll (TestReadAfterUnexpectedEOF only).
	extraN   int
	extraErr error
}

// hashKVLike is etcd's pattern: defer r.Body.Close(), then io.ReadAll(r.Body). The deferred call is
// wrapped only to record Close's result; extra makes one more Read after a failed ReadAll.
func hashKVLike(got chan<- obs, extra bool) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		var o obs
		defer func() {
			o.panicked = recover()
			got <- o
		}()
		defer func() {
			o.closeErr = r.Body.Close()
			if o.closeErr != nil {
				o.closeMsg = o.closeErr.Error()
			}
		}()
		o.b, o.err = io.ReadAll(r.Body)
		if o.err != nil && extra {
			o.extraN, o.extraErr = r.Body.Read(make([]byte, 64))
		}
		if o.err != nil {
			http.Error(w, "error reading body", http.StatusBadRequest)
			return
		}
		w.Write([]byte("ok"))
	})
}

func serve(t *testing.T, h http.Handler) net.Addr {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	go http.Serve(l, h)
	return l.Addr()
}

func pattern(n int) []byte {
	b := make([]byte, n)
	for i := range b {
		b[i] = byte(i*7 + i/251)
	}
	return b
}

func wait(t *testing.T, got <-chan obs) obs {
	t.Helper()
	select {
	case o := <-got:
		return o
	case <-time.After(20 * time.Second):
		t.Fatal("handler did not return")
		return obs{}
	}
}

func checkCommon(t *testing.T, o obs, sent []byte) {
	t.Helper()
	if o.panicked != nil {
		t.Fatalf("handler panicked: %v", o.panicked)
	}
	if !bytes.HasPrefix(sent, o.b) {
		t.Fatalf("ReadAll's %d bytes are not a prefix of the %d sent", len(o.b), len(sent))
	}
	if o.closeErr != nil && o.closeMsg == "" {
		t.Fatalf("Close's error has an empty Error(): %#v", o.closeErr)
	}
}

// (a) A full read: nil, all the bytes; the deferred Close returns.
func TestFullRead(t *testing.T) {
	for _, n := range []int{0, 1, 511, 512, 513, 100 << 10, 3 << 20} {
		got := make(chan obs, 1)
		a := serve(t, hashKVLike(got, false))
		sent := pattern(n)
		resp, err := http.Post("http://"+a.String(), "application/octet-stream", bytes.NewReader(sent))
		if err != nil {
			t.Fatal(err)
		}
		io.Copy(io.Discard, resp.Body)
		resp.Body.Close()
		o := wait(t, got)
		checkCommon(t, o, sent)
		if o.err != nil || !bytes.Equal(o.b, sent) {
			t.Fatalf("n=%d: err=%v, read %d bytes", n, o.err, len(o.b))
		}
		t.Logf("n=%d: ReadAll nil, %d bytes; Close=%v; status %d", n, len(o.b), o.closeErr, resp.StatusCode)
	}
}

// rawTruncated sends a POST declaring declared bytes, writes sent in pieces, then ends the
// connection (half-close or full close).
func rawTruncated(t *testing.T, a net.Addr, declared int, sent []byte, half bool) {
	t.Helper()
	c, err := net.Dial("tcp", a.String())
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	fmt.Fprintf(c, "POST / HTTP/1.1\r\nHost: x\r\nContent-Length: %d\r\n\r\n", declared)
	for off := 0; off < len(sent); off += 4096 {
		end := min(off+4096, len(sent))
		if _, err := c.Write(sent[off:end]); err != nil {
			t.Fatal(err)
		}
		if off == 0 {
			time.Sleep(20 * time.Millisecond) // the handler's first Read returns these alone
		}
	}
	time.Sleep(20 * time.Millisecond)
	if half {
		c.(*net.TCPConn).CloseWrite()
		// The handler's answer, if it gets through.
		resp, err := http.ReadResponse(bufio.NewReader(c), nil)
		if err == nil {
			t.Logf("client: status %d", resp.StatusCode)
		} else {
			t.Logf("client: no response (%v)", err)
		}
	}
}

// (b) A failed read: the connection ends before the declared length. ReadAll returns an error and
// a prefix; the deferred Close returns.
func TestTruncatedRaw(t *testing.T) {
	for _, tc := range []struct {
		declared, sent int
		half           bool
	}{{10, 0, true}, {1000, 10, true}, {1000, 10, false}, {200 << 10, 100 << 10, true}, {200 << 10, 100 << 10, false}} {
		got := make(chan obs, 1)
		a := serve(t, hashKVLike(got, false))
		sent := pattern(tc.sent)
		rawTruncated(t, a, tc.declared, sent, tc.half)
		o := wait(t, got)
		checkCommon(t, o, sent)
		if o.err == nil {
			t.Fatalf("%+v: ReadAll returned nil after %d of %d bytes", tc, len(o.b), tc.declared)
		}
		t.Logf("%+v: ReadAll %d bytes, err=%v; Close=%v", tc, len(o.b), o.err, o.closeErr)
	}
}

// slowBody yields first, then blocks until ctx is done (then fails, as a cancelled upload).
type slowBody struct {
	first []byte
	ctx   context.Context
	done  bool
}

func (s *slowBody) Read(p []byte) (int, error) {
	if !s.done {
		n := copy(p, s.first)
		s.first = s.first[n:]
		if len(s.first) == 0 {
			s.done = true
		}
		return n, nil
	}
	<-s.ctx.Done()
	return 0, s.ctx.Err()
}

// (b') The same from Go's own client, its request cancelled mid-upload (the transport closes the
// connection).
func TestTruncatedGoClient(t *testing.T) {
	got := make(chan obs, 1)
	a := serve(t, hashKVLike(got, false))
	sent := pattern(64 << 10)
	ctx, cancel := context.WithCancel(context.Background())
	req, _ := http.NewRequestWithContext(ctx, "POST", "http://"+a.String(), &slowBody{first: sent, ctx: ctx})
	req.ContentLength = 1 << 20
	go func() { time.Sleep(200 * time.Millisecond); cancel() }()
	_, err := http.DefaultClient.Do(req)
	o := wait(t, got)
	checkCommon(t, o, sent)
	if o.err == nil {
		t.Fatalf("ReadAll returned nil after %d bytes", len(o.b))
	}
	t.Logf("client: %v; handler: ReadAll %d bytes, err=%v; Close=%v", err, len(o.b), o.err, o.closeErr)
}

// io.ReadAll keeps the bytes of a Read returning n > 0 with an error (io.go:722-729).
type oneShot struct{ done bool }

var errX = errors.New("x")

func (r *oneShot) Read(p []byte) (int, error) {
	if r.done {
		panic("Read after an error")
	}
	r.done = true
	return copy(p, "abc"), errX
}

func TestReadAllKeepsBytesWithError(t *testing.T) {
	b, err := io.ReadAll(&oneShot{})
	if err != errX || string(b) != "abc" {
		t.Fatalf("got %q, %v", b, err)
	}
}

// The finding against http.bodyRead_spec: after io.ErrUnexpectedEOF, the body's next Read returns
// (0, io.EOF), short of the request's declared bytes.
func TestReadAfterUnexpectedEOF(t *testing.T) {
	got := make(chan obs, 1)
	a := serve(t, hashKVLike(got, true))
	sent := pattern(10)
	rawTruncated(t, a, 1000, sent, true)
	o := wait(t, got)
	checkCommon(t, o, sent)
	t.Logf("ReadAll %d of 1000 bytes, err=%v; then Read = (%d, %v); Close=%v",
		len(o.b), o.err, o.extraN, o.extraErr, o.closeErr)
	if o.err != io.ErrUnexpectedEOF || o.extraN != 0 || o.extraErr != io.EOF || len(o.b) != 10 {
		t.Fatalf("expected ErrUnexpectedEOF after 10 bytes, then (0, io.EOF)")
	}
}
