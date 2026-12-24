// Package httpserveclose: the evidence for http.Serve's axiom at a listener another goroutine may close
// (Serve_implOk, #102 item 6, 2026-12-24): closed before the call or during it, Serve returns net.ErrClosed and
// does not panic, and the handlers it started keep running. Run with -race. manyserve is why the axiom lets
// a listener be served once: more than 2^20 - 1 goroutines in Accept of one listener panic.
package httpserveclose

import (
	"errors"
	"io"
	"net"
	"net/http"
	"sync"
	"testing"
	"time"
)

func listen(t *testing.T) net.Listener {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	return l
}

func serve(l net.Listener, h http.Handler) chan error {
	c := make(chan error, 1)
	go func() { c <- http.Serve(l, h) }()
	return c
}

func wantClosed(t *testing.T, c chan error) {
	t.Helper()
	select {
	case err := <-c:
		if !errors.Is(err, net.ErrClosed) {
			t.Fatalf("Serve returned %v, want net.ErrClosed", err)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("Serve did not return after Close")
	}
}

func client() *http.Client {
	return &http.Client{Transport: &http.Transport{DisableKeepAlives: true}, Timeout: 5 * time.Second}
}

func get(c *http.Client, l net.Listener) (string, error) {
	r, err := c.Get("http://" + l.Addr().String() + "/")
	if err != nil {
		return "", err
	}
	defer r.Body.Close()
	b, err := io.ReadAll(r.Body)
	return string(b), err
}

func say(s string) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) { io.WriteString(w, s) })
}

func TestCloseWhileServing(t *testing.T) {
	l := listen(t)
	c := serve(l, say("ok"))
	if b, err := get(client(), l); err != nil || b != "ok" {
		t.Fatal(b, err)
	}
	if err := l.Close(); err != nil {
		t.Fatal(err)
	}
	wantClosed(t, c)
	if _, err := get(client(), l); err == nil {
		t.Fatal("the closed address still answers")
	}
}

// The handler in flight at the close finishes, and its client gets its whole answer.
func TestCloseHandlerInFlight(t *testing.T) {
	l := listen(t)
	in, out := make(chan struct{}), make(chan struct{})
	c := serve(l, http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) {
		close(in)
		<-out
		io.WriteString(w, "late")
	}))
	type res struct {
		b   string
		err error
	}
	rc := make(chan res, 1)
	go func() { b, err := get(client(), l); rc <- res{b, err} }()
	<-in
	if err := l.Close(); err != nil {
		t.Fatal(err)
	}
	wantClosed(t, c)
	close(out)
	if r := <-rc; r.err != nil || r.b != "late" {
		t.Fatal(r)
	}
}

// A keep-alive connection accepted before the close is still served after it, by the same handler.
func TestKeepAliveAfterClose(t *testing.T) {
	l := listen(t)
	c := serve(l, say("ok"))
	cl := &http.Client{Timeout: 5 * time.Second, Transport: &http.Transport{}}
	if b, err := get(cl, l); err != nil || b != "ok" {
		t.Fatal(b, err)
	}
	l.Close()
	wantClosed(t, c)
	if b, err := get(cl, l); err != nil || b != "ok" {
		t.Fatal(b, err)
	}
}

func TestCloseBeforeServe(t *testing.T) {
	l := listen(t)
	l.Close()
	wantClosed(t, serve(l, say("ok")))
}

// The second Close (here also Serve's own, through onceCloseListener) returns an error and does not panic.
func TestCloseTwice(t *testing.T) {
	l := listen(t)
	c := serve(l, say("ok"))
	if err := l.Close(); err != nil {
		t.Fatal(err)
	}
	if err := l.Close(); !errors.Is(err, net.ErrClosed) {
		t.Fatalf("second Close: %v", err)
	}
	wantClosed(t, c)
	if err := l.Close(); !errors.Is(err, net.ErrClosed) {
		t.Fatalf("third Close: %v", err)
	}
}

// Close racing with the start of Serve, with its Accept, and with clients.
func TestCloseRace(t *testing.T) {
	for i := 0; i < 300; i++ {
		l := listen(t)
		c := serve(l, say("ok"))
		var wg sync.WaitGroup
		for j := 0; j < 3; j++ {
			wg.Add(1)
			go func() {
				defer wg.Done()
				if b, err := get(client(), l); err == nil && b != "ok" {
					t.Errorf("answer %q", b)
				}
			}()
		}
		for j := 0; j < 2; j++ {
			wg.Add(1)
			go func() { defer wg.Done(); time.Sleep(time.Duration(i) * time.Microsecond); l.Close() }()
		}
		wg.Wait()
		wantClosed(t, c)
	}
}
