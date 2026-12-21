// Package transporterrtree is the Go evidence for `transportErrEtcdTree.law`
// (Proof/go_etcd_io/etcd/server/v3/etcdserver/HashKVPeerDefs.lean; #99, helper "http", 2026-12-19):
// an error net/http's client returns from Do, or from a Read of a response body, has no
// rpctypes.EtcdError in its error tree, so errors.Is(err, rpctypes.ErrX) compares no EtcdError of
// the tree with the target (InitialCheck's errors.Is(p.err, rpctypes.ErrFutureRev/ErrCompacted/
// ErrClusterIDMismatch), corrupt.go). Each case makes Do or a body Read fail the ways the HTTP
// boundary's examples do: connection refused, a context deadline (WithTimeout) and a cancel
// (Request.Cancel, as HashByRev sets it), the server closing the connection mid-body, an unparsable
// host, and a server that never answers (the client's own deadline).
// A request context made by WithCancelCause and cancelled with rpctypes.ErrGRPCNoLeader (the causes
// v3rpc.ctxCauseOk admits; coordinator-E, #99 7895916823) is the last case.
package transporterrtree

import (
	"context"
	"errors"
	"io"
	"net"
	"net/http"
	"testing"
	"time"

	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
)

func noEtcdError(t *testing.T, name string, err error) {
	t.Helper()
	if err == nil {
		t.Fatalf("%s: no error", name)
	}
	var e rpctypes.EtcdError
	if errors.As(err, &e) {
		t.Errorf("%s: an EtcdError in the tree of %v", name, err)
	}
	for _, target := range []error{rpctypes.ErrFutureRev, rpctypes.ErrCompacted, rpctypes.ErrClusterIDMismatch} {
		if errors.Is(err, target) {
			t.Errorf("%s: errors.Is(%v, %v)", name, err, target)
		}
	}
	t.Logf("%s: %T %v", name, err, err)
}

func client() *http.Client {
	return &http.Client{Transport: &http.Transport{},
		CheckRedirect: func(*http.Request, []*http.Request) error { return http.ErrUseLastResponse }}
}

func refusedAddr(t *testing.T) string {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	a := l.Addr().String()
	l.Close()
	return a
}

func TestDoRefused(t *testing.T) {
	req, _ := http.NewRequest("GET", "http://"+refusedAddr(t)+"/members/hashkv", nil)
	_, err := client().Do(req)
	noEtcdError(t, "refused", err)
}

func silentServer(t *testing.T) string {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	go func() {
		for {
			c, err := l.Accept()
			if err != nil {
				return
			}
			go func() { io.Copy(io.Discard, c) }() // reads the request, never answers
		}
	}()
	return l.Addr().String()
}

func TestDoDeadline(t *testing.T) {
	ctx, cancel := context.WithTimeout(context.Background(), 50*time.Millisecond)
	defer cancel()
	req, _ := http.NewRequest("GET", "http://"+silentServer(t)+"/members/hashkv", nil)
	req = req.WithContext(ctx)
	req.Cancel = ctx.Done() //nolint:staticcheck // as HashByRev
	_, err := client().Do(req)
	noEtcdError(t, "deadline", err)
}

func TestDoCanceled(t *testing.T) {
	ctx, cancel := context.WithTimeout(context.Background(), time.Minute)
	req, _ := http.NewRequest("GET", "http://"+silentServer(t)+"/members/hashkv", nil)
	req = req.WithContext(ctx)
	req.Cancel = ctx.Done() //nolint:staticcheck // as HashByRev
	go func() { time.Sleep(50 * time.Millisecond); cancel() }()
	_, err := client().Do(req)
	noEtcdError(t, "canceled", err)
}

func TestBodyClosedMidway(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	go func() {
		c, err := l.Accept()
		if err != nil {
			return
		}
		buf := make([]byte, 4096)
		c.Read(buf)
		c.Write([]byte("HTTP/1.1 200 OK\r\nContent-Length: 1000\r\nContent-Type: application/json\r\n\r\n{\"header\":"))
		c.Close()
	}()
	req, _ := http.NewRequest("GET", "http://"+l.Addr().String()+"/members/hashkv", nil)
	resp, err := client().Do(req)
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	_, err = io.ReadAll(resp.Body)
	noEtcdError(t, "mid-body", err)
}

func TestBodyDeadlineMidway(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	done := make(chan struct{})
	defer close(done)
	go func() {
		c, err := l.Accept()
		if err != nil {
			return
		}
		buf := make([]byte, 4096)
		c.Read(buf)
		c.Write([]byte("HTTP/1.1 200 OK\r\nContent-Length: 1000\r\n\r\n{"))
		<-done
		c.Close()
	}()
	ctx, cancel := context.WithTimeout(context.Background(), 100*time.Millisecond)
	defer cancel()
	req, _ := http.NewRequest("GET", "http://"+l.Addr().String()+"/members/hashkv", nil)
	req = req.WithContext(ctx)
	req.Cancel = ctx.Done() //nolint:staticcheck // as HashByRev
	resp, err := client().Do(req)
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	_, err = io.ReadAll(resp.Body)
	noEtcdError(t, "body deadline", err)
}

func TestDoBadHost(t *testing.T) {
	req, _ := http.NewRequest("GET", "http://no-such-host.invalid:1/members/hashkv", nil)
	_, err := client().Do(req)
	noEtcdError(t, "bad host", err)
}

// The cause case (coordinator-E, #99 7895916823): `transportErrEtcdTree_okP` holds at a context whose
// causes are `v3rpc.ctxCauseOk`'s, `context.Canceled`, `DeadlineExceeded` or `rpctypes.ErrGRPCNoLeader`
// (grpc's *status.Error, whose Is returns false at a target that is not a *status.Error). A request context
// made by WithCancelCause and cancelled with ErrGRPCNoLeader: Do's error, and a body read's error once the
// context is cancelled mid-body, hold no EtcdError, and errors.Is against the rpctypes errors returns false.
func noLeaderCtx(t *testing.T) (context.Context, func()) {
	ctx, cancel := context.WithCancelCause(context.Background())
	t.Cleanup(func() { cancel(nil) })
	return ctx, func() { cancel(rpctypes.ErrGRPCNoLeader) }
}

func logCause(t *testing.T, name string, err error) {
	t.Helper()
	t.Logf("%s: cause ErrGRPCNoLeader in the tree: %v", name, errors.Is(err, rpctypes.ErrGRPCNoLeader))
}

func TestDoNoLeaderCause(t *testing.T) {
	for _, setCancel := range []bool{false, true} {
		ctx, cancel := noLeaderCtx(t)
		req, _ := http.NewRequest("GET", "http://"+silentServer(t)+"/members/hashkv", nil)
		req = req.WithContext(ctx)
		if setCancel {
			req.Cancel = ctx.Done() //nolint:staticcheck // as HashByRev
		}
		go func() { time.Sleep(50 * time.Millisecond); cancel() }()
		_, err := client().Do(req)
		name := "no-leader cause, Do"
		if setCancel {
			name += " (req.Cancel set)"
		}
		noEtcdError(t, name, err)
		logCause(t, name, err)
	}
}

func TestBodyNoLeaderCause(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	done := make(chan struct{})
	defer close(done)
	go func() {
		c, err := l.Accept()
		if err != nil {
			return
		}
		buf := make([]byte, 4096)
		c.Read(buf)
		c.Write([]byte("HTTP/1.1 200 OK\r\nContent-Length: 1000\r\n\r\n{"))
		<-done
		c.Close()
	}()
	ctx, cancel := noLeaderCtx(t)
	req, _ := http.NewRequest("GET", "http://"+l.Addr().String()+"/members/hashkv", nil)
	req = req.WithContext(ctx)
	req.Cancel = ctx.Done() //nolint:staticcheck // as HashByRev
	resp, err := client().Do(req)
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	go func() { time.Sleep(50 * time.Millisecond); cancel() }()
	_, err = io.ReadAll(resp.Body)
	noEtcdError(t, "no-leader cause, body", err)
	logCause(t, "no-leader cause, body", err)
}
