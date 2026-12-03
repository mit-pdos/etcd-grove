package grpcdifftest_test

import (
	"fmt"
	"io"
	"net"
	"os"
	"sync"
	"syscall"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials/insecure"

	"models.lab/internal/grpcdifftest/svc"
)

// fullListener listens on a fresh loopback address with an accept queue of one connection, which
// a filler connection takes: the kernel drops the SYNs of later connections, so a dial to it
// hangs (retrying) until the queue is drained (accept) or the dial gives up.
func fullListener(t *testing.T) (addr string, accept func() net.Listener) {
	t.Helper()
	fd, err := syscall.Socket(syscall.AF_INET, syscall.SOCK_STREAM|syscall.SOCK_CLOEXEC, 0)
	if err != nil {
		t.Fatal(err)
	}
	if err := syscall.Bind(fd, &syscall.SockaddrInet4{Addr: [4]byte{127, 0, 0, 1}}); err != nil {
		t.Fatal(err)
	}
	if err := syscall.Listen(fd, 0); err != nil {
		t.Fatal(err)
	}
	sa, err := syscall.Getsockname(fd)
	if err != nil {
		t.Fatal(err)
	}
	addr = fmt.Sprintf("127.0.0.1:%d", sa.(*syscall.SockaddrInet4).Port)
	f := os.NewFile(uintptr(fd), "full-listener")
	filler, err := net.DialTimeout("tcp", addr, time.Second)
	if err != nil {
		t.Fatal("filler:", err)
	}
	t.Cleanup(func() { filler.Close(); f.Close() })
	// The queue is full once a second connection cannot complete.
	if c, err := net.DialTimeout("tcp", addr, 300*time.Millisecond); err == nil {
		c.Close()
		t.Skip("the accept queue does not fill here: a second connection completed")
	}
	return addr, func() net.Listener {
		l, err := net.FileListener(f)
		if err != nil {
			t.Fatal(err)
		}
		return l
	}
}

// TestCloseDuringDial: ClientConn.Close while the connection of a call's attempt is still being
// dialed (its SYNs dropped by a full accept queue). The call fails with Canceled "grpc: the
// client connection is closing" at once (it does not wait for the dial), Close returns at once,
// and every connection the dial may still make after Close (once the queue drains: grpc-go cancels
// its dial, the model's goes on and abandonDial closes what it gets) is closed by the client.
func TestCloseDuringDial(t *testing.T) {
	addr, accept := fullListener(t)
	cc, err := grpc.NewClient(addr, grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	c := svc.NewEchoClient(cc)
	done := make(chan error, 1)
	go func() {
		_, err := c.Unary(ctx5(t), svc.M(fresh()+" echo"))
		done <- err
	}()
	time.Sleep(500 * time.Millisecond)
	select {
	case err := <-done:
		t.Fatalf("the call ended before Close: %v", err)
	default:
	}
	start := time.Now()
	if err := cc.Close(); err != nil {
		t.Fatal(err)
	}
	if d := time.Since(start); d > time.Second {
		t.Fatalf("Close took %v", d)
	}
	select {
	case err := <-done:
		wantStatus(t, err, codes.Canceled, "grpc: the client connection is closing")
	case <-time.After(2 * time.Second):
		t.Fatal("the call did not end after Close")
	}
	if d := time.Since(start); d > 2*time.Second {
		t.Fatalf("the call ended %v after Close", d)
	}
	// Drain the queue: a dial still going on may now connect (the kernel retransmits its SYN
	// within seconds); the client must close every such connection.
	l := accept()
	var mu sync.Mutex
	open, accepted := 0, 0
	go func() {
		for {
			s, err := l.Accept()
			if err != nil {
				return
			}
			mu.Lock()
			open++
			accepted++
			mu.Unlock()
			go func() {
				s.SetReadDeadline(time.Now().Add(60 * time.Second))
				io.Copy(io.Discard, s) // the filler's end is closed by Cleanup, the client's by it
				s.Close()
				mu.Lock()
				open--
				mu.Unlock()
			}()
		}
	}()
	time.Sleep(4 * time.Second) // the SYN retransmissions at 1 s and 3 s
	l.Close()
	// grpc-go closes a late connection at once (Close cancels its connect context); the model's
	// dial reads the server's preface until its deadline, minConnectTimeout (20 s) from the
	// dial's start, then closes it: allowed (timing only), so the bound is that deadline.
	for deadline := start.Add(25 * time.Second); ; time.Sleep(50 * time.Millisecond) {
		mu.Lock()
		n := open
		mu.Unlock()
		if n <= 1 { // the filler, closed only at Cleanup
			break
		}
		if time.Now().After(deadline) {
			t.Fatalf("%d late connections still open %v after Close", n-1, time.Since(start))
		}
	}
	mu.Lock()
	t.Logf("%d late connections, all closed %v after Close", accepted-1, time.Since(start))
	mu.Unlock()
}
