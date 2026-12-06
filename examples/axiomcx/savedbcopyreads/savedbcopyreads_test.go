package savedbcopyreads

import (
	"net"
	"os"
	"path/filepath"
	"syscall"
	"testing"
)

func mustPanic(t *testing.T, f func()) {
	t.Helper()
	defer func() {
		r := recover()
		if r == nil {
			t.Fatalf("no panic")
		}
		t.Logf("panic: %v", r)
	}()
	f()
}

func TestSyscallConnPanic(t *testing.T) { mustPanic(t, func() { RunPanic(t.TempDir()) }) }
func TestLimitedPanic(t *testing.T)     { mustPanic(t, func() { RunLimited(t.TempDir()) }) }

func TestSplice(t *testing.T) {
	fds, err := syscall.Socketpair(syscall.AF_UNIX, syscall.SOCK_STREAM, 0)
	if err != nil {
		t.Fatal(err)
	}
	f0 := os.NewFile(uintptr(fds[0]), "a")
	f1 := os.NewFile(uintptr(fds[1]), "b")
	c0, err := net.FileConn(f0)
	if err != nil {
		t.Fatal(err)
	}
	c1, err := net.FileConn(f1)
	if err != nil {
		t.Fatal(err)
	}
	f0.Close() // FileConn dups the descriptor: close the originals, so c1.Close() is the peer's EOF
	f1.Close()
	img := []byte("NOT THE EMPTY STREAM: any bytes, e.g. a bbolt image of txid 2^61")
	go func() { c1.Write(img); c1.Close() }()
	dir := t.TempDir()
	mustPanic(t, func() { RunSplice(dir, c0.(*net.UnixConn)) })
	bs, _ := os.ReadFile(filepath.Join(dir, "0000000000000001.snap.db"))
	t.Logf("saved file: %q", bs)
}
