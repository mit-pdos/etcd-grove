// Package savedbcopyreads (notes/axiom-review/savedbfrom-copyreads.md; #88 F1 with WriteTo
// excluded): SaveDBFrom of a reader with no WriteTo method, which io.Copy hands to *os.File.ReadFrom (go1.27.3 io/io.go:414). On Linux that
// calls the source's SyscallConn (os/zero_copy_linux.go, spliceToFile -> getPollFDAndNetwork) and,
// for a stream socket, splices from the socket, never calling the source's Read; it also unwraps
// an *io.LimitedReader (os/zero_copy_posix.go:26, tryLimitedReader).
package savedbcopyreads

import (
	"io"
	"net"
	"os"
	"path/filepath"
	"syscall"

	"go.etcd.io/etcd/server/v3/etcdserver/api/snap"
	"go.uber.org/zap"
)

// P's Read returns EOF at once (the empty stream); its SyscallConn panics. No WriteTo.
type P struct{}

func (P) Read(p []byte) (int, error)            { return 0, io.ErrUnexpectedEOF }
func (P) SyscallConn() (syscall.RawConn, error) { panic("SyscallConn called by SaveDBFrom") }

func RunPanic(dir string) {
	ss := snap.New(zap.NewNop(), dir)
	ss.SaveDBFrom(P{}, 1)
}

// RunLimited: the same through an *io.LimitedReader (no WriteTo, no SyscallConn of its own).
func RunLimited(dir string) {
	ss := snap.New(zap.NewNop(), dir)
	ss.SaveDBFrom(&io.LimitedReader{R: P{}, N: 1 << 20}, 1)
}

// S's Read returns EOF at once (the empty stream); its SyscallConn is a Unix stream socket's.
// No WriteTo.
type S struct{ c *net.UnixConn }

func (S) Read(p []byte) (int, error)              { return 0, io.EOF }
func (s S) SyscallConn() (syscall.RawConn, error) { return s.c.SyscallConn() }

// RunSplice saves the empty stream of S; panics if the saved file is not empty. The peer of c
// holds img.
func RunSplice(dir string, c *net.UnixConn) int64 {
	ss := snap.New(zap.NewNop(), dir)
	n, err := ss.SaveDBFrom(S{c}, 1)
	if err != nil {
		return n
	}
	bs, err := os.ReadFile(filepath.Join(dir, "0000000000000001.snap.db"))
	if err != nil {
		return n
	}
	if len(bs) != 0 {
		panic("saved file is not the empty stream")
	}
	return n
}
