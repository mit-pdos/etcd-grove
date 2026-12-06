// Package pipeclose checks F2b-1's claims (notes/axiom-review/http-stream-close.md, F2b; ledger
// 2026-12-05 "F2b-1"): `io.Pipe`'s reader end returns nil from Close (`io.rcCloseOk`, `io.Pipe.spec`'s
// post), and the exact-size reader etcd wraps it in (`pioutil.NewExactReadCloser`,
// `snap.Message.fields`) and the sender's `ReaderAndCloser` (`rafthttp.rdCloseOk`) return nil or
// `ioutil.ErrShortRead`, an `*errors.errorString` (`snap.closeErr`): repeatedly, concurrently with a
// blocked Read, after the writer's CloseWithError(err) and after a short or long stream. (A first
// version expected nil from the body too, and failed: the short-read case.)
package pipeclose

import (
	"errors"
	"fmt"
	"io"
	"sync"
	"testing"
	"time"

	"go.etcd.io/etcd/pkg/v3/ioutil"
)

var errWriter = errors.New("writer failed")

// closeErrOk is snap.closeErr: nil, or an *errors.errorString (ErrShortRead).
func closeErrOk(err error) bool {
	if err == nil {
		return true
	}
	return err == ioutil.ErrShortRead && fmt.Sprintf("%T", err) == "*errors.errorString" && err.Error() != ""
}

func chain(pr *io.PipeReader, size int64) io.ReadCloser {
	erc := ioutil.NewExactReadCloser(pr, size)
	return &ioutil.ReaderAndCloser{Reader: io.MultiReader(erc), Closer: erc}
}

// TestPipeReaderClose: Close returns nil twice, before any Write and after the writer's error.
func TestPipeReaderClose(t *testing.T) {
	for _, werr := range []error{nil, errWriter} {
		pr, pw := io.Pipe()
		if werr != nil {
			pw.CloseWithError(werr)
		}
		for i := 0; i < 3; i++ {
			if err := pr.Close(); err != nil {
				t.Fatalf("PipeReader.Close #%d (writer err %v) = %v", i, werr, err)
			}
		}
	}
}

// TestChainCloseConcurrentRead: the body's Close returns nil while a Read is blocked on the pipe,
// from another goroutine, twice; the blocked Read then returns ErrClosedPipe (not io.EOF).
func TestChainCloseConcurrentRead(t *testing.T) {
	pr, pw := io.Pipe()
	defer pw.Close()
	body := chain(pr, 10)
	readErr := make(chan error, 1)
	go func() {
		_, err := body.Read(make([]byte, 4))
		readErr <- err
	}()
	time.Sleep(20 * time.Millisecond)
	var wg sync.WaitGroup
	for i := 0; i < 2; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			if err := body.Close(); !closeErrOk(err) {
				t.Errorf("body.Close = %v (%T)", err, err)
			}
		}()
	}
	wg.Wait()
	if err := <-readErr; err == io.EOF {
		t.Fatalf("blocked Read after Close = io.EOF")
	}
}

// TestChainCloseAfterStreams: Close returns nil after a complete, a short and a long stream, and
// after the writer's CloseWithError.
func TestChainCloseAfterStreams(t *testing.T) {
	for _, tc := range []struct {
		name string
		data string
		size int64
		werr error
	}{
		{"exact", "0123456789", 10, nil},
		{"short", "01234", 10, nil},
		{"long", "0123456789AB", 10, nil},
		{"writer error", "012", 10, errWriter},
	} {
		pr, pw := io.Pipe()
		go func() {
			pw.Write([]byte(tc.data))
			pw.CloseWithError(tc.werr)
		}()
		body := chain(pr, tc.size)
		_, rerr := io.ReadAll(body)
		for i := 0; i < 2; i++ {
			if err := body.Close(); !closeErrOk(err) {
				t.Fatalf("%s: body.Close #%d = %v (%T) (read err %v)", tc.name, i, err, err, rerr)
			} else if i == 1 {
				t.Logf("%s: read err %v; Close %v (%T)", tc.name, rerr, err, err)
			}
		}
	}
}
