// Package streamreaderr checks the claims of F2b-2's chain (notes/axiom-review/stream-read-errstr.md;
// ledger 2026-12-05 "F2b-2's chain"): the snapshot sender's body, `io.MultiReader(buf,
// ReaderAndCloser{exact(pr)})` over a pipe whose writer closes with `CloseWithError(err)`, returns from
// its `Read`s only `io.EOF` (at a complete stream) or an error whose `Error()` returns and whose
// `errors.Is` walk returns (`http.errStrOk`): the writer's error itself (passed on unchanged by the
// exact reader and `MultiReader`), `ErrShortRead`/`ErrExpectEOF` (the exact reader), or
// `ErrClosedPipe` (the reader end closed by the message's `Close`). And that it is the writer's
// error itself: one whose `Is` panics would reach the reader (why `CloseWithError`'s premise asks
// `errStrOk` of it).
package streamreaderr

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"testing"
	"time"

	"go.etcd.io/etcd/pkg/v3/ioutil"
)

var errSentinel = errors.New("sentinel")

type isPanic struct{}

func (isPanic) Error() string        { return "isPanic" }
func (isPanic) Is(target error) bool { panic("Is") }

// body is createSnapBody's reader over the pipe's reader end: the envelope, then the exact reader.
func body(pr *io.PipeReader, env []byte, size int64) (io.Reader, io.Closer) {
	erc := ioutil.NewExactReadCloser(pr, size)
	return io.MultiReader(bytes.NewBuffer(env), erc), erc
}

// drain reads to the first error, returning the bytes and that error.
func drain(r io.Reader) ([]byte, error) {
	var out []byte
	p := make([]byte, 7)
	for {
		n, err := r.Read(p)
		out = append(out, p[:n]...)
		if err != nil {
			return out, err
		}
	}
}

// errStr: the error's Error() returns, errors.Is returns, and the error is not io.EOF.
func errStr(t *testing.T, what string, err error) {
	t.Helper()
	if err == nil || err == io.EOF {
		t.Fatalf("%s: err = %v", what, err)
	}
	_ = err.Error()
	_ = errors.Is(err, errSentinel)
}

func writer(pw *io.PipeWriter, data []byte, cerr error) {
	go func() {
		pw.Write(data)
		pw.CloseWithError(cerr)
	}()
}

// TestCompleteStream: an exact stream and a nil close: io.EOF after env ++ data.
func TestCompleteStream(t *testing.T) {
	pr, pw := io.Pipe()
	r, _ := body(pr, []byte("env"), 5)
	writer(pw, []byte("hello"), nil)
	out, err := drain(r)
	if err != io.EOF || string(out) != "envhello" {
		t.Fatalf("out %q err %v", out, err)
	}
}

// TestWriterError: the writer's CloseWithError(e) reaches the body's Read unchanged, for an
// errors.New error and a fmt.Errorf one (bbolt's meta-page error), once all the size's bytes came;
// before that the exact reader returns ErrShortRead in its place (TestWriterErrorEarly).
func TestWriterError(t *testing.T) {
	for _, e := range []error{errors.New("bbolt: read failed"), fmt.Errorf("meta %d copy: %s", 0, "x")} {
		pr, pw := io.Pipe()
		r, _ := body(pr, []byte("env"), 3)
		writer(pw, []byte("abc"), e)
		_, err := drain(r)
		if err != e {
			t.Fatalf("Read error = %v (%T), want the writer's %v", err, err, e)
		}
		errStr(t, "writer error", err)
	}
}

// TestWriterErrorEarly: the writer's error before the size's bytes: the exact reader's ErrShortRead.
func TestWriterErrorEarly(t *testing.T) {
	pr, pw := io.Pipe()
	r, _ := body(pr, []byte("env"), 100)
	writer(pw, []byte("abc"), isPanic{})
	_, err := drain(r)
	if err != ioutil.ErrShortRead {
		t.Fatalf("Read error = %v (%T), want ErrShortRead", err, err)
	}
	errStr(t, "writer error early", err)
}

// TestShortAndLong: the exact reader's own errors, *errors.errorString.
func TestShortAndLong(t *testing.T) {
	for _, c := range []struct {
		data string
		size int64
		want error
	}{{"abc", 10, ioutil.ErrShortRead}, {"abcdefghij", 3, ioutil.ErrExpectEOF}} {
		pr, pw := io.Pipe()
		r, _ := body(pr, []byte("env"), c.size)
		writer(pw, []byte(c.data), nil)
		_, err := drain(r)
		if err != c.want || fmt.Sprintf("%T", err) != "*errors.errorString" {
			t.Fatalf("data %q size %d: err = %v (%T), want %v", c.data, c.size, err, err, c.want)
		}
		errStr(t, "exact reader", err)
	}
}

// TestReaderClosed: the pipe's reader end closed (what the message's Close does first, through the
// exact reader's Close) while a Read is blocked: the Read returns ErrClosedPipe, or the exact
// reader's ErrShortRead. (The exact reader's own Close is not called here: it reads its byte count
// unsynchronized, a data race with a concurrent Read under -race.)
func TestReaderClosed(t *testing.T) {
	pr, pw := io.Pipe()
	defer pw.Close()
	r, _ := body(pr, nil, 10)
	done := make(chan error, 1)
	go func() {
		_, err := drain(r)
		done <- err
	}()
	time.Sleep(20 * time.Millisecond)
	pr.Close()
	err := <-done
	if err != io.ErrClosedPipe && err != ioutil.ErrShortRead {
		t.Fatalf("Read after Close = %v (%T)", err, err)
	}
	errStr(t, "reader closed", err)
}

// TestWriterErrorItself: the writer's error is passed on as it is: one whose Is panics reaches
// the body's Read, and errors.Is on it panics. CloseWithError's premise excludes it.
func TestWriterErrorItself(t *testing.T) {
	pr, pw := io.Pipe()
	r, _ := body(pr, []byte("env"), 3)
	writer(pw, []byte("abc"), isPanic{})
	_, err := drain(r)
	if _, ok := err.(isPanic); !ok {
		t.Fatalf("Read error = %v (%T), want the writer's isPanic", err, err)
	}
	defer func() {
		if recover() == nil {
			t.Fatal("errors.Is on isPanic did not panic")
		}
	}()
	errors.Is(err, errSentinel)
}
