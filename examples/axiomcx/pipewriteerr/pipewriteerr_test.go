// Package pipewriteerr checks F2b-2 step (c)'s claim (ledger 2026-12-05 "F2b-2 step (c)"): the error
// `(*io.PipeWriter).Write` returns is `io.ErrClosedPipe` (an `*errors.errorString`: `errStrOk`, the
// error predicate `io.Pipe.spec` now gives its writer's contract), when the only ways to close the
// pipe are the ones the model gives: the writer's own `Close`/`CloseWithError` (`io.pipeW`'s
// `CloseWithError` spec) and the reader's `Close` (`io.rcCloseOk`), before a `Write` or while one is
// blocked. And the counter-case the model must not admit: the reader's `CloseWithError(e)` makes
// `Write` return `e` itself, any error, even one whose `Is` claims a foreign sentinel or panics; so
// the axiom's claim rests on the reader's close contract offering only `Close` (coordinator-E's
// question on #89 7440891435).
//
// (#94 pinP, coordinator-E 7760013850, 2026-12-16) The spec now states the true disjunction
// (`io.pipeWriteErr R`, `Proof/io/Defs.lean`): `ErrClosedPipe`, or an error `e != nil` the reader
// was closed with, the reader's `CloseWithError(e)` given for the errors `R` the pipe's creator
// chooses (`io.rcCloseWithErrOk`); the last test is that second disjunct, and the etcd caller
// (`newSnapshotReaderCloser`) chooses `R` empty, so its `Write` errors are `ErrClosedPipe` only.
package pipewriteerr

import (
	"errors"
	"fmt"
	"io"
	"testing"
	"time"
)

var errSentinel = errors.New("some foreign sentinel")

// isAll is a custom error whose Is claims every target.
type isAll struct{}

func (isAll) Error() string        { return "isAll" }
func (isAll) Is(target error) bool { return true }

// isPanic is a custom error whose Is panics.
type isPanic struct{}

func (isPanic) Error() string        { return "isPanic" }
func (isPanic) Is(target error) bool { panic("Is") }

func errStrLeaf(t *testing.T, what string, err error) {
	t.Helper()
	if err != io.ErrClosedPipe {
		t.Fatalf("%s: Write error = %v (%T), want io.ErrClosedPipe", what, err, err)
	}
	if fmt.Sprintf("%T", err) != "*errors.errorString" || err.Error() != "io: read/write on closed pipe" {
		t.Fatalf("%s: io.ErrClosedPipe is %T %q", what, err, err.Error())
	}
	// its tree: a leaf, `errors.Is` returns, and is false for an unrelated sentinel
	if errors.Is(err, errSentinel) || !errors.Is(err, io.ErrClosedPipe) {
		t.Fatalf("%s: errors.Is on ErrClosedPipe", what)
	}
}

// TestWriteAfterReaderClose: the reader's Close, then Write: ErrClosedPipe, repeatedly.
func TestWriteAfterReaderClose(t *testing.T) {
	pr, pw := io.Pipe()
	if err := pr.Close(); err != nil {
		t.Fatal(err)
	}
	for i := 0; i < 3; i++ {
		n, err := pw.Write([]byte("abc"))
		if n != 0 {
			t.Fatalf("n = %d", n)
		}
		errStrLeaf(t, "after reader Close", err)
	}
}

// TestWriteAfterWriterClose: the writer's own Close or CloseWithError(e), then Write: ErrClosedPipe,
// whatever e (the writer's close error goes to the reader, not to its own Write).
func TestWriteAfterWriterClose(t *testing.T) {
	for _, e := range []error{nil, errSentinel, isAll{}, isPanic{}} {
		pr, pw := io.Pipe()
		_ = pr
		pw.CloseWithError(e)
		_, err := pw.Write([]byte("abc"))
		errStrLeaf(t, fmt.Sprintf("after writer CloseWithError(%v)", e), err)
	}
}

// TestWriteBlockedThenReaderClose: a Write blocked on the pipe, then the reader's Close from another
// goroutine: the Write returns what was read (0 here) and ErrClosedPipe.
func TestWriteBlockedThenReaderClose(t *testing.T) {
	pr, pw := io.Pipe()
	done := make(chan error, 1)
	go func() {
		_, err := pw.Write(make([]byte, 1<<16))
		done <- err
	}()
	time.Sleep(20 * time.Millisecond)
	if err := pr.Close(); err != nil {
		t.Fatal(err)
	}
	errStrLeaf(t, "blocked Write, reader Close", <-done)
}

// TestWritePartialThenReaderClose: the reader takes part of a Write, then closes: the Write returns
// the part read and ErrClosedPipe.
func TestWritePartialThenReaderClose(t *testing.T) {
	pr, pw := io.Pipe()
	type res struct {
		n   int
		err error
	}
	done := make(chan res, 1)
	go func() {
		n, err := pw.Write(make([]byte, 100))
		done <- res{n, err}
	}()
	if _, err := io.ReadFull(pr, make([]byte, 40)); err != nil {
		t.Fatal(err)
	}
	if err := pr.Close(); err != nil {
		t.Fatal(err)
	}
	r := <-done
	if r.n != 40 {
		t.Fatalf("n = %d, want 40", r.n)
	}
	errStrLeaf(t, "partial Write, reader Close", r.err)
}

// TestReaderCloseWithErrorIsAnyError: the second disjunct of `io.pipeWriteErr` (before #94 pinP: the
// case the model excluded). The reader's CloseWithError(e)
// makes Write return e itself: a custom Is claiming a foreign sentinel, or panicking in errors.Is.
func TestReaderCloseWithErrorIsAnyError(t *testing.T) {
	pr, pw := io.Pipe()
	pr.CloseWithError(isAll{})
	_, err := pw.Write([]byte("abc"))
	if _, ok := err.(isAll); !ok || !errors.Is(err, errSentinel) {
		t.Fatalf("reader CloseWithError(isAll): Write error = %v (%T)", err, err)
	}
	pr2, pw2 := io.Pipe()
	pr2.CloseWithError(isPanic{})
	_, err2 := pw2.Write([]byte("abc"))
	defer func() {
		if recover() == nil {
			t.Fatal("errors.Is on the reader's isPanic did not panic")
		}
	}()
	errors.Is(err2, errSentinel)
}
