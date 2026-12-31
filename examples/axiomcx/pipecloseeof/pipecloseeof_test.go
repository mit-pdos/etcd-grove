// Package pipecloseeof: why io.PipeWriter.CloseWithError(io.EOF) must not be treated as an error
// close. Go's closeWrite stores io.EOF for a nil error (io/pipe.go), so a reader cannot tell
// CloseWithError(io.EOF) from Close: it sees io.EOF after however many bytes were written. The axiom
// io.PipeWriter.CloseWithError.wp_proof (removed with this test) asked the closer to prove its stream
// complete only for a nil error, and io.Pipe's promised every stream ending in io.EOF complete.
package pipecloseeof

import (
	"bytes"
	"errors"
	"io"
	"testing"
)

const whole = "abcd"

// send writes half of whole and closes the writer with err; it returns what a reader of
// io.MultiReader(empty buffer, pipe) gets, as rafthttp's createSnapBody builds it.
func send(err error) ([]byte, error) {
	pr, pw := io.Pipe()
	go func() {
		pw.Write([]byte(whole[:2]))
		pw.CloseWithError(err)
	}()
	return io.ReadAll(io.MultiReader(&bytes.Buffer{}, pr)) // ReadAll's error is nil at io.EOF
}

// A partial stream closed with io.EOF reads as a complete one, exactly as one closed with nil.
func TestCloseWithEOFLooksComplete(t *testing.T) {
	for _, err := range []error{nil, io.EOF} {
		got, rerr := send(err)
		if string(got) != whole[:2] || rerr != nil {
			t.Fatalf("closed with %v: got %q, %v", err, got, rerr)
		}
	}
}

// Any other error reaches the reader.
func TestCloseWithErrorIsSeen(t *testing.T) {
	want := errors.New("disk")
	if got, rerr := send(want); string(got) != whole[:2] || rerr != want {
		t.Fatalf("got %q, %v", got, rerr)
	}
}
