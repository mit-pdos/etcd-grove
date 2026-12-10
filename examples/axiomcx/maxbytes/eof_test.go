package maxbytes

import (
	"errors"
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"
)

// MaxBytesReader_spec's EOF clause (lease 7(b), 2026-12-09, notes/axiom-review/http-maxbytes-eof.md): an io.EOF
// the limited reader returns, after delivering r, is one the wrapped reader returned after delivering the same r.

// countingReader records what it delivered and the errors it returned.
type countingReader struct {
	r         io.Reader
	delivered int
	eofAt     int // delivered count at the first io.EOF it returned, -1 if none
}

func (c *countingReader) Read(p []byte) (int, error) {
	n, err := c.r.Read(p)
	c.delivered += n
	if err == io.EOF && c.eofAt < 0 {
		c.eofAt = c.delivered
	}
	return n, err
}

func (c *countingReader) Close() error { return nil }

// eofInOne returns all its bytes and io.EOF in one call.
type eofInOne struct {
	b    []byte
	done bool
}

func (e *eofInOne) Read(p []byte) (int, error) {
	if e.done {
		return 0, io.EOF
	}
	e.done = true
	n := copy(p, e.b)
	return n, io.EOF
}

// readAllCounting reads lr to its first error, counting what lr delivered.
func readAllCounting(lr io.Reader) (int, error) {
	got := 0
	p := make([]byte, 3)
	for {
		n, err := lr.Read(p)
		got += n
		if err != nil {
			return got, err
		}
	}
}

func TestEOFIsWrappedEOF(t *testing.T) {
	const limit = 8
	for _, size := range []int{0, 1, 5, limit - 1, limit, limit + 1, 100} {
		cr := &countingReader{r: strings.NewReader(strings.Repeat("x", size)), eofAt: -1}
		lr := http.MaxBytesReader(httptest.NewRecorder(), cr, limit)
		got, err := readAllCounting(lr)
		var mbe *http.MaxBytesError
		switch {
		case err == io.EOF:
			// the wrapped reader returned io.EOF after delivering exactly what lr delivered
			if cr.eofAt != got || size > limit {
				t.Fatalf("size %d: lr EOF after %d, wrapped EOF at %d", size, got, cr.eofAt)
			}
		case errors.As(err, &mbe):
			if size <= limit {
				t.Fatalf("size %d: MaxBytesError under the limit", size)
			}
		default:
			t.Fatalf("size %d: unexpected error %v", size, err)
		}
		// sticky: a re-read returns (0, same error), nothing more delivered
		n2, err2 := lr.Read(make([]byte, 4))
		if n2 != 0 || err2 != err {
			t.Fatalf("size %d: re-read (%d, %v), first error %v", size, n2, err2, err)
		}
		t.Logf("size %d: delivered %d, err %v, wrapped EOF at %d", size, got, err, cr.eofAt)
	}
}

// A wrapped reader returning (k>0, io.EOF) in one call, under and at the limit: lr returns the same (k, EOF).
func TestEOFWithBytesInOneCall(t *testing.T) {
	for _, size := range []int{3, 8} {
		lr := http.MaxBytesReader(httptest.NewRecorder(), io.NopCloser(&eofInOne{b: []byte(strings.Repeat("y", size))}), 8)
		n, err := lr.Read(make([]byte, 16))
		if n != size || err != io.EOF {
			t.Fatalf("size %d: (%d, %v), want (%d, EOF)", size, n, err, size)
		}
	}
	// over the limit in one call: MaxBytesError, not EOF
	lr := http.MaxBytesReader(httptest.NewRecorder(), io.NopCloser(&eofInOne{b: []byte(strings.Repeat("y", 9))}), 8)
	_, err := lr.Read(make([]byte, 16))
	var mbe *http.MaxBytesError
	if !errors.As(err, &mbe) {
		t.Fatalf("over the limit: %v, want MaxBytesError", err)
	}
}
