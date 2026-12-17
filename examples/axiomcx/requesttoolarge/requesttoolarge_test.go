package requesttoolarge

import (
	"errors"
	"io"
	"maps"
	"net/http"
	"net/http/httptest"
	"slices"
	"strings"
	"testing"
)

// One handler's view: the header map before and after reading past the limit.
type seen struct {
	before, after http.Header
	err           error
	n             int
}

func clone(h http.Header) http.Header {
	c := http.Header{}
	for k, v := range h {
		c[k] = slices.Clone(v)
	}
	return c
}

// run serves one request whose body is longer than the limit; prep runs in the handler before the
// read (setting headers, writing the header).
func run(t *testing.T, prep func(w http.ResponseWriter)) (seen, *http.Response) {
	t.Helper()
	var s seen
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		prep(w)
		s.before = clone(w.Header())
		b, err := io.ReadAll(http.MaxBytesReader(w, r.Body, 4))
		s.n, s.err = len(b), err
		s.after = clone(w.Header())
	}))
	defer srv.Close()
	resp, err := http.Post(srv.URL, "text/plain", strings.NewReader("0123456789"))
	if err != nil {
		t.Fatal(err)
	}
	io.Copy(io.Discard, resp.Body)
	resp.Body.Close()
	return s, resp
}

func checkErr(t *testing.T, s seen) {
	t.Helper()
	var mbe *http.MaxBytesError
	if !errors.As(s.err, &mbe) || mbe.Limit != 4 || s.n != 4 {
		t.Fatalf("read past the limit: n=%d err=%v, want 4 and *MaxBytesError{4}", s.n, s.err)
	}
}

// Header not written (`!w.wroteHeader`): `hs'` is `hs` with `Connection: close` set.
func TestNotWritten(t *testing.T) {
	s, resp := run(t, func(w http.ResponseWriter) { w.Header().Set("X-A", "1") })
	checkErr(t, s)
	want := clone(s.before)
	want.Set("Connection", "close")
	if !maps.EqualFunc(s.after, want, slices.Equal) {
		t.Fatalf("after = %v, want %v", s.after, want)
	}
	if !resp.Close {
		t.Fatalf("the response does not close the connection: %v", resp.Header)
	}
}

// Header not written, an earlier `Connection` value: `Set` replaces it (`hdrSet`, one value).
func TestNotWrittenReplaces(t *testing.T) {
	s, _ := run(t, func(w http.ResponseWriter) { w.Header()["Connection"] = []string{"keep-alive", "x"} })
	checkErr(t, s)
	want := clone(s.before)
	want.Set("Connection", "close")
	if !maps.EqualFunc(s.after, want, slices.Equal) || len(s.after["Connection"]) != 1 {
		t.Fatalf("after = %v, want %v", s.after, want)
	}
}

// Header written (`w.wroteHeader`): `hs'` is `hs`.
func TestWritten(t *testing.T) {
	s, _ := run(t, func(w http.ResponseWriter) {
		w.Header().Set("X-A", "1")
		w.WriteHeader(http.StatusOK)
	})
	checkErr(t, s)
	if !maps.EqualFunc(s.after, s.before, slices.Equal) {
		t.Fatalf("after = %v, want unchanged %v", s.after, s.before)
	}
}
