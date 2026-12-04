package maxbytes

import (
	"bytes"
	"errors"
	"io"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"strings"
	"testing"
)

// The limited reader writes p[l.n] past the n it returns (no server needed: any writer).
func TestScratchPastN(t *testing.T) {
	for _, lim := range []int64{0, 3} {
		lr := http.MaxBytesReader(httptest.NewRecorder(), io.NopCloser(strings.NewReader("abcdef")), lim)
		p := bytes.Repeat([]byte{0xAA}, 10)
		n, err := lr.Read(p)
		var mbe *http.MaxBytesError
		t.Logf("limit %d: n=%d err=%v (MaxBytesError: %v) p=%q", lim, n, err, errors.As(err, &mbe), p)
		if int64(n) != lim || !errors.As(err, &mbe) {
			t.Fatalf("unexpected n/err")
		}
		if p[lim] == 0xAA {
			t.Fatalf("p[%d] unchanged: no counterexample", lim)
		}
	}
}

// The other boundary cases the review checked: len(p)==0, a negative limit, the sticky error,
// a wrapped EOF within the limit.
func TestBoundaryCases(t *testing.T) {
	lr := http.MaxBytesReader(nil, io.NopCloser(strings.NewReader("ab")), -5)
	if n, err := lr.Read(nil); n != 0 || err != nil {
		t.Fatalf("len(p)==0: %d %v", n, err)
	}
	p := make([]byte, 1)
	n, err := lr.Read(p)
	t.Logf("negative limit: n=%d err=%v p=%q", n, err, p)
	if n != 0 || err == nil {
		t.Fatal("negative limit not 0")
	}
	n2, err2 := lr.Read(make([]byte, 4))
	t.Logf("after the limit: n=%d err=%v same=%v", n2, err2, err2 == err)
	if n2 != 0 || err2 != err {
		t.Fatal("not sticky")
	}
	lr = http.MaxBytesReader(nil, io.NopCloser(strings.NewReader("ab")), 10)
	b, err := io.ReadAll(lr)
	t.Logf("within: %q %v", b, err)
	if string(b) != "ab" || err != nil {
		t.Fatal("within")
	}
}

// Inside a real server's handler: the check fails, and the header map gets Connection: close.
func TestInHandler(t *testing.T) {
	var got []byte
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		lr := http.MaxBytesReader(w, r.Body, 3)
		p := bytes.Repeat([]byte{0xAA}, 10)
		n, err := lr.Read(p)
		t.Logf("handler: n=%d err=%v p=%q Connection=%q", n, err, p, w.Header().Get("Connection"))
		got = p
		w.WriteHeader(200)
	}))
	defer srv.Close()
	resp, err := http.Post(srv.URL, "text/plain", strings.NewReader("abcdef"))
	if err != nil {
		t.Fatal(err)
	}
	resp.Body.Close()
	if got[3] == 0xAA {
		t.Fatal("p[3] unchanged")
	}
}

// Over HTTP/2 the server's writer has no requestTooLarge: the header map is untouched.
func TestHTTP2NoHeaderEffect(t *testing.T) {
	var conn string
	srv := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		lr := http.MaxBytesReader(w, r.Body, 3)
		_, err := io.ReadAll(lr)
		var mbe *http.MaxBytesError
		conn = w.Header().Get("Connection")
		t.Logf("h2 handler: proto=%s writer=%T err=%v MaxBytesError=%v Connection=%q",
			r.Proto, w, err, errors.As(err, &mbe), conn)
		w.WriteHeader(413)
	}))
	srv.EnableHTTP2 = true
	srv.StartTLS()
	defer srv.Close()
	resp, err := srv.Client().Post(srv.URL, "text/plain", strings.NewReader("abcdef"))
	if err != nil {
		t.Fatal(err)
	}
	resp.Body.Close()
	if resp.ProtoMajor != 2 || conn != "" {
		t.Fatalf("proto %d conn %q", resp.ProtoMajor, conn)
	}
}

// Main panics (an unrecovered panic in a goroutine): run it in a child process.
func TestMainPanics(t *testing.T) {
	if os.Getenv("MAXBYTES_RUN_MAIN") == "1" {
		Main()
		return
	}
	cmd := exec.Command(os.Args[0], "-test.run=^TestMainPanics$")
	cmd.Env = append(os.Environ(), "MAXBYTES_RUN_MAIN=1")
	out, err := cmd.CombinedOutput()
	lines := strings.SplitN(string(out), "\n", 3)
	t.Logf("child exit: %v; output starts: %q", err, lines[:2])
	if err == nil || !strings.Contains(string(out), "panic: claim: maxBytesReader left p[3] unchanged") {
		t.Fatalf("Main did not panic:\n%s", out)
	}
}
