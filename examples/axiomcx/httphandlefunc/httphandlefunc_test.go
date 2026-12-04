// Package httphandlefunc is the Go evidence of the review of http.HandleFunc_spec
// (notes/axiom-review/http-handlefunc.md): what ServeMux.HandleFunc does at go1.27.3, under the
// default mux and under GODEBUG=httpmuxgo121=1 (each test is run in both modes through a child
// process with the setting in its environment).
package httphandlefunc

import (
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"strings"
	"testing"
)

func panics(f func()) (msg string) {
	defer func() {
		if r := recover(); r != nil {
			msg = fmt.Sprint(r)
		}
	}()
	f()
	return ""
}

// The cases, each printing one line; TestModes runs them under both settings.
func runCases(t *testing.T) {
	// (1) A nil function: panics (excluded by f ≠ func.nil).
	t.Logf("nil f: panic=%q", panics(func() {
		http.NewServeMux().HandleFunc("/a", nil)
	}))
	// (2) A non-nil function at a fresh literal pattern: no panic, and the mux runs it.
	called := 0
	m := http.NewServeMux()
	t.Logf("non-nil f: panic=%q", panics(func() {
		m.HandleFunc("/a", func(w http.ResponseWriter, r *http.Request) { called++; w.WriteHeader(299) })
		m.HandleFunc("/", http.NotFound)
	}))
	rec := httptest.NewRecorder()
	m.ServeHTTP(rec, httptest.NewRequest("GET", "/a", nil))
	t.Logf("dispatch /a: called=%d code=%d", called, rec.Code)
	rec = httptest.NewRecorder()
	m.ServeHTTP(rec, httptest.NewRequest("GET", "/b", nil))
	t.Logf("dispatch /b (NotFound at /): code=%d body=%q", rec.Code, rec.Body.String())
	// (3) The registered handler is the HandlerFunc itself: Handler(r) returns it.
	h, pat := m.Handler(httptest.NewRequest("GET", "/a", nil))
	_, isHF := h.(http.HandlerFunc)
	t.Logf("Handler(/a): pattern=%q dynamic type HandlerFunc=%v", pat, isHF)
	// (4) HandleFunc then Handle at the same pattern (and the converse): panics.
	t.Logf("HandleFunc then Handle same pat: panic=%q", panics(func() {
		m := http.NewServeMux()
		m.HandleFunc("/x", http.NotFound)
		m.Handle("/x", http.NotFoundHandler())
	}))
	t.Logf("Handle then HandleFunc same pat: panic=%q", panics(func() {
		m := http.NewServeMux()
		m.Handle("/x", http.NotFoundHandler())
		m.HandleFunc("/x", http.NotFound)
	}))
	// (5) Distinct literal patterns, one a prefix of the other, both by HandleFunc: no panic.
	t.Logf("/x and /x/ and /: panic=%q", panics(func() {
		m := http.NewServeMux()
		m.HandleFunc("/x", http.NotFound)
		m.HandleFunc("/x/", http.NotFound)
		m.HandleFunc("/", http.NotFound)
	}))
	// (6) The trailing-slash redirect with a HandleFunc-registered "/x/" (mux_handlerOk_spec's 307).
	m2 := http.NewServeMux()
	m2.HandleFunc("/x/", http.NotFound)
	rec = httptest.NewRecorder()
	m2.ServeHTTP(rec, httptest.NewRequest("GET", "/x", nil))
	t.Logf("redirect /x -> /x/: code=%d", rec.Code)
}

func TestCases(t *testing.T) {
	if os.Getenv("HHF_CHILD") == "" {
		t.Skip("run through TestModes")
	}
	runCases(t)
}

func TestModes(t *testing.T) {
	for _, gd := range []string{"", "httpmuxgo121=1"} {
		cmd := exec.Command(os.Args[0], "-test.run=^TestCases$", "-test.v")
		cmd.Env = append(os.Environ(), "HHF_CHILD=1", "GODEBUG="+gd)
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("GODEBUG=%q: %v\n%s", gd, err, out)
		}
		var lines []string
		for _, l := range strings.Split(string(out), "\n") {
			if strings.Contains(l, ".go:") {
				lines = append(lines, strings.TrimSpace(l))
			}
		}
		t.Logf("GODEBUG=%q:\n  %s", gd, strings.Join(lines, "\n  "))
	}
}
