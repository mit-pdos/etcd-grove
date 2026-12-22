package httpreqquery

import (
	"io"
	"net/http"
	"net/url"
	"testing"
)

// Through the mux: every handler run (path clean, routed) sees an empty RawQuery; the mux's own 307 keeps it out too.
func TestMuxPaths(t *testing.T) {
	h := &rec{}
	m := http.NewServeMux()
	m.Handle("/", h)
	m.Handle("/health", h)
	m.Handle("/sub/", h)
	a := serve(t, m)
	for _, p := range []string{"/health", "/health?x", "/sub", "/sub/?", "/sub/a?b", "//a?b", "/a/../b?c", "/a%3Fb"} {
		u := (&url.URL{Scheme: "http", Host: a, Path: p}).String()
		resp, err := noRedir().Get(u)
		if err != nil {
			t.Fatal(err)
		}
		b, _ := io.ReadAll(resp.Body)
		resp.Body.Close()
		s := h.take()
		t.Logf("%-12q %d loc %q body %q handler %+v", p, resp.StatusCode, resp.Header.Get("Location"), b, s)
		if s.n > 0 && (s.raw != "" || s.path != p) {
			t.Error("query or path")
		}
	}
}
