package httphost

// Decision: Lean's http.urlOf host path (Proof/net/http/Boundary.lean) as the definition
// net.url.urlStrOf host path (Proof/net/url/Defs.lean), in place of an opaque string. leanURLOf below is
// that definition written out byte for byte (escapeF, escapedPathF with an empty RawPath, and
// shouldEscapeRef of Proof/net/url/Escape.lean), not a call of net/url.
//
// Allowed: urlOf h p is (&url.URL{Scheme: "http", Host: h, Path: p}).String() for every h and p
// (TestURLOfBytes, TestURLOfRandom: hosts and paths of any bytes, the empty ones, "*", '?', '#', '%').
// For a grammar host and a path starting with '/' (NewRequest_spec's premises), NewRequest of that string
// returns no error, and its URL has the host, the path, no user, opaque part, query or fragment, whatever
// bytes the path has, '?', '#' and '%' included, since they are escaped (TestURLOfNewRequest).
// Evidence: measured (go test, Go 1.27.3 linux/amd64, GOTOOLCHAIN=go1.27.3).

import (
	"math/rand"
	"net/http"
	"net/url"
	"strings"
	"testing"
)

// leanShouldEscape is shouldEscapeRef c mode, for mHost (host) and mPath (!host).
func leanShouldEscape(c byte, host bool) bool {
	switch {
	case 'a' <= c && c <= 'z' || 'A' <= c && c <= 'Z' || '0' <= c && c <= '9':
		return false
	case host && strings.IndexByte("!$&'()*+,;=:[]<>\"", c) >= 0:
		return false
	case strings.IndexByte("-_.~", c) >= 0:
		return false
	case strings.IndexByte("$&+,/:;=?@", c) >= 0:
		return host || c == '?'
	}
	return true
}

func leanEscape(s string, host bool) string {
	var b []byte
	for i := 0; i < len(s); i++ {
		if c := s[i]; leanShouldEscape(c, host) {
			b = append(b, '%', "0123456789ABCDEF"[c>>4], "0123456789ABCDEF"[c&15])
		} else {
			b = append(b, c)
		}
	}
	return string(b)
}

func leanURLOf(host, path string) string {
	ep := "*"
	if path != "*" {
		ep = leanEscape(path, false)
	}
	s := "http:"
	if host != "" || path != "" {
		s += "//"
	}
	s += leanEscape(host, true)
	if ep != "" && ep[0] != '/' && host != "" {
		s += "/"
	}
	return s + ep
}

func sameString(t *testing.T, h, p string) {
	t.Helper()
	if got, want := leanURLOf(h, p), (&url.URL{Scheme: "http", Host: h, Path: p}).String(); got != want {
		t.Errorf("host %q path %q: urlOf %q, String %q", h, p, got, want)
	}
}

func requestKeeps(t *testing.T, h, p string) {
	t.Helper()
	for _, m := range []string{"GET", "POST"} {
		r, err := http.NewRequest(m, leanURLOf(h, p), nil)
		if err != nil {
			t.Errorf("host %q path %q: %v", h, p, err)
			continue
		}
		u := r.URL
		if r.Host != h || u.Host != h || u.Path != p || u.Scheme != "http" || u.Opaque != "" || u.User != nil ||
			u.OmitHost || u.ForceQuery || u.RawQuery != "" || u.Fragment != "" || u.RawFragment != "" {
			t.Errorf("host %q path %q: request URL %#v", h, p, u)
		}
	}
}

func TestURLOfBytes(t *testing.T) {
	for _, h := range []string{"", "a:1", "a b", "[::1]:80", "u@a:1"} {
		for _, p := range []string{"", "*", "/", "//", "a", "a:b", "/*", "/a?b", "/a#b", "/a%41", "/a%2Fb", "/%", "?", "#"} {
			sameString(t, h, p)
		}
	}
	for c := 0; c < 256; c++ {
		s := string([]byte{byte(c)})
		for _, x := range []string{s, s + "x", "x" + s, "/" + s, "/x" + s + "y"} {
			sameString(t, "a:1", x)
			sameString(t, "", x)
			sameString(t, x, "/p")
			sameString(t, x, "")
			if x[0] == '/' {
				requestKeeps(t, "a:1", x)
			}
		}
	}
}

func randBytes(rng *rand.Rand, n int) string {
	const common = "/?#%*:@ aZ0.;,+&="
	b := make([]byte, rng.Intn(n))
	for i := range b {
		if rng.Intn(2) == 0 {
			b[i] = common[rng.Intn(len(common))]
		} else {
			b[i] = byte(rng.Intn(256))
		}
	}
	return string(b)
}

func TestURLOfRandom(t *testing.T) {
	rng := rand.New(rand.NewSource(2))
	for k := 0; k < 500000; k++ {
		sameString(t, randBytes(rng, 12), randBytes(rng, 12))
	}
}

func TestURLOfNewRequest(t *testing.T) {
	rng := rand.New(rand.NewSource(3))
	for _, p := range []string{"/", "//", "//a:1/b", "/a?b", "/a#b", "/a%41", "/%", "/*", "/..", "/a b"} {
		requestKeeps(t, "a:1", p)
	}
	for k := 0; k < 200000; k++ {
		requestKeeps(t, "Host-1.x:0080", "/"+randBytes(rng, 14))
	}
}
