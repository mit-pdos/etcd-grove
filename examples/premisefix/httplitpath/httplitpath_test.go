// Package httplitpath measures whether http.NewRequest of the literal string "http://" + host + path
// gives the request NewRequest_spec promises for urlOf host path (Proof/net/http/Boundary.lean):
// urlOf host path is url.URL{Scheme: "http", Host: host, Path: path}.String(); the spec's post is a
// request of host `host` and path `path` with no error (reqOwn r ⟨meth, host, path, [], body⟩).
//
// Question (#90 lease timing, coordinator-E #84 7642487848): is the widened premise
// `u = urlOf host path ∨ u = "http://" ++ host ++ path` (urlHostOk host, path starting with '/')
// sound? For each case we compare, field by field, the request NewRequest builds from the literal
// string with the one it builds from urlOf, and with what the spec promises (Host = host,
// URL.Host = host, URL.Path = path, no query, fragment, opaque or error).
//
// Outcome (measured, go test -v with Go 1.27.3, etc/goose.py's GO_TOOLCHAIN): the widening as
// proposed is FALSE. For a urlHostOk host and a path starting with '/', the literal string breaks the
// promise exactly when the path holds '?' (Path cut, RawQuery set), '#' (Path cut, Fragment set), '%'
// (unescaped: "/a%20b" gives Path "/a b", "/a%2Fb" Path "/a/b"; "/a%zz" and "/a%" are an ERROR), or
// a control byte 0x00-0x1f or 0x7f (an ERROR, "invalid control character in URL"); TestEveryByte
// checks every byte, TestCases the listed hosts and paths (ports, uppercase, punycode, "//", "..",
// unicode, invalid UTF-8: all kept). urlOf keeps the promise on all of them (url.URL.String escapes).
// Allowed: a path over A-Z a-z 0-9 - . _ ~ / is the same string as urlOf host path (TestIdentical:
// equal URLs, RawPath included), which admits etcd's "/leases" and "/leases/internal". The wider
// class urlPathPlain and no control byte keeps the promise too (TestSafeClass), but its non-ASCII
// bytes and space give a RawPath urlOf does not, so the narrow class is proposed.
package httplitpath

import (
	"fmt"
	"net/http"
	"net/url"
	"reflect"
	"testing"
)

func hostByte(c byte) bool {
	return '0' <= c && c <= '9' || 'A' <= c && c <= 'Z' || 'a' <= c && c <= 'z' || c == '.' || c == '-'
}

// urlHostOk is Boundary.lean's urlHostOk (= types.plainHostPort).
func urlHostOk(h string) bool {
	i := 0
	for i < len(h) && h[i] != ':' {
		i++
	}
	if !(0 < i && i+1 < len(h)) {
		return false
	}
	for j := 0; j < i; j++ {
		if !hostByte(h[j]) {
			return false
		}
	}
	for j := i + 1; j < len(h); j++ {
		if !('0' <= h[j] && h[j] <= '9') {
			return false
		}
	}
	return true
}

// urlPathPlain is Boundary.lean's urlPathPlain: no '?', '#', '%'.
func urlPathPlain(p string) bool {
	for i := 0; i < len(p); i++ {
		if p[i] == '?' || p[i] == '#' || p[i] == '%' {
			return false
		}
	}
	return true
}

// noCTL: no byte < 0x20 and no 0x7f (url.Parse's stringContainsCTLByte).
func noCTL(p string) bool {
	for i := 0; i < len(p); i++ {
		if p[i] < 0x20 || p[i] == 0x7f {
			return false
		}
	}
	return true
}

func show(r *http.Request, err error) string {
	if err != nil {
		return "ERROR " + err.Error()
	}
	u := r.URL
	return fmt.Sprintf("Host=%q URL.Host=%q Path=%q RawPath=%q RawQuery=%q Fragment=%q Opaque=%q RequestURI=%q",
		r.Host, u.Host, u.Path, u.RawPath, u.RawQuery, u.Fragment, u.Opaque, u.RequestURI())
}

// promise: what NewRequest_spec's post promises (and what urlOf delivers).
func promise(h, p string, r *http.Request, err error) bool {
	if err != nil {
		return false
	}
	u := r.URL
	return r.Host == h && u.Host == h && u.Path == p && u.RawQuery == "" && u.Fragment == "" &&
		u.Opaque == "" && !u.ForceQuery && u.User == nil && u.Scheme == "http"
}

type kase struct{ host, path string }

var hosts = []string{"127.0.0.1:2380", "a:1", "LOCALHOST:80", "Ex-Ample.COM:65536", "a.b.c:0", "1.2.3.4:00080"}

// Hosts outside urlHostOk, listed to show the premise excludes them (not part of the verdict).
var outsideHosts = []string{"a:", "[::1]:80", "[fe80::1%25eth0]:80", "fe80::1%eth0:80", "a", ":80", "ü.de:80", "xn--tda.de:80"}

var paths = []string{
	"/leases", "/leases/internal", "/", "",
	"leases", // no leading '/': excluded by path.head? = '/'
	"/a?b", "/leases?x=1", "/a?", "/a#f", "/a#", "/a?b#c",
	"/a%20b", "/a%2Fb", "/a%zz", "/a%", "/%41",
	"//x", "//x/y", "/a//b", "/../x", "/a/../b", "/./a",
	"/a b", "/é", "/\xff", "/a\x00", "/a\n", "/a\t", "/a\x7f",
	"/a;b", "/a@b", "/a:b", "/a[b]", "/a\\b", "/a\"b", "/a{b}", "/a|b", "/a^b", "/a`b", "/a<b>",
	"/A/B", "/~u", "/a+b", "/a=b&c", "/a!$'()*,",
}

func check(t *testing.T, h, p string) (differs bool) {
	lit := "http://" + h + p
	of := (&url.URL{Scheme: "http", Host: h, Path: p}).String()
	rl, el := http.NewRequest("POST", lit, nil)
	ro, eo := http.NewRequest("POST", of, nil)
	pl := promise(h, p, rl, el)
	po := promise(h, p, ro, eo)
	inPremise := urlHostOk(h) && len(p) > 0 && p[0] == '/'
	tag := "same"
	if !pl {
		tag = "DIFFERS"
	}
	t.Logf("%-7s premise=%-5v plain=%-5v noCTL=%-5v host=%q path=%q\n    literal %q: %s\n    urlOf   %q: %s (promise kept: %v)",
		tag, inPremise, urlPathPlain(p), noCTL(p), h, p, lit, show(rl, el), of, show(ro, eo), po)
	return inPremise && !pl
}

// TestCases: the listed cases, with Go's output (go test -v).
func TestCases(t *testing.T) {
	var bad []string
	for _, h := range append(append([]string{}, hosts...), outsideHosts...) {
		for _, p := range paths {
			if check(t, h, p) {
				bad = append(bad, fmt.Sprintf("%q+%q", h, p))
			}
		}
	}
	t.Logf("cases in the widened premise whose literal request breaks the promise: %d", len(bad))
	for _, b := range bad {
		t.Logf("  %s", b)
	}
}

// TestEveryByte: for every byte c, path "/a" + c + "b" at host "a:1": which bytes keep the promise
// for the literal string. The narrowed disjunct must admit only paths whose bytes all keep it.
func TestEveryByte(t *testing.T) {
	var keep, brk []int
	for c := 0; c < 256; c++ {
		p := "/a" + string([]byte{byte(c)}) + "b"
		r, err := http.NewRequest("POST", "http://a:1"+p, nil)
		if promise("a:1", p, r, err) {
			keep = append(keep, c)
		} else {
			brk = append(brk, c)
			if urlPathPlain(p) && noCTL(p) {
				t.Errorf("byte %#x: plain and no CTL but %s", c, show(r, err))
			}
		}
	}
	t.Logf("bytes that break the promise: %v", fmtBytes(brk))
	t.Logf("%d bytes keep it", len(keep))
}

func fmtBytes(bs []int) string {
	s := ""
	for _, c := range bs {
		if c >= 0x21 && c < 0x7f {
			s += fmt.Sprintf(" %q", rune(c))
		} else {
			s += fmt.Sprintf(" %#x", c)
		}
	}
	return s
}

// TestSafeClass: the proposed narrow disjunct (path starts with '/', urlPathPlain, no control
// byte) keeps the promise on every path of length up to 3 after the '/' over a byte alphabet
// that covers each class, at every listed host.
func TestSafeClass(t *testing.T) {
	alpha := []byte("a/.-_~ é\xff;:@[]\\\"+")
	var gen func(pre string, n int)
	n := 0
	gen = func(pre string, k int) {
		for _, h := range hosts {
			r, err := http.NewRequest("POST", "http://"+h+pre, nil)
			if !promise(h, pre, r, err) {
				t.Errorf("%q %q: %s", h, pre, show(r, err))
			}
			n++
		}
		if k == 0 {
			return
		}
		for _, c := range alpha {
			gen(pre+string([]byte{c}), k-1)
		}
	}
	gen("/", 3)
	t.Logf("%d (host, path) pairs in the narrow class keep the promise", n)
}

// TestIdentical: for paths over the unreserved bytes and '/' (A-Z a-z 0-9 - . _ ~ /), the literal
// string and urlOf host path are the same string, so the two requests' URLs are equal field by
// field (RawPath included), at every listed host; every path of up to 4 bytes after the '/'.
func TestIdentical(t *testing.T) {
	alpha := []byte("aZ9-._~/")
	n := 0
	var gen func(pre string, k int)
	gen = func(pre string, k int) {
		for _, h := range hosts {
			lit := "http://" + h + pre
			of := (&url.URL{Scheme: "http", Host: h, Path: pre}).String()
			rl, el := http.NewRequest("POST", lit, nil)
			ro, eo := http.NewRequest("POST", of, nil)
			if lit != of || el != nil || eo != nil || !reflect.DeepEqual(*rl.URL, *ro.URL) || rl.Host != ro.Host || !promise(h, pre, rl, el) {
				t.Errorf("%q %q: literal %s / urlOf %s", h, pre, show(rl, el), show(ro, eo))
			}
			n++
		}
		if k == 0 {
			return
		}
		for _, c := range alpha {
			gen(pre+string([]byte{c}), k-1)
		}
	}
	gen("/", 4)
	t.Logf("%d (host, path) pairs: literal string == urlOf, URLs equal", n)
}
