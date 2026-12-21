// Package httphost measures the host grammar that replaces the opaque http.urlHostOk
// (Proof/net/http/Boundary.lean; hNS H7 N5, preference 1 of notes/n3/h7-n5-specs.md §6, chosen by
// coordinator-E #84 7506347044 C).
//
// Decision. urlHostOk h is the grammar types.plainHostPort h (Proof/go_etcd_io/etcd/client/pkg/v3/
// types/URLs.lean): a non-empty host of letters, digits, '.' and '-', then one ':', then a non-empty
// run of digits. The trusted triples that take it (http.NewRequest_ok over NewRequest_spec,
// http.ClientGet_ok over ClientGet_spec) claim that, for such an h and a path starting with '/'
// (urlPathPlain for Get), the URL string the caller builds parses back to Host = h and Path = path:
// NewRequest of url.URL{Scheme: "http", Host: h, Path: path}.String() (Lean urlOf h path) returns no
// error and its URL's Host is h; Client.Get of "http://" + h + path builds its request with the same
// Host, which is the Host header the server receives (TestWire). The grammar says nothing about
// which listener h reaches: two grammar hosts can reach one listener (TestWire: "127.0.0.1:0PORT" and
// "LocalHost:PORT" both reach the server at 127.0.0.1:PORT). What keeps such an alias from answering
// for another address's protocol is ClientGet_spec's httpProtoAt a, whose only producer addr_set_proto
// spends addrUnset a, given only by addrs_start under the canonical Net.addrOk (coordinator-E #84
// 7507725931 C), not this grammar.
//
// Allowed: every h of the grammar, any port value (0, 65535, 65536, 99999999: url.Parse checks only
// that the port is digits; a port the dialer refuses is a dial error, which ClientGet_spec allows).
// Excluded by the grammar (not claimed): IPv6 literals in brackets ("[::1]:80": url.Parse keeps them,
// but '[' is not a host byte), a host with no port ("a"), an empty host (":80", ""), an empty port
// ("a:", which NewRequest turns into Host "a"), and every string that parses to another Host or fails ("a b", "a:b:c", "a/b", "u@a:1",
// "a?b:1", "a#b:1", "a%41:1").
//
// Evidence: measured (go test, Go 1.27.3 linux/amd64, GOTOOLCHAIN=go1.27.3 as etc/goose.py's
// GO_TOOLCHAIN): TestGrammarExhaustive (every host of 1 to 4 bytes over the alphabet "aZ0.-9", with
// each of the ports 0, 1, 00, 80, 65535, 65536, 999, and five paths), TestGrammarRandom (200000
// random grammar strings: a host of 1 to 30 host bytes, a port of 1 to 9 digits), TestEdges (the
// boundary hosts above, with what Go does for each), TestWire (a real Client.Get against a local
// httptest server, for grammar spellings of its address: the Host header and path the server sees).
package httphost

import (
	"math/rand"
	"net"
	"net/http"
	"net/http/httptest"
	"net/url"
	"strings"
	"testing"
)

func hostByte(c byte) bool {
	return '0' <= c && c <= '9' || 'A' <= c && c <= 'Z' || 'a' <= c && c <= 'z' || c == '.' || c == '-'
}

// plainHostPort is types.plainHostPort: idxOf ':' = i, 0 < i, i+1 < len, host bytes before, digits after.
func plainHostPort(h string) bool {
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

var paths = []string{"/", "/members", "/raft/stream/msgapp/1", "/leases/internal", "/leases", "/members/hashkv", "/a b/c"}

// keeps checks the two claims for host h and path p; it returns "" or what went wrong.
func keeps(h, p string) string {
	// NewRequest_spec: urlOf h p is url.URL{Scheme: "http", Host: h, Path: p}.String()
	s := (&url.URL{Scheme: "http", Host: h, Path: p}).String()
	r, err := http.NewRequest("GET", s, nil)
	if err != nil {
		return "NewRequest(urlOf): " + err.Error()
	}
	if r.URL.Host != h || r.Host != h || r.URL.Path != p {
		return "NewRequest(urlOf): host " + r.URL.Host + " path " + r.URL.Path
	}
	// ClientGet_spec: Get("http://" + h + p) builds NewRequest("GET", that string)
	if p == "/a b/c" {
		return "" // not urlPathPlain-relevant here; Get's literal string is not escaped
	}
	// NewRequest_spec's literal form (lease 7(b) Phase B, 2026-12-19): NewRequest(m, "http://" + h + p), GET and POST
	for _, m := range []string{"GET", "POST"} {
		r, err = http.NewRequest(m, "http://"+h+p, nil)
		if err != nil {
			return "NewRequest(literal): " + err.Error()
		}
		if r.URL.Host != h || r.Host != h || r.URL.Path != p {
			return "NewRequest(literal): host " + r.URL.Host + " path " + r.URL.Path
		}
	}
	return ""
}

func TestGrammarExhaustive(t *testing.T) {
	alpha := "aZ0.-9"
	var hosts []string
	var gen func(pre string, n int)
	gen = func(pre string, n int) {
		if pre != "" {
			hosts = append(hosts, pre)
		}
		if n == 0 {
			return
		}
		for i := 0; i < len(alpha); i++ {
			gen(pre+alpha[i:i+1], n-1)
		}
	}
	gen("", 4)
	ports := []string{"0", "1", "00", "80", "65535", "65536", "999"}
	n := 0
	for _, h := range hosts {
		for _, pt := range ports {
			hp := h + ":" + pt
			if !plainHostPort(hp) {
				t.Fatalf("generator: %q not in the grammar", hp)
			}
			for _, p := range paths {
				if msg := keeps(hp, p); msg != "" {
					t.Errorf("%q %q: %s", hp, p, msg)
				}
				n++
			}
		}
	}
	t.Logf("%d (host, path) pairs kept", n)
}

func TestGrammarRandom(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	hb := "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789.-"
	for k := 0; k < 200000; k++ {
		hl, pl := 1+rng.Intn(30), 1+rng.Intn(9)
		b := make([]byte, 0, hl+pl+1)
		for i := 0; i < hl; i++ {
			b = append(b, hb[rng.Intn(len(hb))])
		}
		b = append(b, ':')
		for i := 0; i < pl; i++ {
			b = append(b, byte('0'+rng.Intn(10)))
		}
		hp := string(b)
		if !plainHostPort(hp) {
			t.Fatalf("generator: %q", hp)
		}
		p := paths[rng.Intn(len(paths))]
		if msg := keeps(hp, p); msg != "" {
			t.Fatalf("%q %q: %s", hp, p, msg)
		}
	}
}

// TestEdges: what Go does at the grammar's boundary (logged), and that the grammar classifies them.
func TestEdges(t *testing.T) {
	cases := []struct {
		h       string
		inGram  bool
		goKeeps bool // url.Parse/NewRequest keep Host = h for both strings
	}{
		{"127.0.0.1:2380", true, true},
		{"a:0", true, true},
		{"a:65535", true, true},
		{"a:65536", true, true},
		{"-:1", true, true},
		{"..:1", true, true},
		{"[::1]:80", false, true}, // IPv6 literal: Go keeps it; the grammar excludes it
		{"a", false, true},        // no port: Go keeps it; excluded
		{"a:", false, false},      // empty port: NewRequest drops it (Host "a" != "a:"); excluded
		{":80", false, true},      // empty hostname: Go accepts it; excluded
		{"", false, true},         // empty host: NewRequest succeeds, Host ""; excluded (Client.Do fails)
		{"a b:1", false, false},   // invalid character
		{"a:b:c", false, false},   // invalid port
		{"a/b:1", false, false},   // parses to Host "a"
		{"u@a:1", false, false},   // parses to Host "a:1" with User "u"
		{"a?b:1", false, false},   // query
		{"a#b:1", false, false},   // fragment
		{"a%41:1", false, false},  // escape
	}
	for _, c := range cases {
		if plainHostPort(c.h) != c.inGram {
			t.Errorf("%q: grammar %v, want %v", c.h, plainHostPort(c.h), c.inGram)
		}
		msg := keeps(c.h, "/members")
		if (msg == "") != c.goKeeps {
			t.Errorf("%q: Go keeps %v (%s), want %v", c.h, msg == "", msg, c.goKeeps)
		}
		t.Logf("%-16q grammar=%-5v go: %s", c.h, c.inGram, map[bool]string{true: "Host kept", false: msg}[msg == ""])
	}
}

// TestWire: Client.Get of "http://" + h + path, h a grammar spelling of a local httptest server's
// address, reaches that server, which sees Host = h and URL.Path = path. The aliases show that the
// grammar does not pin the listener (the protection is httpProtoAt, above).
func TestWire(t *testing.T) {
	type seen struct{ host, path string }
	ch := make(chan seen, 1)
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		ch <- seen{r.Host, r.URL.Path}
	}))
	defer srv.Close()
	_, port, err := net.SplitHostPort(srv.Listener.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	hosts := []string{
		"127.0.0.1:" + port,
		"127.0.0.1:0" + port, // a leading zero: the same port
		"localhost:" + port,
		"LocalHost:" + port, // case: the same name
	}
	cl := &http.Client{Transport: &http.Transport{}} // no proxy from the environment
	for _, h := range hosts {
		if !plainHostPort(h) {
			t.Fatalf("%q not in the grammar", h)
		}
		for _, p := range []string{"/", "/members", "/raft/stream/msgapp/1"} {
			resp, err := cl.Get("http://" + h + p)
			if err != nil {
				// localhost may resolve to ::1 only on some hosts; that is a dial error, allowed
				t.Logf("%q %q: %v", h, p, err)
				continue
			}
			resp.Body.Close()
			got := <-ch
			if got.host != h || got.path != p {
				t.Errorf("%q %q: server saw Host %q path %q", h, p, got.host, got.path)
			}
			t.Logf("%-22q %-24q reached %s, Host %q", h, p, srv.Listener.Addr(), got.host)
		}
	}
}

// TestLiteralPathBytes: NewRequest_spec's literal form (lease 7(b) Phase B, 2026-12-19; the axiom claims only the path
// "/leases", coordinator-E #92 7856373158) checked wider, of a path whose bytes are 0x20-0x7e other than '?', '#' and
// '%' (urlPathPlain): for every such byte b, at a
// few grammar hosts, NewRequest(m, "http://" + h + "/p" + b + "/q") keeps Host = h and Path, for GET and POST.
func TestLiteralPathBytes(t *testing.T) {
	n := 0
	for b := 0x20; b <= 0x7e; b++ {
		if b == '?' || b == '#' || b == '%' {
			continue
		}
		p := "/p" + string([]byte{byte(b)}) + "/q"
		for _, h := range []string{"127.0.0.1:2380", "a:1", "LocalHost:0080", "a-b.c:65536"} {
			if msg := keeps(h, p); msg != "" {
				t.Errorf("%q %q: %s", h, p, msg)
			}
			n++
		}
	}
	t.Logf("%d (host, path) pairs kept", n)
}

// TestLiteralPathControlFails: the negative case of NewRequest_spec's literal form: a path with a control byte
// (0x00-0x1f, 0x7f), which urlPathPlain alone admits, makes NewRequest(m, "http://" + h + path) fail, so no
// literal form may claim success for a path holding one (the axiom claims only "/leases").
func TestLiteralPathControlFails(t *testing.T) {
	for _, b := range append([]int{0x7f}, func() []int {
		var r []int
		for i := 0; i < 0x20; i++ {
			r = append(r, i)
		}
		return r
	}()...) {
		p := "/p" + string([]byte{byte(b)}) + "/q"
		for _, m := range []string{"GET", "POST"} {
			if _, err := http.NewRequest(m, "http://127.0.0.1:2380"+p, nil); err == nil {
				t.Errorf("%s %q: NewRequest succeeded", m, p)
			}
		}
	}
}

// TestLiteralLeasesLong (axiom review of http.NewRequest_implOk's literal branch, 2026-12-18): the
// literal "http://" + h + "/leases" is byte-for-byte urlOf h "/leases" for every grammar host
// (so the branch adds no Go behaviour beyond the urlOf branch), and keeps Host, Path, an empty
// RawPath and no headers for long hosts (up to 100000 bytes) and long ports (up to 1000 digits),
// GET and POST, with a body.
func TestLiteralLeasesLong(t *testing.T) {
	rng := rand.New(rand.NewSource(2))
	hb := "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789.-"
	for k := 0; k < 300; k++ {
		hl, pl := 1+rng.Intn(100000), 1+rng.Intn(1000)
		b := make([]byte, 0, hl+pl+1)
		for i := 0; i < hl; i++ {
			b = append(b, hb[rng.Intn(len(hb))])
		}
		b = append(b, ':')
		for i := 0; i < pl; i++ {
			b = append(b, byte('0'+rng.Intn(10)))
		}
		h := string(b)
		lit := "http://" + h + "/leases"
		if s := (&url.URL{Scheme: "http", Host: h, Path: "/leases"}).String(); s != lit {
			t.Fatalf("urlOf differs from the literal for %q", h[:20])
		}
		for _, m := range []string{"GET", "POST"} {
			r, err := http.NewRequest(m, lit, strings.NewReader("x"))
			if err != nil {
				t.Fatalf("%s: %v", m, err)
			}
			if r.Host != h || r.URL.Host != h || r.URL.Path != "/leases" || r.URL.RawPath != "" ||
				len(r.Header) != 0 || r.Method != m {
				t.Fatalf("%s %q: host/path/header not kept", m, h[:20])
			}
		}
	}
}
