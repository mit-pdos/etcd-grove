// Package splitn checks the extra postcondition of strings.SplitN.implOk.
package splitn

import (
	"math"
	"math/rand/v2"
	"strings"
	"testing"
)

// Check absence by byte comparison, independently of the Index used by SplitN.
func absent(s, sep string) bool {
	for i := 0; i <= len(s)-len(sep); i++ {
		if s[i:i+len(sep)] == sep {
			return false
		}
	}
	return true
}

func TestSplitNNoSeparator(t *testing.T) {
	check := func(s, sep string) {
		t.Helper()
		if sep == "" || !absent(s, sep) {
			t.Fatalf("bad test inputs %q, %q", s, sep)
		}
		xs := strings.SplitN(s, sep, 2)
		if len(xs) != 1 || xs[0] != s {
			t.Fatalf("SplitN(%q, %q, 2) = %q", s, sep, xs)
		}
	}
	for _, pair := range [][2]string{
		{"127.0.0.1:2379", "://"}, {"", ":"}, {"a", "ab"}, {"ab", "ac"},
		{"π世", "世界"}, {"\x00\xff\x80", "\x80\xff"}, {"aaaaab", "aaaaac"},
	} {
		check(pair[0], pair[1])
	}

	r := rand.New(rand.NewPCG(98, 2))
	randomBytes := func(n int) string {
		b := make([]byte, n)
		for i := range b {
			b[i] = byte(r.Uint32())
		}
		return string(b)
	}
	for i := 0; i < 10000; {
		s, sep := randomBytes(r.IntN(256)), randomBytes(1+r.IntN(32))
		if absent(s, sep) {
			check(s, sep)
			i++
		}
	}
}

func TestSplitNIndependentResults(t *testing.T) {
	for _, n := range []int{math.MinInt, -1, 0, 1, 2, math.MaxInt} {
		for _, sep := range []string{"", ":", "://", "missing"} {
			const s = "a://b://c\xff"
			x, y := strings.SplitN(s, sep, n), strings.SplitN(s, sep, n)
			if len(x) != 0 {
				before := y[0]
				x[0] = "changed"
				if y[0] != before {
					t.Fatalf("results alias for separator %q and n = %d", sep, n)
				}
			}
		}
	}
}
