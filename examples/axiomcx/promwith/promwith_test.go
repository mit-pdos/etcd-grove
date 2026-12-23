// Package promwith holds the evidence for the trust-boundary axiom prometheus.CounterVec.With.implOk
// (Proof/github_com/prometheus/client_golang/prometheus/ImplOk.lean; #102 item 9): With of a label map with exactly
// the vector's labels and valid UTF-8 values (labelMapOk) returns a counter whose Inc returns, and of any other panics.
//
//	cd examples && GOTOOLCHAIN=go1.27.3 go test ./axiomcx/promwith/
package promwith

import (
	"fmt"
	"maps"
	"math/rand"
	"testing"
	"unicode/utf8"

	"github.com/prometheus/client_golang/prometheus"
)

// randValue is a random valid UTF-8 string, empty one time in five.
func randValue(r *rand.Rand) string {
	if r.Intn(5) == 0 {
		return ""
	}
	rs := make([]rune, 1+r.Intn(12))
	for i := range rs {
		for {
			rs[i] = rune(r.Intn(utf8.MaxRune + 1))
			if r.Intn(2) == 0 {
				rs[i] = rune(r.Intn(256))
			}
			if utf8.ValidRune(rs[i]) {
				break
			}
		}
	}
	return string(rs)
}

func panics(f func()) (p bool) {
	defer func() { p = recover() != nil }()
	f()
	return false
}

func TestCounterVecWith(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	for n := 0; n <= 5; n++ {
		names := make([]string, n)
		for i := range names {
			names[i] = fmt.Sprintf("l%d", i)
		}
		cv := prometheus.NewCounterVec(prometheus.CounterOpts{Name: "c", Help: "h"}, names)
		for range 2000 {
			m := prometheus.Labels{}
			for _, k := range names {
				m[k] = randValue(r)
			}
			before := maps.Clone(m)
			if panics(func() { cv.With(m).Inc() }) {
				t.Fatalf("With(%q).Inc() panicked", m)
			}
			// the axiom gives the caller its map back unchanged
			if !maps.Equal(m, before) {
				t.Fatalf("With changed its map: %q, was %q", m, before)
			}

			extra := maps.Clone(m)
			extra["other"] = randValue(r)
			if !panics(func() { cv.With(extra) }) {
				t.Fatalf("With(%q) of labels %q did not panic", extra, names)
			}
			if n == 0 {
				continue
			}
			k := names[r.Intn(n)]
			missing := maps.Clone(m)
			delete(missing, k)
			renamed := maps.Clone(missing)
			renamed["other"] = randValue(r)
			badValue := maps.Clone(m)
			badValue[k] += "\xff"
			for _, bad := range []prometheus.Labels{missing, renamed, badValue} {
				if !panics(func() { cv.With(bad) }) {
					t.Fatalf("With(%q) of labels %q did not panic", bad, names)
				}
			}
		}
	}
}
