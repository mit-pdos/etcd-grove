package semverparse

import (
	"math/rand"
	"testing"

	"github.com/Masterminds/semver/v3"
)

// strictShape and parseStrictModel transliterate `semver.strictShape` and `semver.parseStrict`
// (`Proof/github_com/Masterminds/semver/v3/ParseStrict.lean`), what the trust-boundary axiom
// `semver.StrictNewVersion.implOk` says `StrictNewVersion` returns (#102 item 11, 2026-12-22).
func strictShape(s string) bool {
	if len(s) > 0 && s[0] == 118 {
		return false
	}
	parts := splitOn(46, takeWhileNot(takeWhileNot(s, 43), 45))
	if len(parts) != 3 {
		return false
	}
	for _, g := range parts {
		if len(g) > 1 && g[0] == 48 {
			return false
		}
	}
	return true
}

func parseStrictModel(s string) (model, bool) {
	if !strictShape(s) {
		return model{}, false
	}
	return parseModel(s)
}

// strictLike: strings of the shape X.Y.Z[-pre][+meta], so that many are accepted.
func strictLike(n int, seed int64) []string {
	r := rand.New(rand.NewSource(seed))
	const cs = "0019aZ-.+"
	nums := []string{"0", "1", "3", "10", "01", "", "18446744073709551615", "18446744073709551616"}
	tail := func(k int) string {
		b := make([]byte, k)
		for i := range b {
			b[i] = cs[r.Intn(len(cs))]
		}
		return string(b)
	}
	var out []string
	for i := 0; i < n; i++ {
		s := nums[r.Intn(len(nums))] + "." + nums[r.Intn(len(nums))] + "." + nums[r.Intn(len(nums))]
		k := r.Intn(8)
		if r.Intn(50) == 0 {
			k = 240 + r.Intn(20)
		}
		if r.Intn(3) > 0 {
			s += "-" + tail(k)
		}
		if r.Intn(3) == 0 {
			s += "+" + tail(k)
		}
		out = append(out, s)
	}
	return out
}

func TestStrictModelMatches(t *testing.T) {
	accepted, refused := 0, 0
	for _, s := range append(allInputs(), strictLike(300000, 3)...) {
		v, err := semver.StrictNewVersion(s)
		m, ok := parseStrictModel(s)
		if (err == nil) != ok {
			t.Fatalf("%q: StrictNewVersion err=%v, model ok=%v", s, err, ok)
		}
		if !ok {
			if v != nil {
				t.Fatalf("%q: an error and a version", s)
			}
			refused++
			continue
		}
		accepted++
		if got := ofReal(v); got != m {
			t.Fatalf("%q: StrictNewVersion %+v, model %+v", s, got, m)
		}
	}
	t.Logf("%d accepted, %d refused, all agree", accepted, refused)
}
