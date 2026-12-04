// Package semverparse checks the B7 restatement of `semver.NewVersion`'s trust-boundary axiom
// (`notes/axiom-review/semver-parse.md`) against the real Masterminds/semver v3.5.0, the version
// etcd's go.mod pins.
//
// The restated axiom says `NewVersion(s)` returns a version exactly when the pure Lean model
// `semver.parse s` (`Proof/github_com/Masterminds/semver/v3/Parse.lean`) is `some x`, and then the
// version is `x`. `parseModel` below is that Lean definition transliterated line for line (same
// helpers, same names); the tests compare it with the real parser on hand-picked edge cases, on
// every string up to length 6 over a small alphabet, and on random strings, and check the laws
// facts 1 and 2 of B7 derive from it:
//
//   - TestModelMatchesNewVersion: parseModel(s) = NewVersion(s), all six fields (original too).
//   - TestRenderRoundTrip: for a parsed x, NewVersion(x.String()) succeeds iff len(x.String()) <= 256,
//     and then has x's fields but `original`, which is x.String() (the lemma `parse_render`).
//   - TestNotRenderIdempotentPastLimit: a 256-byte version whose String() is 259 bytes, which
//     NewVersion refuses: the length conjunct of `semverAtMostServer` is needed.
//   - TestAtMostServerChain: a string `semverAtMostServer` admits survives etcd's chain (SetVersion's
//     MustDetectDowngrade, MustSaveClusterVersionToBackend, ClusterVersionFromBackend's MustParse,
//     Recover's MustDetectDowngrade), with the real etcd functions and a real backend; the long
//     string that the length conjunct excludes makes ClusterVersionFromBackend panic.
//   - TestMonitorProposalsAdmitted: what the monitor proposes ("3.0.0", "M.m.0" of the binary's
//     version) satisfies the definition.
package semverparse

import (
	"math/rand"
	"strings"
	"testing"

	"github.com/Masterminds/semver/v3"
	"go.etcd.io/etcd/api/v3/version"
	serverversion "go.etcd.io/etcd/server/v3/etcdserver/version"
	"go.etcd.io/etcd/server/v3/storage/backend"
	betesting "go.etcd.io/etcd/server/v3/storage/backend/testing"
	"go.etcd.io/etcd/server/v3/storage/schema"
	"go.uber.org/zap"
)

// ---- The Lean model, transliterated (Parse.lean) ----

type model struct {
	major, minor, patch uint64
	pre, metadata       string
	original            string
}

func isNumB(c byte) bool { return 48 <= c && c <= 57 }

func isIdentB(c byte) bool {
	return isNumB(c) || (65 <= c && c <= 90) || (97 <= c && c <= 122) || c == 45
}

// splitOn: Go's strings.Split on one byte ([[]] for []).
func splitOn(sep byte, l string) []string {
	out := []string{""}
	for i := 0; i < len(l); i++ {
		if l[i] == sep {
			out = append(out, "")
		} else {
			out[len(out)-1] += string(l[i])
		}
	}
	return out
}

func all(s string, p func(byte) bool) bool {
	for i := 0; i < len(s); i++ {
		if !p(s[i]) {
			return false
		}
	}
	return true
}

// numP: [0-9]+ below 2^64 (the Lean model computes the value in Nat; here, overflow-checked).
func numP(ds string) (uint64, bool) {
	if ds == "" || !all(ds, isNumB) {
		return 0, false
	}
	var n uint64
	for i := 0; i < len(ds); i++ {
		d := uint64(ds[i] - 48)
		if n > (^uint64(0)-d)/10 {
			return 0, false
		}
		n = 10*n + d
	}
	return n, true
}

func identsOk(s string) bool {
	for _, g := range splitOn(46, s) {
		if g == "" || !all(g, isIdentB) {
			return false
		}
	}
	return true
}

func preZerosOk(s string) bool {
	for _, g := range splitOn(46, s) {
		if all(g, isNumB) && len(g) > 1 && g[0] == 48 {
			return false
		}
	}
	return true
}

func takeWhileNot(s string, c byte) string {
	if i := strings.IndexByte(s, c); i >= 0 {
		return s[:i]
	}
	return s
}

func drop(s string, n int) string {
	if n >= len(s) {
		return ""
	}
	return s[n:]
}

func parseModel(s string) (model, bool) {
	if 256 < len(s) {
		return model{}, false
	}
	t := s
	if len(s) > 0 && s[0] == 118 { // 'v'
		t = s[1:]
	}
	a := takeWhileNot(t, 43)    // before the first '+'
	core := takeWhileNot(a, 45) // before the first '-'
	hasPre := len(core) < len(a)
	hasMeta := len(a) < len(t)
	pre := drop(a, len(core)+1)
	meta := drop(t, len(a)+1)
	groups := splitOn(46, core)
	nums := make([]uint64, 3)
	ok := len(groups) <= 3
	for i, g := range groups {
		n, k := numP(g)
		ok = ok && k
		if k && i < 3 {
			nums[i] = n
		}
	}
	ok = ok && (!hasPre || (identsOk(pre) && preZerosOk(pre))) && (!hasMeta || identsOk(meta))
	if !ok {
		return model{}, false
	}
	m := model{major: nums[0], minor: nums[1], patch: nums[2], original: s}
	if hasPre {
		m.pre = pre
	}
	if hasMeta {
		m.metadata = meta
	}
	return m, true
}

// render: Version.String() of the model (semver.render).
func (m model) render() string {
	return semver.New(m.major, m.minor, m.patch, m.pre, m.metadata).String()
}

func ofReal(v *semver.Version) model {
	return model{v.Major(), v.Minor(), v.Patch(), v.Prerelease(), v.Metadata(), v.Original()}
}

// ---- Inputs ----

func edgeCases() []string {
	cs := []string{
		"", "v", "V1", "vv1", "1", "v1", "1.2", "v1.2", "1.2.3", "v1.2.3", "3.8.0-alpha.0", "2.0.0",
		"3.0.0", "3.8.0", "3.8.1", "3.9.0", "4.0.0", "3.8.0+meta", "3.8.0-rc.1+b.2",
		"01.2.3", "1.02.3", "1.2.03", "00.0.0", "0.0.0", "000", "v0", "1.", "1..2", ".1", "1.2.3.4",
		"1.2.3-0", "1.2.3-00", "1.2.3-01", "1.2.3-01a", "1.2.3-0a", "1.2.3-a..b", "1.2.3-.a",
		"1.2.3-a.", "1.2.3-", "1.2.3+", "1.2.3+01", "1.2.3+a+b", "1.2.3-a+b-c", "1.2.3--",
		"1.2.3-a-b", "1.2.3-+", "1.2.3+-", "1.2.3+a-", "1-2", "1+2", "1.2-3", "1.2+3", "1-a.0.1",
		"18446744073709551615.0.0", "18446744073709551616.0.0", "0.18446744073709551615.0",
		"0.0.18446744073709551616", "00000000000000000000018446744073709551615",
		"99999999999999999999", " 1.2.3", "1.2.3 ", "1.2.3\n", "1.2.3\x00", "١.2.3",
		"1.2.3-é", "1.2.3-a_b", "1.2.3+a_b", "v-1", "v+1", "-1", "+1",
	}
	pad := func(n int) string { return strings.Repeat("a", n) }
	zeros := func(n int) string { return strings.Repeat("0", n) }
	cs = append(cs,
		"1.2.3-"+pad(250), "1.2.3-"+pad(251), // 256, 257
		"1.2.3+"+pad(250), "1.2.3+"+pad(251),
		"v1-"+pad(253), "v1-"+pad(254), // 256 (String() 259), 257
		"1-"+pad(254), "1.2-"+pad(252),
		"v"+zeros(254)+"1", "v"+zeros(255)+"1", // 256, 257
		zeros(255)+"1", zeros(256)+"1",
		"1.2.3-"+strings.Repeat("a.", 124)+"a", // 255
		"1.2.3-"+zeros(1)+"."+pad(248),
	)
	return cs
}

func smallStrings(maxLen int) []string {
	alpha := []byte{'0', '1', '9', '.', '-', '+', 'v', 'a'}
	var out []string
	var rec func(prefix []byte)
	rec = func(prefix []byte) {
		out = append(out, string(prefix))
		if len(prefix) == maxLen {
			return
		}
		for _, c := range alpha {
			rec(append(prefix, c))
		}
	}
	rec(nil)
	return out
}

func randomStrings(n int, seed int64) []string {
	r := rand.New(rand.NewSource(seed))
	pieces := []string{"0", "1", "7", "9", "00", "01", "18446744073709551615", "18446744073709551616",
		".", ".", ".", "-", "-", "+", "v", "a", "Z", "-", "x.y", "_", " ", "\xff"}
	var out []string
	for i := 0; i < n; i++ {
		var b strings.Builder
		k := r.Intn(12)
		if r.Intn(50) == 0 {
			k = 60 + r.Intn(40) // near and past the limit
		}
		for j := 0; j < k; j++ {
			b.WriteString(pieces[r.Intn(len(pieces))])
		}
		out = append(out, b.String())
	}
	return out
}

// versionLike: strings of a version's shape (optional `v`, one to three numbers, with leading
// zeros sometimes, an optional prerelease and metadata), many near the 256-byte limit, so that the
// round trip meets renderings longer and shorter than their input.
func versionLike(n int, seed int64) []string {
	r := rand.New(rand.NewSource(seed))
	ident := func(k int) string {
		const cs = "0123456789abcXYZ-"
		var b strings.Builder
		for i := 0; i < k; i++ {
			if i > 0 && r.Intn(6) == 0 {
				b.WriteByte('.')
			}
			b.WriteByte(cs[r.Intn(len(cs))])
		}
		return b.String()
	}
	num := func() string {
		z := ""
		if r.Intn(4) == 0 {
			z = strings.Repeat("0", r.Intn(40))
		}
		return z + []string{"0", "1", "3", "8", "42", "18446744073709551615", "18446744073709551616"}[r.Intn(7)]
	}
	var out []string
	for i := 0; i < n; i++ {
		var b strings.Builder
		if r.Intn(2) == 0 {
			b.WriteByte('v')
		}
		b.WriteString(num())
		for j := r.Intn(3); j > 0; j-- {
			b.WriteString("." + num())
		}
		if r.Intn(2) == 0 {
			b.WriteString("-" + ident(1+r.Intn(250)))
		}
		if r.Intn(2) == 0 {
			b.WriteString("+" + ident(1+r.Intn(250)))
		}
		out = append(out, b.String())
	}
	return out
}

func allInputs() []string {
	in := edgeCases()
	in = append(in, smallStrings(6)...)
	in = append(in, randomStrings(300000, 1)...)
	in = append(in, versionLike(200000, 2)...)
	return in
}

// ---- Tests ----

func TestModelMatchesNewVersion(t *testing.T) {
	accepted, refused := 0, 0
	for _, s := range allInputs() {
		v, err := semver.NewVersion(s)
		m, ok := parseModel(s)
		if (err == nil) != ok {
			t.Fatalf("%q: NewVersion err=%v, model ok=%v", s, err, ok)
		}
		if !ok {
			refused++
			continue
		}
		accepted++
		if got := ofReal(v); got != m {
			t.Fatalf("%q: NewVersion %+v, model %+v", s, got, m)
		}
	}
	t.Logf("%d accepted, %d refused, all agree", accepted, refused)
}

func TestRenderRoundTrip(t *testing.T) {
	n, long := 0, 0
	for _, s := range allInputs() {
		m, ok := parseModel(s)
		if !ok {
			continue
		}
		r := m.render()
		v2, err := semver.NewVersion(r)
		if len(r) > 256 {
			long++
			if err == nil {
				t.Fatalf("%q: String() %d bytes, yet parses", s, len(r))
			}
			continue
		}
		n++
		if err != nil {
			t.Fatalf("%q: String() %q does not parse: %v", s, r, err)
		}
		want := m
		want.original = r
		if got := ofReal(v2); got != want {
			t.Fatalf("%q: re-parse %+v, want %+v", s, got, want)
		}
		if m2, _ := parseModel(r); m2 != want {
			t.Fatalf("%q: model re-parse %+v", s, m2)
		}
	}
	t.Logf("%d round trips, %d strings whose String() exceeds 256 bytes", n, long)
	if long == 0 {
		t.Fatalf("expected some long renderings among the edge cases")
	}
}

func TestNotRenderIdempotentPastLimit(t *testing.T) {
	s := "v1-" + strings.Repeat("a", 253)
	if len(s) != 256 {
		t.Fatal(len(s))
	}
	v := semver.MustParse(s)
	r := v.String()
	if len(r) != 259 {
		t.Fatalf("String() %d bytes", len(r))
	}
	if _, err := semver.NewVersion(r); err != semver.ErrVersionTooLong {
		t.Fatalf("NewVersion(String()) = %v, want ErrVersionTooLong", err)
	}
}

// svAccepts: MustDetectDowngrade's check, `New(xs.Major, xs.Minor, 0).LessThan(x)` false.
func svAccepts(xs, x *semver.Version) bool {
	return !semver.New(xs.Major(), xs.Minor(), 0, "", "").LessThan(x)
}

// atMostServer: the proposed definition of `apply.semverAtMostServer`.
func atMostServer(s string) bool {
	m, ok := parseModel(s)
	if !ok {
		return false
	}
	xs, ok := parseModel(version.Version)
	if !ok {
		return false
	}
	toV := func(m model) *semver.Version { return semver.New(m.major, m.minor, m.patch, m.pre, m.metadata) }
	return svAccepts(toV(xs), toV(m)) && len(m.render()) <= 256
}

func panics(f func()) (p any) {
	defer func() { p = recover() }()
	f()
	return nil
}

// chain runs etcd's real code on the version string s as a committed ClusterVersionSet: apply's
// MustParse, SetVersion's MustDetectDowngrade and save, then a restart's Recover:
// ClusterVersionFromBackend's MustParse and MustDetectDowngrade. Returns where it panicked ("" if not)
// and the loaded version.
func chain(t *testing.T, s string) (string, *semver.Version) {
	lg := zap.NewNop()
	sv := semver.MustParse(version.Version)
	var ver *semver.Version
	if p := panics(func() { ver = semver.MustParse(s) }); p != nil {
		return "apply MustParse", nil
	}
	if p := panics(func() { serverversion.MustDetectDowngrade(lg, sv, ver) }); p != nil {
		return "SetVersion MustDetectDowngrade", nil
	}
	bcfg := backend.DefaultBackendConfig(lg)
	be, _ := betesting.NewTmpBackendFromCfg(t, bcfg)
	defer betesting.Close(t, be)
	mb := schema.NewMembershipBackend(lg, be)
	mb.MustCreateBackendBuckets()
	mb.MustSaveClusterVersionToBackend(ver)
	be.ForceCommit()
	var cv *semver.Version
	if p := panics(func() { cv = mb.ClusterVersionFromBackend() }); p != nil {
		return "Recover ClusterVersionFromBackend", nil
	}
	if p := panics(func() { serverversion.MustDetectDowngrade(lg, semver.MustParse(version.Version), cv) }); p != nil {
		return "Recover MustDetectDowngrade", nil
	}
	return "", cv
}

func TestAtMostServerChain(t *testing.T) {
	if version.Version != "3.8.0-alpha.0" {
		t.Fatalf("version.Version = %q", version.Version)
	}
	admitted, refused := 0, 0
	for _, s := range edgeCases() {
		_, valid := parseModel(s)
		if !valid {
			continue
		}
		where, cv := chain(t, s)
		if atMostServer(s) {
			admitted++
			if where != "" {
				t.Fatalf("%q admitted, but panics at %s", s, where)
			}
			// Fact 2: the loaded version's String() parses (rcVerSlot).
			if _, err := semver.NewVersion(cv.String()); err != nil {
				t.Fatalf("%q: loaded version's String() %q does not parse", s, cv.String())
			}
			// Fact 1: MustDetectDowngrade's check holds of the loaded value.
			if !svAccepts(semver.MustParse(version.Version), cv) {
				t.Fatalf("%q: loaded version not accepted", s)
			}
		} else {
			refused++
			t.Logf("%q (%d bytes) refused by the definition; chain: %q", s, len(s), where)
		}
	}
	t.Logf("%d admitted, %d valid but refused", admitted, refused)
	// The length conjunct: a version the server accepts whose String() does not parse back.
	s := "v1-" + strings.Repeat("a", 253)
	if where, _ := chain(t, s); where != "Recover ClusterVersionFromBackend" {
		t.Fatalf("long version: chain panicked at %q, want Recover ClusterVersionFromBackend", where)
	}
	if atMostServer(s) {
		t.Fatalf("long version admitted")
	}
	// Without the length conjunct it would be admitted (it is below the server's version).
	if !svAccepts(semver.MustParse(version.Version), semver.MustParse(s)) {
		t.Fatalf("long version not below the server's")
	}
}

func TestMonitorProposalsAdmitted(t *testing.T) {
	sv := semver.MustParse(version.Version)
	for _, s := range []string{version.MinClusterVersion,
		semver.New(sv.Major(), sv.Minor(), 0, "", "").String(), "3.6.0", "3.7.0"} {
		if !atMostServer(s) {
			t.Fatalf("%q not admitted", s)
		}
	}
	for _, s := range []string{"3.8.1", "3.9.0", "4.0.0"} {
		if atMostServer(s) {
			t.Fatalf("%q admitted", s)
		}
		if where, _ := chain(t, s); where != "SetVersion MustDetectDowngrade" {
			t.Fatalf("%q: chain %q", s, where)
		}
	}
}
