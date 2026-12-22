//go:build godebugdiff

// The differential test of internal/godebug's Go model (models/internal/godebug/model.go) against the real
// package of go1.27.3. run.sh compiles it into the real internal/godebug, with a copy of the model's
// modelSetting whose choice point is the variable ModelChoose.
package godebug_test

import (
	. "internal/godebug"
	"math/rand/v2"
	"os"
	"strings"
	"testing"
)

var urlNames = []string{"urlmaxqueryparams", "urlstrictcolons"}

// randomEnv is a GODEBUG string: settings of the two names, of others and of near misses, with empty and
// repeated parts, several '=' and '#', and now and then plain noise.
func randomEnv(r *rand.Rand) string {
	pick := func(xs ...string) string { return xs[r.IntN(len(xs))] }
	var parts []string
	for n := r.IntN(6); n > 0; n-- {
		if r.IntN(5) == 0 {
			var b strings.Builder
			for k := r.IntN(8); k > 0; k-- {
				b.WriteString(pick(",", "=", "#", " ", "a", "urlstrictcolons", "\x00", "é"))
			}
			parts = append(parts, b.String())
			continue
		}
		p := pick(urlNames[0], urlNames[1], urlNames[0]+"x", " "+urlNames[1], "http2debug", "")
		p += pick("=", "=", "=", "=", "==", "")
		p += pick("", "0", "1", "5", "10001", "-1", "x=y")
		p += pick("", "", "", "", "#", "#y", "#n", "#!!", "#1", "#0#1")
		parts = append(parts, p)
	}
	return strings.Join(parts, ",")
}

// TestModelSetting: after the runtime's update of the cache to env, the real Value is one of the model's
// results: its only one if the setting has no '#', otherwise the text or "".
func TestModelSetting(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	set, patterns, enabled, disabled := 0, 0, 0, 0
	for i := 0; i < 300000; i++ {
		env := randomEnv(r)
		Update("", env)
		for _, n := range urlNames {
			ModelChoose = false
			text := ModelSetting(env, n)
			ModelChoose = true
			other := ModelSetting(env, n)
			got := New(n).Value()
			realText, pattern := Cached(n)
			if text != realText {
				t.Fatalf("GODEBUG=%q: %s: the model's text is %q, Go's %q", env, n, text, realText)
			}
			if got != text && got != other {
				t.Fatalf("GODEBUG=%q: %s: Go returns %q, the model %q or %q", env, n, got, text, other)
			}
			if !pattern && got != text {
				t.Fatalf("GODEBUG=%q: %s: no pattern, but Go returns %q for the text %q", env, n, got, text)
			}
			if other != text {
				patterns++
				if other != "" {
					t.Fatalf("GODEBUG=%q: %s: the model's other choice is %q", env, n, other)
				}
				if got == text {
					enabled++
				} else {
					disabled++
				}
			}
			if text != "" {
				set++
			}
		}
	}
	t.Logf("%d settings with a value, %d with a pattern (Go returned the text for %d, \"\" for %d)", set, patterns, enabled, disabled)
	if set == 0 || enabled == 0 || disabled == 0 {
		t.Error("a case was never reached")
	}
}

// TestDefault: what the go command built in for the main module (run.sh runs it from each examples module) sets
// neither name. WANT_DEFAULT is run.sh's control: the value both must have instead.
func TestDefault(t *testing.T) {
	if _, ok := os.LookupEnv("GODEBUG"); ok {
		t.Fatal("run without GODEBUG")
	}
	for _, n := range urlNames {
		want := os.Getenv("WANT_DEFAULT")
		if got := New(n).Value(); got != want {
			t.Errorf("%s is %q by default, not %q", n, got, want)
		}
	}
}
