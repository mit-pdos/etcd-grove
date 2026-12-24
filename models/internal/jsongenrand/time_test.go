package jsongenrand

import (
	"os"
	"path/filepath"
	"testing"
)

// Go 1.27 gives time.Time its own decoder. Exercise it in a generated
// codec, including the two differences found in the probing.Health review.
func TestTime(t *testing.T) {
	s := newSetup(t)
	dir := t.TempDir()
	s.module(t, dir, `package t

import "time"

type Health struct {
	OK bool
	Now time.Time
}
`, []string{"t.Health"})
	// Generate the same-package methods used by the probe.
	cfg := filepath.Join(dir, "json.toml")
	data, err := os.ReadFile(cfg)
	must(t, err)
	must(t, os.WriteFile(cfg, append(data, "package = \"jsongenrand.tmp/t\"\n"...), 0o644))
	if out, code := runCode(dir, nil, "python3", s.jsongen, "json.toml", "t", "--pkg", "t", "--no-test"); code != 0 {
		t.Fatalf("jsongen exit %d\n%s", code, out)
	}
	test, err := os.ReadFile(filepath.Join("testdata", "time_test.go"))
	must(t, err)
	must(t, os.WriteFile(filepath.Join(dir, "t", "time_test.go"), test, 0o644))
	if out, code := runCode(dir, nil, "go", "test", "-tags=netmodel", "-count=1", "./t"); code != 0 {
		t.Fatal(out)
	}
}
