package syncmapcrash

import (
	"os"
	"os/exec"
	"strings"
	"testing"
)

// TestRestart runs Main in a fresh process twice (a crash/restart between).
func TestRestart(t *testing.T) {
	if d := os.Getenv("SYNCMAPCRASH_DIR"); d != "" {
		Main(d)
		return
	}
	dir := t.TempDir()
	for boot := 1; boot <= 2; boot++ {
		cmd := exec.Command(os.Args[0], "-test.run=TestRestart", "-test.v")
		cmd.Env = append(os.Environ(), "SYNCMAPCRASH_DIR="+dir)
		out, err := cmd.CombinedOutput()
		t.Logf("boot %d: err=%v", boot, err)
		if boot == 2 && strings.Contains(string(out), "panic: sync.Map lost its contents at the crash") {
			t.Logf("boot 2 panicked as expected:\n%s", firstLines(string(out), 3))
			return
		}
	}
	t.Fatal("no panic")
}

func firstLines(s string, n int) string {
	ls := strings.SplitN(s, "\n", n+1)
	if len(ls) > n {
		ls = ls[:n]
	}
	return strings.Join(ls, "\n")
}
