package grpcpri

import (
	"os"
	"os/exec"
	"strings"
	"testing"
)

func TestMainPanics(t *testing.T) {
	if os.Getenv("GRPCPRI_CHILD") == "1" {
		Main()
		return
	}
	cmd := exec.Command(os.Args[0], "-test.run=^TestMainPanics$")
	cmd.Env = append(os.Environ(), "GRPCPRI_CHILD=1")
	out, err := cmd.CombinedOutput()
	s := string(out)
	if i := strings.Index(s, "goroutine "); i > 0 && len(s) > i+300 {
		s = s[:i+300]
	}
	t.Logf("child: %v\n%s", err, s)
	if err == nil || !strings.Contains(string(out), "grpcpri: the handler got a request") {
		t.Fatalf("Main did not panic as expected")
	}
}
