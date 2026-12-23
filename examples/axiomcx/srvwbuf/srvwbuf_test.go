package srvwbuf

import (
	"os"
	"os/exec"
	"strings"
	"testing"
)

// TestMain_ runs Main in a process of its own: it dies of grpc's panic.
func TestMain_(t *testing.T) {
	if os.Getenv("SRVWBUF_CHILD") == "1" {
		Main()
		return
	}
	for i := 0; i < 20; i++ {
		cmd := exec.Command(os.Args[0], "-test.run=^TestMain_$")
		cmd.Env = append(os.Environ(), "SRVWBUF_CHILD=1")
		out, err := cmd.CombinedOutput()
		if err == nil || !strings.Contains(string(out), "makeslice: len out of range") {
			t.Fatalf("run %d: no panic: %v\n%s", i, err, out)
		}
		if i == 0 {
			t.Logf("%s", out)
		}
	}
}
