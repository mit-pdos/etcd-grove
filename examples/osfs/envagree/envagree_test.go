//go:build linux

package envagree

import (
	"os"
	"syscall"
	"testing"
)

const childVar = "ENVAGREE_CHILD=1"

// TestCheck runs Check in children launched with crafted environments
// (syscall.ForkExec passes them as given; os/exec would drop duplicates).
func TestCheck(t *testing.T) {
	if os.Getenv("ENVAGREE_CHILD") == "1" {
		Check()
		return
	}
	bin, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	for _, envp := range [][]string{
		{},
		{"ETCD_NAME=a"},
		{"ETCD_NAME=", "ETCD_NAME=a"},
		{"ETCD_NAME"},
		{"=ETCD_NAME=a"},
		{"=x", "=ETCD_NAME=a", "", "PATH=/bin", "PATH=ETCD_NAME=a"},
		{"XETCD_NAME=a", "etcd_name=a"},
	} {
		pid, err := syscall.ForkExec(bin, []string{bin, "-test.run=^TestCheck$"}, &syscall.ProcAttr{
			Env:   append([]string{childVar}, envp...),
			Files: []uintptr{0, 1, 2},
		})
		if err != nil {
			t.Fatal(err)
		}
		var ws syscall.WaitStatus
		if _, err := syscall.Wait4(pid, &ws, 0, nil); err != nil {
			t.Fatal(err)
		}
		if !ws.Exited() || ws.ExitStatus() != 0 {
			t.Errorf("envp %q: child %v", envp, ws)
		}
	}
}
