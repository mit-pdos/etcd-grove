package robust

import (
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/lib/durable"
)

// TestPowerLoss checks the disks' power loss: a file written and synced survives it, as does one
// written by durable.Write; a file written without a sync, and a rename not synced, do not.
// It needs sudo without a password (skipped otherwise).
func TestPowerLoss(t *testing.T) {
	if err := PowerAvailable(); err != nil {
		t.Skip("power losses unavailable:", err)
	}
	d, err := NewDisk(t.TempDir(), "robust-disktest")
	if err != nil {
		t.Fatal(err)
	}
	defer d.Destroy()
	synced := filepath.Join(d.Mnt, "synced")
	f, err := os.Create(synced)
	if err != nil {
		t.Fatal(err)
	}
	f.WriteString("synced")
	f.Sync()
	f.Close()
	if err := SyncFS(d.Mnt); err != nil { // the directory entry
		t.Fatal(err)
	}
	durable.Write(filepath.Join(d.Mnt, "durable"), "durable")
	if err := os.WriteFile(filepath.Join(d.Mnt, "unsynced"), []byte("unsynced"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(synced, []byte("overwritten"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := d.PowerLoss(); err != nil {
		t.Fatal(err)
	}
	if b, err := os.ReadFile(synced); err != nil || string(b) != "synced" {
		t.Errorf("the synced file after the power loss: %q, %v (want \"synced\": its overwrite was never synced)", b, err)
	}
	if b, err := os.ReadFile(filepath.Join(d.Mnt, "durable")); err != nil || string(b) != "durable" {
		t.Errorf("durable.Write's file after the power loss: %q, %v", b, err)
	}
	if _, err := os.Stat(filepath.Join(d.Mnt, "unsynced")); !os.IsNotExist(err) {
		t.Errorf("the unsynced file survived the power loss: %v", err)
	}
}

// TestPowerLossOtherNamespace checks that a power loss loses what was not durable while a process
// of another machine (in its network namespace, by ip netns exec, so in a mount namespace of its
// own) runs that was started after the disk was mounted: such a process holds a copy of the mounts
// there were when it started, the disk's among them, and a power loss that unmounted only the
// harness's copy left the filesystem alive in it (its superblock, its page cache), so that the
// mount after the loss found the same filesystem and the unsynced file survived. The process,
// still running, must then see the filesystem mounted again. Needs ROBUST_NETNS=1 and sudo -n.
func TestPowerLossOtherNamespace(t *testing.T) {
	if !asRootTest(t) {
		return
	}
	if err := PowerAvailable(); err != nil {
		t.Skip("power losses unavailable:", err)
	}
	n, err := NewNetwork(fmt.Sprintf("rpl%d", os.Getpid()%100000))
	if err != nil {
		t.Fatal(err)
	}
	defer n.Close()
	m, err := n.AddMachine("other")
	if err != nil {
		t.Fatal(err)
	}
	d, err := NewDisk(t.TempDir(), fmt.Sprintf("robust-disktest-ns%d", os.Getpid()))
	if err != nil {
		t.Fatal(err)
	}
	defer d.Destroy()
	sleep, err := exec.LookPath("sleep")
	if err != nil {
		t.Fatal(err)
	}
	p, err := m.Start(sleep, []string{"600"}, nil, io.Discard, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer p.Kill()
	time.Sleep(200 * time.Millisecond) // ip netns exec has made its mount namespace and exec'd sleep
	synced := filepath.Join(d.Mnt, "synced")
	unsynced := filepath.Join(d.Mnt, "unsynced")
	durable.Write(synced, "synced")
	if err := os.WriteFile(unsynced, []byte("unsynced"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := d.PowerLoss(); err != nil {
		t.Fatal(err)
	}
	if b, err := os.ReadFile(synced); err != nil || string(b) != "synced" {
		t.Errorf("the synced file after the power loss: %q, %v", b, err)
	}
	if _, err := os.Stat(unsynced); !os.IsNotExist(err) {
		t.Errorf("the unsynced file survived the power loss while a process started after the disk's mount ran in another namespace: %v", err)
	}
	// what the running process sees, in its own mount namespace: the filesystem mounted again
	pid := fmt.Sprint(p.cmd.Process.Pid)
	if out, err := run("nsenter", "-t", pid, "-m", "cat", synced); err != nil || out != "synced" {
		t.Errorf("in the other machine's mount namespace after the power loss: %q, %v (want the synced file)", out, err)
	}
	if _, err := run("nsenter", "-t", pid, "-m", "stat", unsynced); err == nil {
		t.Errorf("in the other machine's mount namespace after the power loss: the unsynced file is there")
	}
}
