package boltreader

// A disk that can lose power, as etcd-grove's robust harness makes one (examples/lib/robust/disk.go,
// branch robust-powerloss/2026-12-03), and as xfstests' _flakey_drop_and_remount does: ext4 with
// mkfs.ext4's defaults, mounted with the default options, on a dm-flakey device over a loop device
// (optionally under a dm-delay device whose writes take delayMs: a slow disk). A power loss switches
// dm-flakey to drop every write without flushing anything, kills the processes using the
// filesystem, unmounts it (its dirty pages and journal go to the device, which drops them), checks
// that the device is closed, switches dm-flakey back and mounts the filesystem again (the journal
// replayed, as at boot). What survives is what reached the device before the switch.
//
// Needs root: losetup, dmsetup (dm-flakey, dm-delay), mkfs.ext4, mount.

import (
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

type disk struct {
	mnt, img, loop, sectors string
	flakey                  string // the dm-flakey device's name
	delay                   string // the dm-delay device's name, if any
}

func sh(stdin string, name string, args ...string) (string, error) {
	cmd := exec.Command(name, args...)
	if stdin != "" {
		cmd.Stdin = strings.NewReader(stdin)
	}
	var out bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &out
	err := cmd.Run()
	s := strings.TrimSpace(out.String())
	if err != nil {
		return s, fmt.Errorf("%s %v: %v: %s", name, args, err, s)
	}
	return s, nil
}

func (d *disk) top() string {
	if d.delay != "" {
		return "/dev/mapper/" + d.delay
	}
	return "/dev/mapper/" + d.flakey
}

func (d *disk) allowTable() string {
	return fmt.Sprintf("0 %s flakey %s 0 180 0\n", d.sectors, d.loop)
}

func (d *disk) dropTable() string {
	return fmt.Sprintf("0 %s flakey %s 0 0 180 1 drop_writes\n", d.sectors, d.loop)
}

func newDisk(t *testing.T, delayMs int) *disk {
	t.Helper()
	if os.Geteuid() != 0 {
		t.Skip("needs root (dm-flakey, loop devices, mount)")
	}
	sh("", "modprobe", "dm-flakey")
	sh("", "modprobe", "dm-delay")
	work := t.TempDir()
	name := fmt.Sprintf("boltreader%d", os.Getpid())
	d := &disk{mnt: filepath.Join(work, "mnt"), img: filepath.Join(work, "disk.img"), flakey: name}
	must := func(_ string, err error) {
		if err != nil {
			d.destroy()
			t.Fatal(err)
		}
	}
	must("", os.MkdirAll(d.mnt, 0o755))
	f, err := os.Create(d.img)
	must("", err)
	must("", f.Truncate(1<<30))
	f.Close()
	d.loop, err = sh("", "losetup", "--find", "--show", d.img)
	must("", err)
	d.sectors, err = sh("", "blockdev", "--getsz", d.loop)
	must("", err)
	must(sh(d.allowTable(), "dmsetup", "create", d.flakey))
	if delayMs > 0 {
		d.delay = name + "d"
		// reads undelayed, writes (and the flushes fdatasync sends) delayed by delayMs
		tbl := fmt.Sprintf("0 %s delay /dev/mapper/%s 0 0 /dev/mapper/%s 0 %d\n", d.sectors, d.flakey, d.flakey, delayMs)
		must(sh(tbl, "dmsetup", "create", d.delay))
	}
	must(sh("", "mkfs.ext4", "-q", "-F", d.top()))
	must(sh("", "mount", "-t", "ext4", d.top(), d.mnt))
	must(sh("", "sync", "-f", d.mnt))
	t.Cleanup(d.destroy)
	return d
}

func (d *disk) swap(table string) error {
	if _, err := sh("", "dmsetup", "suspend", "--nolockfs", d.flakey); err != nil {
		return err
	}
	if _, err := sh(table, "dmsetup", "load", d.flakey); err != nil {
		sh("", "dmsetup", "resume", d.flakey)
		return err
	}
	_, err := sh("", "dmsetup", "resume", d.flakey)
	return err
}

// cut is the power loss's first step: from now on no write reaches the disk.
func (d *disk) cut() error { return d.swap(d.dropTable()) }

// restore ends the power loss once every process using the filesystem is dead: unmount (losing
// what was not on the disk), check that nothing holds the device, mount again (journal replay).
func (d *disk) restore() error {
	// a killed process's last threads may take a moment to leave the kernel
	var err error
	for i := 0; i < 50; i++ {
		if _, err = sh("", "umount", d.mnt); err == nil {
			break
		}
		time.Sleep(100 * time.Millisecond)
	}
	if err != nil {
		users, _ := sh("", "fuser", "-vm", d.mnt)
		return fmt.Errorf("%v (users: %s)", err, users)
	}
	name := d.flakey
	if d.delay != "" {
		name = d.delay
	}
	if open, err := sh("", "dmsetup", "info", "-c", "--noheadings", "-o", "open", name); err != nil || open != "0" {
		return fmt.Errorf("device still open after umount (%q, %v): no power loss", open, err)
	}
	if err := d.swap(d.allowTable()); err != nil {
		return err
	}
	_, err = sh("", "mount", "-t", "ext4", d.top(), d.mnt)
	return err
}

func (d *disk) destroy() {
	sh("", "umount", d.mnt)
	if d.delay != "" {
		sh("", "dmsetup", "remove", "--retry", d.delay)
	}
	sh("", "dmsetup", "remove", "--retry", d.flakey)
	if d.loop != "" {
		sh("", "losetup", "-d", d.loop)
	}
}
