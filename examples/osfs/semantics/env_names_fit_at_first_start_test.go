//go:build linux

package semantics

// Measurement behind env_names_fit_at_first_start.go, for the stock-ext4 configuration (env_config.go):
// run-models-on-stock-ext4.sh -run '^TestNamesFitAtFirstStart$' (passed on the stock-ext4 configuration on 2026-12-13: see the example).

import (
	"errors"
	"os"
	"strings"
	"syscall"
	"testing"

	"golang.org/x/sys/unix"
)

// TestNamesFitAtFirstStart: every system call that adds a directory entry fails with ENAMETOOLONG on
// a 256-byte name and succeeds on a 255-byte one, and a directory read returns the 255-byte names
// whole: no call of the program (or of anyone else) puts a longer name in a tree of the stock-ext4 configuration.
func TestNamesFitAtFirstStart(t *testing.T) {
	dir := extDir(t)
	if err := os.WriteFile(dir+"/src", []byte("s"), 0o600); err != nil {
		t.Fatal(err)
	}
	dfd, err := syscall.Open(dir, syscall.O_RDONLY|syscall.O_DIRECTORY|syscall.O_CLOEXEC, 0)
	if err != nil {
		t.Fatal(err)
	}
	defer syscall.Close(dfd)
	// each adder makes the entry `name` under dir (a fresh source where it needs one)
	type adder struct {
		what string
		add  func(name string) error
	}
	src := 0
	fresh := func() string { // a fresh file to move or link from
		src++
		p := dir + "/src" + strings.Repeat("_", src)
		if err := os.WriteFile(p, []byte("s"), 0o600); err != nil {
			t.Fatal(err)
		}
		return p
	}
	adders := []adder{
		{"open O_CREAT", func(n string) error {
			fd, err := syscall.Open(dir+"/"+n, syscall.O_RDWR|syscall.O_CREAT|syscall.O_EXCL|syscall.O_CLOEXEC, 0o600)
			if err == nil {
				syscall.Close(fd)
			}
			return err
		}},
		{"openat O_CREAT", func(n string) error {
			fd, err := syscall.Openat(dfd, n, syscall.O_RDWR|syscall.O_CREAT|syscall.O_EXCL|syscall.O_CLOEXEC, 0o600)
			if err == nil {
				syscall.Close(fd)
			}
			return err
		}},
		{"mkdir", func(n string) error { return syscall.Mkdir(dir+"/"+n, 0o700) }},
		{"mkdirat", func(n string) error { return unix.Mkdirat(dfd, n, 0o700) }},
		{"mknod fifo", func(n string) error { return syscall.Mkfifo(dir+"/"+n, 0o600) }},
		{"symlink", func(n string) error { return syscall.Symlink("src", dir+"/"+n) }},
		{"link", func(n string) error { return syscall.Link(fresh(), dir+"/"+n) }},
		{"linkat", func(n string) error { return unix.Linkat(unix.AT_FDCWD, fresh(), dfd, n, 0) }},
		{"rename", func(n string) error { return syscall.Rename(fresh(), dir+"/"+n) }},
		{"renameat2 NOREPLACE", func(n string) error {
			return unix.Renameat2(unix.AT_FDCWD, fresh(), dfd, n, unix.RENAME_NOREPLACE)
		}},
	}
	want := map[string]bool{}
	for i, a := range adders {
		c := byte('a' + i)
		long := strings.Repeat(string(c), 256)
		if err := a.add(long); !errors.Is(err, syscall.ENAMETOOLONG) {
			t.Errorf("%s of a 256-byte name: %v, want ENAMETOOLONG", a.what, err)
		}
		if _, err := os.Lstat(dir + "/" + long); !errors.Is(err, syscall.ENAMETOOLONG) {
			t.Errorf("after %s: lstat of the 256-byte name: %v, want ENAMETOOLONG", a.what, err)
		}
		fit := strings.Repeat(string(c), 255)
		if err := a.add(fit); err != nil {
			t.Errorf("%s of a 255-byte name: %v, want success", a.what, err)
		}
		want[fit] = true
	}
	f, err := os.Open(dir)
	if err != nil {
		t.Fatal(err)
	}
	names, err := f.Readdirnames(-1)
	f.Close()
	if err != nil {
		t.Fatal(err)
	}
	for _, n := range names {
		if len(n) > 255 {
			t.Errorf("readdir returned a name of %d bytes", len(n))
		}
		delete(want, n)
	}
	for n := range want {
		t.Errorf("readdir did not return the 255-byte name %q...", n[:8])
	}
}
