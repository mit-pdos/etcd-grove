//go:build linux

package semantics

// Measurements behind meta_at_calls.go, on configuration C (env_config.go): run-models-on-c.sh
// runs them with the other models' tests (`-run 'TestAtCalls|TestAtRemoveAllModel|TestAtRemoveAllChunks'`).

import (
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"syscall"
	"testing"

	"golang.org/x/sys/unix"
)

func atExists(t *testing.T, dfd int, name string) bool {
	t.Helper()
	var st unix.Stat_t
	err := unix.Fstatat(dfd, name, &st, unix.AT_SYMLINK_NOFOLLOW)
	if err == nil {
		return true
	}
	if err != unix.ENOENT {
		t.Fatalf("fstatat %s: %v", name, err)
	}
	return false
}

func atMkfile(t *testing.T, dfd int, name string) {
	t.Helper()
	fd, err := unix.Openat(dfd, name, unix.O_RDWR|unix.O_CREAT|unix.O_EXCL|unix.O_CLOEXEC, 0o600)
	if err != nil {
		t.Fatalf("create %s: %v", name, err)
	}
	unix.Write(fd, []byte("data"))
	unix.Close(fd)
}

// TestAtCalls: unlinkat, unlinkat(AT_REMOVEDIR) and openat(O_DIRECTORY) through the fd of a
// directory whose path is past PATH_MAX succeed on names that fit; give EISDIR, ENOTEMPTY and
// ENOTDIR where they cannot succeed, changing nothing; follow the directory across a rename; and fail
// with ENAMETOOLONG on a 256-byte name, changing nothing.
func TestAtCalls(t *testing.T) {
	dir, err := filepath.Abs(extDir(t))
	if err != nil {
		t.Fatal(err)
	}
	deep, dfd := ptlDeep(t, dir, 4000)
	defer unix.Close(dfd)
	f := strings.Repeat("f", 250)
	d := strings.Repeat("d", 250)
	if n := len(deep) + 1 + len(f); n < 4096 {
		t.Fatalf("full path of %d bytes, want >= 4096", n)
	}
	t.Logf("directory path %d bytes; entries' full paths %d bytes", len(deep), len(deep)+251)

	// unlinkat of a file: success, the entry gone.
	atMkfile(t, dfd, f)
	if err := unix.Unlinkat(dfd, f, 0); err != nil {
		t.Fatalf("unlinkat file: %v", err)
	}
	if atExists(t, dfd, f) {
		t.Fatal("unlinkat file: entry still there")
	}
	t.Log("unlinkat(fd, 250-byte file, 0) = 0, entry gone")

	// openat of a directory: a fresh fd on it.
	if err := unix.Mkdirat(dfd, d, 0o700); err != nil {
		t.Fatal(err)
	}
	cfd, err := unix.Openat(dfd, d, unix.O_RDONLY|unix.O_DIRECTORY|unix.O_NOFOLLOW|unix.O_CLOEXEC, 0)
	if err != nil {
		t.Fatalf("openat dir: %v", err)
	}
	var st1, st2 unix.Stat_t
	unix.Fstat(cfd, &st1)
	unix.Fstatat(dfd, d, &st2, unix.AT_SYMLINK_NOFOLLOW)
	if st1.Ino != st2.Ino {
		t.Fatal("openat dir: fd on another inode")
	}
	t.Log("openat(fd, 250-byte dir, O_DIRECTORY) = fd on it")

	// the failures that PathErrno names, and openat of a file; nothing changes.
	atMkfile(t, cfd, "x")
	snap := ptlSnapshot(t, dir)
	if err := unix.Unlinkat(dfd, d, 0); err != unix.EISDIR {
		t.Fatalf("unlinkat dir without AT_REMOVEDIR: %v, want EISDIR", err)
	}
	if err := unix.Unlinkat(dfd, d, unix.AT_REMOVEDIR); err != unix.ENOTEMPTY {
		t.Fatalf("unlinkat non-empty dir AT_REMOVEDIR: %v, want ENOTEMPTY", err)
	}
	if !reflect.DeepEqual(snap, ptlSnapshot(t, dir)) {
		t.Fatal("a failing unlinkat changed the tree")
	}
	atMkfile(t, dfd, f)
	snap = ptlSnapshot(t, dir)
	if _, err := unix.Openat(dfd, f, unix.O_RDONLY|unix.O_DIRECTORY|unix.O_NOFOLLOW|unix.O_CLOEXEC, 0); err != unix.ENOTDIR {
		t.Fatalf("openat file O_DIRECTORY: %v, want ENOTDIR", err)
	}
	if !reflect.DeepEqual(snap, ptlSnapshot(t, dir)) {
		t.Fatal("a failing call changed the tree")
	}
	t.Log("unlinkat(dir, 0) = EISDIR; unlinkat(non-empty dir, AT_REMOVEDIR) = ENOTEMPTY; openat(file, O_DIRECTORY) = ENOTDIR; nothing changed")

	// the fd follows its directory across a rename: unlinkat through cfd after d moved.
	d2 := strings.Repeat("e", 250)
	if err := unix.Renameat(dfd, d, dfd, d2); err != nil {
		t.Fatal(err)
	}
	if err := unix.Unlinkat(cfd, "x", 0); err != nil {
		t.Fatalf("unlinkat after rename: %v", err)
	}
	mfd, err := unix.Openat(dfd, d2, unix.O_RDONLY|unix.O_DIRECTORY|unix.O_CLOEXEC, 0)
	if err != nil {
		t.Fatal(err)
	}
	if atExists(t, mfd, "x") {
		t.Fatal("unlinkat after rename: x still in the moved directory")
	}
	unix.Close(mfd)
	unix.Close(cfd)
	t.Log("after renameat(d, e), unlinkat(fd of d, x) removed e/x")

	// unlinkat(AT_REMOVEDIR) of the now empty directory: success.
	if err := unix.Unlinkat(dfd, d2, unix.AT_REMOVEDIR); err != nil {
		t.Fatalf("rmdirat empty: %v", err)
	}
	if atExists(t, dfd, d2) {
		t.Fatal("rmdirat: still there")
	}
	t.Log("unlinkat(fd, empty 250-byte dir, AT_REMOVEDIR) = 0, entry gone")

	// a 256-byte name: ENAMETOOLONG, nothing changes (also with 255- and 256-byte entries around).
	long := strings.Repeat("n", 256)
	if err := unix.Mkdirat(dfd, strings.Repeat("n", 255), 0o700); err != nil {
		t.Fatal(err)
	}
	snap = ptlSnapshot(t, dir)
	for _, c := range []struct {
		what string
		call func() error
	}{
		{"unlinkat", func() error { return unix.Unlinkat(dfd, long, 0) }},
		{"unlinkat AT_REMOVEDIR", func() error { return unix.Unlinkat(dfd, long, unix.AT_REMOVEDIR) }},
		{"openat O_DIRECTORY", func() error {
			fd, err := unix.Openat(dfd, long, unix.O_RDONLY|unix.O_DIRECTORY|unix.O_NOFOLLOW|unix.O_CLOEXEC, 0)
			if err == nil {
				unix.Close(fd)
			}
			return err
		}},
		{"unlinkat (top dir fd)", func() error {
			tfd, err := unix.Open(dir, unix.O_RDONLY|unix.O_DIRECTORY|unix.O_CLOEXEC, 0)
			if err != nil {
				return err
			}
			defer unix.Close(tfd)
			return unix.Unlinkat(tfd, long, 0)
		}},
	} {
		if err := c.call(); err != unix.ENAMETOOLONG {
			t.Fatalf("%s of a 256-byte name: %v, want ENAMETOOLONG", c.what, err)
		}
		t.Logf("%s of a 256-byte name: ENAMETOOLONG", c.what)
	}
	if !reflect.DeepEqual(snap, ptlSnapshot(t, dir)) {
		t.Fatal("a call on a 256-byte name changed the tree")
	}
	t.Log("nothing under the test directory changed")
}

// atRemoveAllFrom is the model's modelRemoveAllFrom (models/os/model.go), its calls in its order
// through the stubs' system calls (fsUnlinkat, fsOpenDirAt, fsDirReadNext's getdents, fsRmdirat),
// in its run of one pass whose one chunk reads the directory to its end: the errno it ends with, 0
// for nil.
func atRemoveAllFrom(t *testing.T, parentFd int, base string) syscall.Errno {
	errno := func(err error) syscall.Errno {
		if err == nil {
			return 0
		}
		return err.(syscall.Errno)
	}
	e := errno(unix.Unlinkat(parentFd, base, 0))
	if e == 0 || e == unix.ENOENT {
		return 0
	}
	if e != unix.EISDIR && e != unix.EPERM && e != unix.EACCES {
		return e
	}
	fd, err := unix.Openat(parentFd, base, unix.O_RDONLY|unix.O_DIRECTORY|unix.O_NOFOLLOW|unix.O_CLOEXEC, 0)
	if oe := errno(err); oe != 0 {
		if oe == unix.ENOENT {
			return 0
		}
		return oe
	}
	f := os.NewFile(uintptr(fd), base)
	names, err := f.Readdirnames(-1)
	if err != nil {
		t.Fatal(err)
	}
	var rerr syscall.Errno
	for _, n := range names {
		if pe := atRemoveAllFrom(t, fd, n); pe != 0 && rerr == 0 {
			rerr = pe
		}
	}
	f.Close()
	e4 := errno(unix.Unlinkat(parentFd, base, unix.AT_REMOVEDIR))
	if e4 == 0 || e4 == unix.ENOENT {
		return 0
	}
	if rerr != 0 {
		return rerr
	}
	return e4
}

// TestAtRemoveAllModel: the model's RemoveAll (unlink and rmdir of the path, then the parent's
// open and atRemoveAllFrom) on a directory holding a file at a 4116-byte path returns nil and
// removes it, as Go's RemoveAll does (TestPathTooLongRemoveAll).
func TestAtRemoveAllModel(t *testing.T) {
	dir, err := filepath.Abs(extDir(t))
	if err != nil {
		t.Fatal(err)
	}
	deep, dfd := ptlDeep(t, dir, 4000)
	atMkfile(t, dfd, strings.Repeat("x", 250))
	unix.Close(dfd)
	top := dir + "/" + strings.Repeat("c", 200)
	if e := unix.Unlink(top); e != unix.EISDIR {
		t.Fatalf("unlink top: %v", e)
	}
	if e := unix.Rmdir(top); e != unix.ENOTEMPTY {
		t.Fatalf("rmdir top: %v", e)
	}
	pfd, err := unix.Open(dir, unix.O_RDONLY|unix.O_CLOEXEC, 0)
	if err != nil {
		t.Fatal(err)
	}
	if e := atRemoveAllFrom(t, pfd, strings.Repeat("c", 200)); e != 0 {
		t.Fatalf("model's removeAllFrom: %v", e)
	}
	unix.Close(pfd)
	if _, err := os.Lstat(top); !os.IsNotExist(err) {
		t.Fatalf("after the model's RemoveAll, lstat: %v", err)
	}
	t.Logf("the model's RemoveAll of %s (a file at %d bytes below it) returned nil and removed it",
		top[len(dir):], len(deep)+251)
}

// TestAtRemoveAllChunks: Go's RemoveAll of a directory of 2000 files reads it in chunks of 1024
// names (Readdirnames(1024)), removes each chunk's names and closes and reopens the directory before
// the next chunk. Another thread creates x as soon as f0 is gone. In the trials where f0 was in the
// first chunk, the second pass reads x among the old names left, in hash order, and removes x
// before at least one old name: the run the model allows since its passes read any prefix of the
// directory (models/os/model.go, modelRemoveAllFrom; notes/axiom-review/fs-r2-pathfits.md, F1),
// and which it excluded under NoIoErr when a pass read the whole directory. The test counts the
// trials of each outcome and requires at least one of that run.
//
// Each trial names its files with its own prefix (t<tr>.f<i>, t<tr>.x): ext4 returns a directory's
// names in the order of their hashes under the filesystem's hash seed, so with the same names in
// every trial, whether f0 falls in the first chunk was decided once per filesystem (all trials or
// none: measured on C, 2026-12-10, notes/axiom-review/fs-osmodel-i85/). With names of their own, the
// trials are independent draws, each about 1/2.
func TestAtRemoveAllChunks(t *testing.T) {
	dir, err := filepath.Abs(extDir(t))
	if err != nil {
		t.Fatal(err)
	}
	const n, trials = 2000, 40
	var before, after, xLeft, late int
	for tr := 0; tr < trials; tr++ {
		d := fmt.Sprintf("%s/t%d", dir, tr)
		f0 := fmt.Sprintf("%s/t%d.f0", d, tr)
		x := fmt.Sprintf("%s/t%d.x", d, tr)
		name := func(i int) string { return fmt.Sprintf("%s/t%d.f%d", d, tr, i) }
		if err := os.Mkdir(d, 0o700); err != nil {
			t.Fatal(err)
		}
		for i := 0; i < n; i++ {
			f, err := os.OpenFile(name(i), os.O_RDWR|os.O_CREATE|os.O_EXCL, 0o600)
			if err != nil {
				t.Fatal(err)
			}
			f.Close()
		}
		done := make(chan error, 1)
		go func() { done <- os.RemoveAll(d) }()
		for { // wait for f0 to go
			_, err := os.Lstat(f0)
			if err == nil {
				continue
			}
			if !os.IsNotExist(err) {
				t.Fatal(err)
			}
			break
		}
		if err := os.WriteFile(x, nil, 0o600); err != nil {
			if !os.IsNotExist(err) {
				t.Fatal(err)
			}
			late++ // d already gone
			<-done
			continue
		}
		var rerr error
		ended := false
		for { // wait for x to go, or RemoveAll to end with it there
			_, err := os.Lstat(x)
			if os.IsNotExist(err) {
				break
			}
			if err != nil {
				t.Fatal(err)
			}
			select {
			case rerr = <-done:
				ended = true
			default:
			}
			if ended {
				break
			}
		}
		if ended {
			if _, err := os.Lstat(x); err == nil {
				xLeft++ // x created after the last pass's read: rmdir failed, x left
				t.Logf("trial %d: x created after the last read; RemoveAll: %v", tr, rerr)
				if err := os.RemoveAll(d); err != nil {
					t.Fatal(err)
				}
				continue
			}
		}
		left := 0 // old names there now, with x gone: removed after x
		for i := 0; i < n; i++ {
			if _, err := os.Lstat(name(i)); err == nil {
				left++
			}
		}
		if !ended {
			rerr = <-done
		}
		if rerr != nil {
			t.Fatalf("trial %d: RemoveAll: %v", tr, rerr)
		}
		if _, err := os.Lstat(d); !os.IsNotExist(err) {
			t.Fatalf("trial %d: d still there: %v", tr, err)
		}
		if left > 0 {
			before++
			t.Logf("trial %d: x removed while %d old names were still there; RemoveAll nil", tr, left)
		} else {
			after++
		}
	}
	t.Logf("%d trials of %d files: x removed before an old name %d, after every old name %d, left (x created after the last read) %d, d gone before x %d",
		trials, n, before, after, xLeft, late)
	if before == 0 {
		t.Fatal("no trial removed x before an old name")
	}
}
