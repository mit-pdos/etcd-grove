//go:build linux

package semantics

// Measurements behind meta_path_too_long.go, on the stock-ext4 configuration (env_config.go): run-models-on-stock-ext4.sh
// runs them with the other models' tests (`-run TestPathTooLong`).

import (
	"crypto/sha256"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"syscall"
	"testing"

	"golang.org/x/sys/unix"
)

// ptlSnapshot is everything a call could change under root, read through *at calls from directory
// fds (so that entries whose full path is too long are read too): for every entry, its relative
// path, inode, mode, size, link count, mtime and ctime, and a file's contents' hash.
func ptlSnapshot(t *testing.T, root string) []string {
	t.Helper()
	var out []string
	var walk func(dfd int, rel string)
	walk = func(dfd int, rel string) {
		var st syscall.Stat_t
		if err := syscall.Fstat(dfd, &st); err != nil {
			t.Fatalf("fstat %s: %v", rel, err)
		}
		out = append(out, fmt.Sprintf("%s dir ino=%d nlink=%d mtime=%d.%d ctime=%d.%d", rel, st.Ino,
			st.Nlink, st.Mtim.Sec, st.Mtim.Nsec, st.Ctim.Sec, st.Ctim.Nsec))
		f := os.NewFile(uintptr(dfd), rel)
		names, err := f.Readdirnames(-1)
		if err != nil {
			t.Fatalf("readdir %s: %v", rel, err)
		}
		sort.Strings(names)
		for _, n := range names {
			var cs unix.Stat_t
			if err := unix.Fstatat(dfd, n, &cs, unix.AT_SYMLINK_NOFOLLOW); err != nil {
				t.Fatalf("fstatat %s/%s: %v", rel, n, err)
			}
			if cs.Mode&syscall.S_IFMT == syscall.S_IFDIR {
				cfd, err := syscall.Openat(dfd, n, syscall.O_RDONLY|syscall.O_DIRECTORY|syscall.O_CLOEXEC, 0)
				if err != nil {
					t.Fatalf("openat %s/%s: %v", rel, n, err)
				}
				walk(cfd, rel+"/"+n)
				continue
			}
			cfd, err := syscall.Openat(dfd, n, syscall.O_RDONLY|syscall.O_CLOEXEC, 0)
			if err != nil {
				t.Fatalf("openat %s/%s: %v", rel, n, err)
			}
			cf := os.NewFile(uintptr(cfd), n)
			h := sha256.New()
			buf := make([]byte, 1<<16)
			for {
				k, err := cf.Read(buf)
				h.Write(buf[:k])
				if err != nil {
					break
				}
			}
			cf.Close()
			out = append(out, fmt.Sprintf("%s/%s file ino=%d nlink=%d size=%d mtime=%d.%d ctime=%d.%d sha=%x",
				rel, n, cs.Ino, cs.Nlink, cs.Size, cs.Mtim.Sec, cs.Mtim.Nsec, cs.Ctim.Sec, cs.Ctim.Nsec,
				h.Sum(nil)))
		}
		f.Close()
	}
	dfd, err := syscall.Open(root, syscall.O_RDONLY|syscall.O_DIRECTORY|syscall.O_CLOEXEC, 0)
	if err != nil {
		t.Fatal(err)
	}
	walk(dfd, ".")
	return out
}

// ptlDeep makes under dir a chain of directories of 200-byte names whose path is just short of
// `upto` bytes, through mkdirat from the previous directory's fd (so it can go past PATH_MAX), and
// returns its path and an fd on its last directory.
func ptlDeep(t *testing.T, dir string, upto int) (string, int) {
	t.Helper()
	p := dir
	dfd, err := syscall.Open(dir, syscall.O_RDONLY|syscall.O_DIRECTORY|syscall.O_CLOEXEC, 0)
	if err != nil {
		t.Fatal(err)
	}
	c := strings.Repeat("c", 200)
	for len(p)+201 < upto {
		if err := syscall.Mkdirat(dfd, c, 0o700); err != nil {
			t.Fatalf("mkdirat at length %d: %v", len(p), err)
		}
		nfd, err := syscall.Openat(dfd, c, syscall.O_RDONLY|syscall.O_DIRECTORY|syscall.O_CLOEXEC, 0)
		if err != nil {
			t.Fatal(err)
		}
		syscall.Close(dfd)
		dfd = nfd
		p += "/" + c
	}
	return p, dfd
}

// TestPathTooLong: every path call the extension models (open with and without O_CREAT and O_TRUNC,
// of files and directories, mkdir, unlink, rmdir, rename with either side or both too long, lstat
// and stat, and the os functions over them), on a path that does not fit (PathFits: a component of
// 256 bytes, a path of 4096 bytes, of 5000 bytes, and existing entries whose full path is 4096 bytes
// or more, made through *at calls), fails, and nothing under the test directory changes (every
// entry's inode, mode, size, link count, mtime, ctime and contents, read through *at calls).
func TestPathTooLong(t *testing.T) {
	dir, err := filepath.Abs(extDir(t))
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(dir+"/f", []byte("contents of f"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.Mkdir(dir+"/d", 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(dir+"/d/g", []byte("contents of g"), 0o600); err != nil {
		t.Fatal(err)
	}
	// deep: a chain of directories whose path is just short of 4096 bytes; inside it, through
	// *at calls, a file x and a directory y (with a file z) at full paths of 4096 bytes or more.
	deep, dfd := ptlDeep(t, dir, 4096)
	pad := 4096 - len(deep) - 1 // a name making deep/<name> exactly 4096 bytes
	if pad < 2 || pad > 255 {
		t.Fatalf("pad %d", pad)
	}
	xName := strings.Repeat("x", pad)
	yName := strings.Repeat("y", pad+10)
	xfd, err := syscall.Openat(dfd, xName, syscall.O_RDWR|syscall.O_CREAT|syscall.O_CLOEXEC, 0o600)
	if err != nil {
		t.Fatalf("openat x: %v", err)
	}
	syscall.Write(xfd, []byte("contents of x"))
	syscall.Close(xfd)
	if err := syscall.Mkdirat(dfd, yName, 0o700); err != nil {
		t.Fatalf("mkdirat y: %v", err)
	}
	yfd, err := syscall.Openat(dfd, yName, syscall.O_RDONLY|syscall.O_DIRECTORY|syscall.O_CLOEXEC, 0)
	if err != nil {
		t.Fatal(err)
	}
	zfd, err := syscall.Openat(yfd, "z", syscall.O_RDWR|syscall.O_CREAT|syscall.O_CLOEXEC, 0o600)
	if err != nil {
		t.Fatalf("openat z: %v", err)
	}
	syscall.Write(zfd, []byte("contents of z"))
	syscall.Close(zfd)
	syscall.Close(yfd)
	if err := syscall.Mkdirat(dfd, "e", 0o700); err != nil { // deep/e: an empty directory that fits
		t.Fatal(err)
	}
	syscall.Close(dfd)
	x := deep + "/" + xName // exists, 4096 bytes
	y := deep + "/" + yName // exists, a directory, 4106 bytes
	z := y + "/z"           // exists, a file under it
	if len(x) != 4096 {
		t.Fatalf("len(x) = %d", len(x))
	}

	n256 := strings.Repeat("b", 256)
	bad := map[string]string{
		"name256":      dir + "/" + n256,                                       // absent, a 256-byte component
		"name256/x":    dir + "/" + n256 + "/x",                                // a 256-byte directory component
		"d/name256":    dir + "/d/" + n256,                                     // in an existing directory
		"path4096":     deep + "/" + strings.Repeat("w", pad),                  // absent, 4096 bytes
		"path5000":     deep + strings.Repeat("/"+strings.Repeat("v", 200), 5), // absent, components of 200
		"x (file)":     x,
		"y (dir)":      y,
		"z (in y)":     z,
		"path4096 dir": deep + "/" + strings.Repeat("w", pad-1) + "/", // 4096 bytes with the trailing slash
	}
	if len(bad["path4096"]) != 4096 || len(bad["path5000"]) < 4096 {
		t.Fatalf("lengths %d %d", len(bad["path4096"]), len(bad["path5000"]))
	}

	before := ptlSnapshot(t, dir)
	errnos := map[string]int{}
	note := func(call, name string, err error) {
		if err == nil {
			t.Errorf("%s of %s (%d bytes) succeeded", call, name, len(bad[name]))
			return
		}
		var en syscall.Errno
		for e := err; e != nil; {
			if x, ok := e.(syscall.Errno); ok {
				en = x
				break
			}
			u, ok := e.(interface{ Unwrap() error })
			if !ok {
				break
			}
			e = u.Unwrap()
		}
		errnos[fmt.Sprintf("%s=%v", call, en)]++
	}
	for name, p := range bad {
		for _, fl := range []int{syscall.O_RDONLY, syscall.O_RDWR, syscall.O_WRONLY | syscall.O_TRUNC,
			syscall.O_RDWR | syscall.O_CREAT, syscall.O_RDWR | syscall.O_CREAT | syscall.O_TRUNC,
			syscall.O_RDONLY | syscall.O_CLOEXEC} {
			fd, err := syscall.Open(p, fl, 0o600)
			if err == nil {
				syscall.Close(fd)
			}
			note(fmt.Sprintf("open(%#x)", fl), name, err)
		}
		note("mkdir", name, syscall.Mkdir(p, 0o700))
		note("unlink", name, syscall.Unlink(p))
		note("rmdir", name, syscall.Rmdir(p))
		note("rename(f, p)", name, syscall.Rename(dir+"/f", p))
		note("rename(d, p)", name, syscall.Rename(dir+"/d", p))
		note("rename(p, f2)", name, syscall.Rename(p, dir+"/f2"))
		note("rename(p, d/e2)", name, syscall.Rename(p, dir+"/d/e2"))
		note("rename(p, deep/e)", name, syscall.Rename(p, deep+"/e"))
		note("rename(p, p)", name, syscall.Rename(p, p))
		var st syscall.Stat_t
		note("lstat", name, syscall.Lstat(p, &st))
		note("stat", name, syscall.Stat(p, &st))
		// the os functions the models cover, over these calls
		_, err := os.OpenFile(p, os.O_RDWR|os.O_CREATE|os.O_TRUNC, 0o600)
		note("os.OpenFile", name, err)
		_, err = os.Open(p)
		note("os.Open", name, err)
		_, err = os.ReadDir(p)
		note("os.ReadDir", name, err)
		note("os.WriteFile", name, os.WriteFile(p, []byte("new"), 0o600))
		note("os.Mkdir", name, os.Mkdir(p, 0o700))
		note("os.MkdirAll", name, os.MkdirAll(p, 0o700))
		note("os.Remove", name, os.Remove(p))
		note("os.Rename(f, p)", name, os.Rename(dir+"/f", p))
		note("os.Rename(p, f2)", name, os.Rename(p, dir+"/f2"))
		_, err = os.Stat(p)
		note("os.Stat", name, err)
		_, err = os.Lstat(p)
		note("os.Lstat", name, err)
	}
	after := ptlSnapshot(t, dir)
	if strings.Join(before, "\n") != strings.Join(after, "\n") {
		t.Errorf("the tree changed:\nbefore:\n%s\nafter:\n%s", strings.Join(before, "\n"),
			strings.Join(after, "\n"))
	}
	var keys []string
	for k := range errnos {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	t.Logf("%d entries unchanged; errnos seen (call=errno: count over the %d paths):", len(after), len(bad))
	for _, k := range keys {
		t.Logf("  %s: %d", k, errnos[k])
	}
}

// TestPathTooLongRemoveAll: a contrast. os.RemoveAll of a directory that fits, holding entries whose
// full path does not fit, removes them all: Go's removeAllFrom works through unlinkat/openat relative
// to a directory fd, with short names, so no path it passes to the kernel is too long. (The model of
// RemoveAll, models/os/model.go, names each entry by its full path: see meta_path_too_long.go,
// "RemoveAll".)
func TestPathTooLongRemoveAll(t *testing.T) {
	dir, err := filepath.Abs(extDir(t))
	if err != nil {
		t.Fatal(err)
	}
	deep, dfd := ptlDeep(t, dir, 4000)
	fd, err := syscall.Openat(dfd, strings.Repeat("x", 250), syscall.O_RDWR|syscall.O_CREAT|syscall.O_CLOEXEC, 0o600)
	if err != nil {
		t.Fatal(err)
	}
	syscall.Close(fd)
	syscall.Close(dfd)
	if long := deep + "/" + strings.Repeat("x", 250); len(long) < 4096 {
		t.Fatalf("len %d", len(long))
	}
	top := dir + "/" + strings.Repeat("c", 200)
	if err := os.RemoveAll(top); err != nil {
		t.Fatalf("RemoveAll: %v", err)
	}
	if _, err := os.Lstat(top); !os.IsNotExist(err) {
		t.Fatalf("after RemoveAll, lstat: %v", err)
	}
	t.Logf("RemoveAll of %s (a file at %d bytes below it) returned nil and removed it", top[len(dir):],
		len(deep)+251)
}
