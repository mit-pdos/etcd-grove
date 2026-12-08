package semantics

import (
	"encoding/binary"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"strconv"
	"strings"
	"syscall"
	"testing"
)

// meta_perm_owner.go: what a non-root process's own modes deny it. Needs root (to run the
// child as nobody, uid 65534).

// permOwnerRes is what the child reports: the errno of each step (0: success), and the mode.
type permOwnerRes struct {
	create, write, reopen, list, inner, walk int
	mode                                     uint32
}

// asNobodyPerm runs op ("file" or "dir") of path with perm under umask as nobody.
func asNobodyPerm(t *testing.T, op, path string, perm, umask uint32) permOwnerRes {
	t.Helper()
	bin, err := os.MkdirTemp("", "perm-owner-")
	if err != nil {
		t.Fatal(err)
	}
	defer os.RemoveAll(bin)
	self, err := os.ReadFile(os.Args[0])
	if err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(bin, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(bin+"/t", self, 0o755); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command(bin+"/t", "-test.run=^TestPermOwnerHelper$", "-test.count=1")
	cmd.Env = append(os.Environ(), fmt.Sprintf("PERM_OWNER_HELPER=%s %s %o %o", op, path, perm, umask))
	cmd.SysProcAttr = &syscall.SysProcAttr{Credential: &syscall.Credential{Uid: 65534, Gid: 65534}}
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("child: %v\n%s", err, out)
	}
	i := strings.Index(string(out), "HELPER-PERM ")
	if i < 0 {
		t.Fatalf("child: %s", out)
	}
	var r permOwnerRes
	if _, err := fmt.Sscanf(string(out[i:]), "HELPER-PERM %d %d %d %d %d %d %o",
		&r.create, &r.write, &r.reopen, &r.list, &r.inner, &r.walk, &r.mode); err != nil {
		t.Fatalf("child: %s: %v", out, err)
	}
	return r
}

func errnoOf(err error) int {
	if err == nil {
		return 0
	}
	var e syscall.Errno
	if errors.As(err, &e) {
		return int(e)
	}
	return -1
}

// The child of asNobodyPerm (runs only with PERM_OWNER_HELPER set to "op path perm umask").
func TestPermOwnerHelper(t *testing.T) {
	arg := os.Getenv("PERM_OWNER_HELPER")
	if arg == "" {
		t.Skip("helper")
	}
	f := strings.Fields(arg)
	perm, _ := strconv.ParseUint(f[2], 8, 32)
	umask, _ := strconv.ParseUint(f[3], 8, 32)
	syscall.Umask(int(umask))
	path := f[1]
	r := permOwnerRes{create: -2, write: -2, reopen: -2, list: -2, inner: -2, walk: -2}
	switch f[0] {
	case "file":
		g, err := os.OpenFile(path, os.O_RDWR|os.O_CREATE|os.O_EXCL, os.FileMode(perm))
		r.create = errnoOf(err)
		if err == nil {
			_, err = g.Write([]byte("x"))
			r.write = errnoOf(err)
			g.Close()
			g, err = os.OpenFile(path, os.O_RDWR, 0)
			r.reopen = errnoOf(err)
			if err == nil {
				g.Close()
			}
		}
	case "dir":
		err := os.Mkdir(path, os.FileMode(perm))
		r.create = errnoOf(err)
		if err == nil {
			g, err := os.OpenFile(path+"/f", os.O_RDWR|os.O_CREATE, 0o600)
			r.inner = errnoOf(err)
			if err == nil {
				g.Close()
			}
			d, err := os.Open(path)
			if err == nil {
				_, err = d.Readdirnames(-1)
				d.Close()
			}
			r.list = errnoOf(err)
			_, err = os.Lstat(path + "/absent")
			r.walk = errnoOf(err)
		}
	default:
		t.Fatalf("op %q", f[0])
	}
	var st syscall.Stat_t
	if err := syscall.Lstat(path, &st); err == nil {
		r.mode = st.Mode & 0o7777
	}
	fmt.Printf("HELPER-PERM %d %d %d %d %d %d %o\n", r.create, r.write, r.reopen, r.list, r.inner, r.walk, r.mode)
}

const eacces = int(syscall.EACCES)
const enoent = int(syscall.ENOENT)

// A file nobody creates with a perm lacking owner read or write: the creating fd writes, a
// reopen for reading and writing is refused (EACCES). Perms granting owner rw: the reopen works.
func TestPermOwnerFile(t *testing.T) {
	if os.Getuid() != 0 {
		t.Skip("needs root")
	}
	d := permDir(t, 0o777)
	for i, c := range []struct {
		perm   uint32
		reopen int
	}{{0, eacces}, {0o400, eacces}, {0o200, eacces}, {0o600, 0}, {0o644, 0}, {0o666, 0}} {
		p := fmt.Sprintf("%s/f%d", d, i)
		r := asNobodyPerm(t, "file", p, c.perm, 0o022)
		t.Logf("perm %#o umask 022: create %d write %d reopen O_RDWR %d (mode %#o)", c.perm, r.create, r.write, r.reopen, r.mode)
		if r.create != 0 || r.write != 0 || r.reopen != c.reopen {
			t.Errorf("perm %#o: create %d write %d reopen %d, want 0 0 %d", c.perm, r.create, r.write, r.reopen, c.reopen)
		}
	}
}

// A directory nobody makes with a mode lacking owner read, write or search: listing it (no
// read), creating in it (no write or no search) or walking below it (no search) is refused.
func TestPermOwnerDir(t *testing.T) {
	if os.Getuid() != 0 {
		t.Skip("needs root")
	}
	d := permDir(t, 0o777)
	for i, c := range []struct {
		perm              uint32
		list, inner, walk int
	}{
		{0o600, 0, eacces, eacces}, // no search: list works (read), create and walk refused
		{0o500, 0, eacces, enoent}, // no write
		{0o300, eacces, 0, enoent}, // no read
		{0o700, 0, 0, enoent},      // all granted: the walk finds the absent name absent
	} {
		p := fmt.Sprintf("%s/d%d", d, i)
		r := asNobodyPerm(t, "dir", p, c.perm, 0o022)
		t.Logf("mode %#o umask 022: mkdir %d list %d create-in %d walk-below %d (mode %#o)", c.perm, r.create, r.list, r.inner, r.walk, r.mode)
		if r.create != 0 || r.list != c.list || r.inner != c.inner || r.walk != c.walk {
			t.Errorf("mode %#o: mkdir %d list %d create-in %d walk %d, want 0 %d %d %d", c.perm, r.create, r.list, r.inner, r.walk, c.list, c.inner, c.walk)
		}
	}
}

// The umask (C's environment: no owner bits): a 0o600 file or 0o700 directory made under umask
// 0o200 lacks owner write (reopen O_RDWR, create in it: EACCES); under 0o022, 0o002, 0o077 they work.
func TestPermOwnerUmask(t *testing.T) {
	if os.Getuid() != 0 {
		t.Skip("needs root")
	}
	d := permDir(t, 0o777)
	for i, c := range []struct {
		umask uint32
		want  int
	}{{0o200, eacces}, {0o022, 0}, {0o002, 0}, {0o077, 0}} {
		p := fmt.Sprintf("%s/u%d", d, i)
		r := asNobodyPerm(t, "file", p, 0o600, c.umask)
		t.Logf("file perm 0600 umask %#o: create %d write %d reopen O_RDWR %d (mode %#o)", c.umask, r.create, r.write, r.reopen, r.mode)
		if r.create != 0 || r.write != 0 || r.reopen != c.want {
			t.Errorf("umask %#o: file create %d write %d reopen %d, want 0 0 %d", c.umask, r.create, r.write, r.reopen, c.want)
		}
		q := fmt.Sprintf("%s/v%d", d, i)
		s := asNobodyPerm(t, "dir", q, 0o700, c.umask)
		t.Logf("dir mode 0700 umask %#o: mkdir %d create-in %d (mode %#o)", c.umask, s.create, s.inner, s.mode)
		if s.create != 0 || s.inner != c.want {
			t.Errorf("umask %#o: dir mkdir %d create-in %d, want 0 %d", c.umask, s.create, s.inner, c.want)
		}
	}
}

// posixACL is a minimal POSIX ACL xattr value (version 2, the kernel's posix_acl_xattr format):
// user::u group::g other::o, the three base entries (ACL_UNDEFINED_ID as their id).
func posixACL(u, g, o uint16) []byte {
	b := make([]byte, 4+3*8)
	binary.LittleEndian.PutUint32(b, 2)
	for i, e := range [][2]uint16{{0x01, u}, {0x04, g}, {0x20, o}} { // ACL_USER_OBJ, ACL_GROUP_OBJ, ACL_OTHER
		binary.LittleEndian.PutUint16(b[4+8*i:], e[0])
		binary.LittleEndian.PutUint16(b[6+8*i:], e[1])
		binary.LittleEndian.PutUint32(b[8+8*i:], 0xffffffff)
	}
	return b
}

// A default ACL (C's environment: none on a covered directory whose user:: entry lacks rwx): under a
// parent whose default ACL has user::r-x, the kernel ignores the umask and masks the mode with the
// ACL, so a 0o600 file nobody creates is 0o400 (reopen O_RDWR: EACCES) and a 0o700 directory is
// 0o500 (create in it: EACCES), modes the models allow. With user::rwx, or no default ACL, both
// work. The ACL is set as root with setxattr(system.posix_acl_default), as setfacl -d does.
func TestPermOwnerDefaultACL(t *testing.T) {
	if os.Getuid() != 0 {
		t.Skip("needs root")
	}
	d := permDir(t, 0o777)
	for i, c := range []struct {
		name              string
		acl               []byte // nil: no default ACL
		want              int
		fileMode, dirMode uint32
	}{
		{"default ACL user::r-x group::rwx other::rwx", posixACL(5, 7, 7), eacces, 0o400, 0o500},
		{"default ACL user::rwx group::rwx other::rwx", posixACL(7, 7, 7), 0, 0o600, 0o700},
		{"no default ACL", nil, 0, 0o600, 0o700},
	} {
		parent := fmt.Sprintf("%s/a%d", d, i)
		if err := os.Mkdir(parent, 0o700); err != nil {
			t.Fatal(err)
		}
		if err := os.Chmod(parent, 0o777); err != nil {
			t.Fatal(err)
		}
		if c.acl != nil {
			if err := syscall.Setxattr(parent, "system.posix_acl_default", c.acl, 0); err != nil {
				t.Fatalf("setxattr system.posix_acl_default on %s: %v", parent, err)
			}
		}
		r := asNobodyPerm(t, "file", parent+"/f", 0o600, 0o022)
		t.Logf("%s: file perm 0600 umask 022: create %d write %d reopen O_RDWR %d (mode %#o)", c.name, r.create, r.write, r.reopen, r.mode)
		if r.create != 0 || r.write != 0 || r.reopen != c.want || r.mode != c.fileMode {
			t.Errorf("%s: file create %d write %d reopen %d mode %#o, want 0 0 %d %#o", c.name, r.create, r.write, r.reopen, r.mode, c.want, c.fileMode)
		}
		s := asNobodyPerm(t, "dir", parent+"/d", 0o700, 0o022)
		t.Logf("%s: dir mode 0700 umask 022: mkdir %d create-in %d (mode %#o)", c.name, s.create, s.inner, s.mode)
		if s.create != 0 || s.inner != c.want || s.mode != c.dirMode {
			t.Errorf("%s: dir mkdir %d create-in %d mode %#o, want 0 %d %#o", c.name, s.create, s.inner, s.mode, c.want, c.dirMode)
		}
	}
}

// The control: root (CAP_DAC_OVERRIDE) reopens O_RDWR a file it created with perm 0, which is why
// the earlier measurements, all as root, did not see the denial.
func TestPermOwnerRoot(t *testing.T) {
	if os.Getuid() != 0 {
		t.Skip("needs root")
	}
	d := extDir(t)
	p := d + "/f0"
	f, err := os.OpenFile(p, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0)
	if err != nil {
		t.Fatal(err)
	}
	f.Close()
	g, err := os.OpenFile(p, os.O_RDWR, 0)
	t.Logf("root: perm 0 file reopened O_RDWR: %v", err)
	if err != nil {
		t.Fatalf("root reopen: %v, want success", err)
	}
	g.Close()
}
