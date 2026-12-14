//go:build linux

package semantics

// Measurements behind meta_open_excl.go: os.OpenFile with O_CREATE|O_EXCL
// onto each kind of name, racing, and O_EXCL's other uses; and, for
// Spec/os/RemoveAbsentS.lean, os.Remove of an absent name and of a directory.
// Run on the stock-ext4 configuration by run-models-on-stock-ext4.sh ($SEMANTICS_STOCK_EXT4_DIR).

import (
	"bytes"
	"errors"
	"os"
	"sync"
	"syscall"
	"testing"
)

const exclFlags = os.O_RDWR | os.O_CREATE | os.O_EXCL

func exclStat(t *testing.T, path string) syscall.Stat_t {
	t.Helper()
	var st syscall.Stat_t
	if err := syscall.Lstat(path, &st); err != nil {
		t.Fatal(err)
	}
	return st
}

// wantErrno checks that err is a *PathError of op with errno e.
func wantErrno(t *testing.T, what string, err error, e syscall.Errno) {
	t.Helper()
	var pe *os.PathError
	if !errors.As(err, &pe) || pe.Err != e {
		t.Fatalf("%s: %#v, want a *PathError with %v", what, err, e)
	}
	t.Logf("%s: %v", what, err)
}

// meta_open_excl.go: O_RDWR|O_CREATE|O_EXCL onto every kind of existing name
// fails with EEXIST and changes nothing; onto an absent name it creates.
func TestOpenExcl(t *testing.T) {
	d := extDir(t)
	if err := os.WriteFile(d+"/file", []byte("old"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.Mkdir(d+"/empty", 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.Mkdir(d+"/full", 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(d+"/full/x", []byte("x"), 0o600); err != nil {
		t.Fatal(err)
	}
	for _, l := range [][2]string{{"file", "lfile"}, {"empty", "ldir"}, {"missing", "ldangling"}} {
		if err := os.Symlink(l[0], d+"/"+l[1]); err != nil {
			t.Fatal(err)
		}
	}
	for _, n := range []string{"file", "empty", "full", "lfile", "ldir", "ldangling"} {
		p := d + "/" + n
		st0 := exclStat(t, p)
		f, err := os.OpenFile(p, exclFlags, 0o600)
		if f != nil {
			t.Fatalf("OpenFile(%s, O_RDWR|O_CREATE|O_EXCL) succeeded", n)
		}
		if !errors.Is(err, os.ErrExist) {
			t.Fatalf("OpenFile(%s): %v, want ErrExist", n, err)
		}
		wantErrno(t, "OpenFile("+n+", O_RDWR|O_CREATE|O_EXCL)", err, syscall.EEXIST)
		st1 := exclStat(t, p)
		if st1.Ino != st0.Ino || st1.Size != st0.Size || st1.Mode != st0.Mode || st1.Nlink != st0.Nlink {
			t.Fatalf("%s changed: %+v -> %+v", n, st0, st1)
		}
	}
	if got, _ := os.ReadFile(d + "/file"); !bytes.Equal(got, []byte("old")) {
		t.Fatalf("file's bytes after the failed opens: %q", got)
	}
	if _, err := os.Lstat(d + "/missing"); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("the dangling symlink's target was created: %v", err)
	}
	ents, _ := os.ReadDir(d)
	if len(ents) != 6 {
		t.Fatalf("entries after the failed opens: %d, want 6", len(ents))
	}
	// an absent name: created, empty, a regular file, opened read-write
	f, err := os.OpenFile(d+"/snap", exclFlags, 0o600)
	if err != nil {
		t.Fatalf("OpenFile(absent, O_RDWR|O_CREATE|O_EXCL): %v", err)
	}
	if _, err := f.Write([]byte("new")); err != nil {
		t.Fatal(err)
	}
	b := make([]byte, 3)
	if _, err := f.ReadAt(b, 0); err != nil || string(b) != "new" {
		t.Fatalf("read back: %q %v", b, err)
	}
	f.Close()
	st := exclStat(t, d+"/snap")
	if st.Mode&syscall.S_IFMT != syscall.S_IFREG || st.Nlink != 1 {
		t.Fatalf("created: mode %o nlink %d", st.Mode, st.Nlink)
	}
	t.Logf("absent name: created a regular file, opened read-write")
}

// meta_open_excl.go: the check and the create are atomic: of two
// O_CREATE|O_EXCL opens of one absent name, exactly one succeeds.
func TestOpenExclRace(t *testing.T) {
	d := extDir(t)
	const rounds = 2000
	wins := [2]int{}
	for r := 0; r < rounds; r++ {
		p := d + "/snap"
		var errs [2]error
		var fs [2]*os.File
		var wg sync.WaitGroup
		for g := 0; g < 2; g++ {
			wg.Add(1)
			go func(g int) {
				defer wg.Done()
				fs[g], errs[g] = os.OpenFile(p, exclFlags, 0o600)
			}(g)
		}
		wg.Wait()
		n := 0
		for g := 0; g < 2; g++ {
			if errs[g] == nil {
				n++
				wins[g]++
				fs[g].Close()
			} else if !errors.Is(errs[g], os.ErrExist) {
				t.Fatalf("round %d: %v", r, errs[g])
			}
		}
		if n != 1 {
			t.Fatalf("round %d: %d successes", r, n)
		}
		if err := os.Remove(p); err != nil {
			t.Fatal(err)
		}
	}
	t.Logf("%d rounds: exactly one success each (first %d, second %d)", rounds, wins[0], wins[1])
}

// meta_open_excl.go: O_EXCL without O_CREAT is ignored for a regular file (the
// model leaves it stuck).
func TestOpenExclNoCreat(t *testing.T) {
	d := extDir(t)
	if err := os.WriteFile(d+"/file", []byte("old"), 0o600); err != nil {
		t.Fatal(err)
	}
	f, err := os.OpenFile(d+"/file", os.O_RDWR|os.O_EXCL, 0)
	if err != nil {
		t.Fatalf("O_RDWR|O_EXCL of an existing file: %v", err)
	}
	f.Close()
	t.Logf("O_RDWR|O_EXCL of an existing file: opened")
	_, err = os.OpenFile(d+"/absent", os.O_RDWR|os.O_EXCL, 0)
	wantErrno(t, "O_RDWR|O_EXCL of an absent name", err, syscall.ENOENT)
}

// meta_open_excl.go: O_CREAT|O_EXCL|O_TRUNC onto an existing file fails before
// any truncation.
func TestOpenExclTrunc(t *testing.T) {
	d := extDir(t)
	if err := os.WriteFile(d+"/file", []byte("old"), 0o600); err != nil {
		t.Fatal(err)
	}
	_, err := os.OpenFile(d+"/file", exclFlags|os.O_TRUNC, 0o600)
	wantErrno(t, "O_RDWR|O_CREATE|O_EXCL|O_TRUNC of an existing file", err, syscall.EEXIST)
	if got, _ := os.ReadFile(d + "/file"); !bytes.Equal(got, []byte("old")) {
		t.Fatalf("truncated: %q", got)
	}
}

// Spec/os/RemoveAbsentS.lean: os.Remove of an absent name fails with ENOENT;
// of an empty directory removes it; of a non-empty directory fails (ENOTEMPTY,
// rmdir's errno, which Go's Remove returns since unlink's is EISDIR), nothing
// changed.
func TestRemoveAbsentOrDir(t *testing.T) {
	d := extDir(t)
	err := os.Remove(d + "/absent")
	if !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("Remove(absent): %v", err)
	}
	wantErrno(t, "Remove(absent)", err, syscall.ENOENT)
	if err := os.Mkdir(d+"/empty", 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.Remove(d + "/empty"); err != nil {
		t.Fatalf("Remove(empty dir): %v", err)
	}
	if _, err := os.Lstat(d + "/empty"); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("empty dir still there: %v", err)
	}
	t.Logf("Remove(empty dir): removed")
	if err := os.Mkdir(d+"/full", 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(d+"/full/x", []byte("x"), 0o600); err != nil {
		t.Fatal(err)
	}
	err = os.Remove(d + "/full")
	wantErrno(t, "Remove(non-empty dir)", err, syscall.ENOTEMPTY)
	if got, _ := os.ReadFile(d + "/full/x"); string(got) != "x" {
		t.Fatalf("non-empty dir's file: %q", got)
	}
}
