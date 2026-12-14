//go:build linux

// Independent review of the O_EXCL rule of GooseLang/Ext/Fs/Impl.lean's Open
// (notes/axiom-review/fs-open-excl.md): the cases meta_open_excl_test.go does
// not measure.
package oexclreview

import (
	"errors"
	"os"
	"os/signal"
	"sync"
	"sync/atomic"
	"syscall"
	"testing"
)

func dir(t *testing.T) string {
	t.Helper()
	base := os.Getenv("SEMANTICS_STOCK_EXT4_DIR")
	if base == "" {
		base = "."
	}
	d, err := os.MkdirTemp(base, "oexcl-")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { os.RemoveAll(d) })
	return d
}

func ino(t *testing.T, p string) uint64 {
	t.Helper()
	var st syscall.Stat_t
	if err := syscall.Lstat(p, &st); err != nil {
		t.Fatal(err)
	}
	return st.Ino
}

// Every access mode, with and without O_CLOEXEC (raw open(2), no Go retry):
// an absent name is created and opened with that access mode; an existing
// file fails with EEXIST, unchanged.
func TestAccessModes(t *testing.T) {
	d := dir(t)
	for _, acc := range []int{syscall.O_RDONLY, syscall.O_WRONLY, syscall.O_RDWR} {
		for _, cl := range []int{0, syscall.O_CLOEXEC} {
			p := d + "/f"
			fl := acc | cl | syscall.O_CREAT | syscall.O_EXCL
			fd, err := syscall.Open(p, fl, 0o600)
			if err != nil {
				t.Fatalf("flags %#x absent: %v", fl, err)
			}
			got, _, e := syscall.Syscall(syscall.SYS_FCNTL, uintptr(fd), syscall.F_GETFL, 0)
			if e != 0 || int(got)&syscall.O_ACCMODE != acc {
				t.Fatalf("flags %#x: F_GETFL %#x %v", fl, got, e)
			}
			i0 := ino(t, p)
			syscall.Write(fd, []byte("x")) // may fail on O_RDONLY
			syscall.Close(fd)
			_, err = syscall.Open(p, fl, 0o600)
			if err != syscall.EEXIST {
				t.Fatalf("flags %#x existing: %v, want EEXIST", fl, err)
			}
			if ino(t, p) != i0 {
				t.Fatalf("flags %#x: inode changed", fl)
			}
			t.Logf("flags %#x: absent created (access mode %d), existing EEXIST", fl, acc)
			os.Remove(p)
		}
	}
}

// A parent that does not resolve: ENOENT (absent parent), ENOTDIR (parent a
// file); nothing created.
func TestParentMissing(t *testing.T) {
	d := dir(t)
	_, err := os.OpenFile(d+"/nodir/f", os.O_RDWR|os.O_CREATE|os.O_EXCL, 0o600)
	if !errors.Is(err, syscall.ENOENT) {
		t.Fatalf("absent parent: %v", err)
	}
	t.Logf("absent parent: %v", err)
	os.WriteFile(d+"/file", nil, 0o600)
	_, err = os.OpenFile(d+"/file/f", os.O_RDWR|os.O_CREATE|os.O_EXCL, 0o600)
	if !errors.Is(err, syscall.ENOTDIR) {
		t.Fatalf("file parent: %v", err)
	}
	t.Logf("file parent: %v", err)
	ents, _ := os.ReadDir(d)
	if len(ents) != 1 {
		t.Fatalf("entries: %d", len(ents))
	}
}

// Many racers: exactly one success per round.
func TestRaceMany(t *testing.T) {
	d := dir(t)
	const G, rounds = 8, 500
	for r := 0; r < rounds; r++ {
		p := d + "/snap"
		var n atomic.Int32
		var wg sync.WaitGroup
		for g := 0; g < G; g++ {
			wg.Add(1)
			go func() {
				defer wg.Done()
				f, err := os.OpenFile(p, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0o600)
				if err == nil {
					n.Add(1)
					f.Close()
				} else if !errors.Is(err, os.ErrExist) {
					t.Errorf("round %d: %v", r, err)
				}
			}()
		}
		wg.Wait()
		if n.Load() != 1 {
			t.Fatalf("round %d: %d successes", r, n.Load())
		}
		os.Remove(p)
	}
	t.Logf("%d rounds of %d racers: exactly one success each", rounds, G)
}

// O_EXCL create racing rename(src, name) and unlink(name): the outcomes are
// those of some order of the two atomic steps.
func TestRaceRenameUnlink(t *testing.T) {
	d := dir(t)
	p := d + "/snap"
	var createdFirst, renamedFirst, unlinkedFirst, existed int
	for r := 0; r < 2000; r++ {
		// rename onto the name
		src := d + "/src"
		os.WriteFile(src, []byte("src"), 0o600)
		srcIno := ino(t, src)
		var f *os.File
		var ferr, rerr error
		var wg sync.WaitGroup
		wg.Add(2)
		go func() { defer wg.Done(); f, ferr = os.OpenFile(p, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0o600) }()
		go func() { defer wg.Done(); rerr = os.Rename(src, p) }()
		wg.Wait()
		if rerr != nil {
			t.Fatalf("rename: %v", rerr)
		}
		if ino(t, p) != srcIno {
			t.Fatalf("round %d: name does not hold the renamed file", r)
		}
		if ferr == nil {
			createdFirst++
			var st syscall.Stat_t
			syscall.Fstat(int(f.Fd()), &st)
			if st.Ino == srcIno || st.Nlink != 0 {
				t.Fatalf("round %d: created file ino %d nlink %d", r, st.Ino, st.Nlink)
			}
			f.Close()
		} else if errors.Is(ferr, os.ErrExist) {
			renamedFirst++
		} else {
			t.Fatalf("round %d: %v", r, ferr)
		}
		os.Remove(p)
		// unlink of an existing name
		os.WriteFile(p, []byte("old"), 0o600)
		var uerr error
		wg.Add(2)
		go func() { defer wg.Done(); f, ferr = os.OpenFile(p, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0o600) }()
		go func() { defer wg.Done(); uerr = os.Remove(p) }()
		wg.Wait()
		if ferr == nil {
			// created after the unlink, or the unlink removed the created file?
			// unlink first then create: name holds the new file, uerr == nil.
			unlinkedFirst++
			if uerr != nil {
				t.Fatalf("round %d: create succeeded while the old file was there: unlink %v", r, uerr)
			}
			f.Close()
		} else if errors.Is(ferr, os.ErrExist) {
			existed++
			if uerr != nil {
				t.Fatalf("round %d: unlink %v", r, uerr)
			}
		} else {
			t.Fatalf("round %d: %v", r, ferr)
		}
		os.Remove(p)
	}
	t.Logf("rename race: create first %d, rename first %d; unlink race: unlink first %d, create EEXIST %d",
		createdFirst, renamedFirst, unlinkedFirst, existed)
}

// Signals delivered to the process during O_CREAT|O_EXCL opens (raw open(2),
// no retry): EINTR is never observed on the stock-ext4 configuration (Go installs its handlers with
// SA_RESTART; ext4's open does not sleep interruptibly).
func TestSignalsNoEintr(t *testing.T) {
	d := dir(t)
	c := make(chan os.Signal, 1024)
	signal.Notify(c, syscall.SIGUSR1)
	defer signal.Stop(c)
	stop := make(chan struct{})
	go func() {
		for {
			select {
			case <-stop:
				return
			default:
				syscall.Kill(os.Getpid(), syscall.SIGUSR1)
			}
		}
	}()
	go func() {
		for {
			select {
			case <-stop:
				return
			case <-c:
			}
		}
	}()
	eintr := 0
	for i := 0; i < 20000; i++ {
		p := d + "/s"
		fd, err := syscall.Open(p, syscall.O_RDWR|syscall.O_CREAT|syscall.O_EXCL|syscall.O_CLOEXEC, 0o600)
		if err == syscall.EINTR {
			eintr++
			continue
		}
		if err != nil {
			t.Fatalf("open %d: %v", i, err)
		}
		syscall.Close(fd)
		syscall.Unlink(p)
	}
	close(stop)
	if eintr != 0 {
		t.Fatalf("EINTR %d times", eintr)
	}
	t.Logf("20000 opens under a SIGUSR1 storm: no EINTR")
}
