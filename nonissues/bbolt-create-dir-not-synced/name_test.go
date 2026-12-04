package boltname

// TestNewFileNameSurvivesPowerLoss: does a database file that bolt.Open created, and whose
// directory nobody synced, survive a power loss on ext4 with its defaults?
//
// Each trial makes a fresh directory (itself made durable: mkdir, then fsync of it and of its
// parent), and a child process (on the disk that loses power) does, by BOLTNAME_MODE:
//   - "commit" (default): bolt.Open(dir/db) with the default options (the file created, initialized
//     and fdatasync'ed), one Update (k = "v", fdatasync'ed), then reports "DONE";
//   - "open": bolt.Open only, then "DONE";
//   - "unsynced" (the control): a plain file created and written with no sync at all, then "DONE".
// At "DONE" this process cuts the disk's power (dm-flakey drops every write), kills the child,
// unmounts and remounts (journal replay), and looks for the file (and k).
//
// The directory is never synced after the file's creation: POSIX does not make the new name
// durable then; the question is what ext4 does (its fdatasync of a new inode commits the journal
// transaction that created it).

import (
	"bufio"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"syscall"
	"testing"
	"time"

	bolt "go.etcd.io/bbolt"
)

func syncDir(p string) error {
	d, err := os.Open(p)
	if err != nil {
		return err
	}
	defer d.Close()
	return d.Sync()
}

func TestChild(t *testing.T) {
	path := os.Getenv("BOLTNAME_CHILD")
	if path == "" {
		t.Skip("child process only")
	}
	out := os.NewFile(3, "reports")
	switch os.Getenv("BOLTNAME_MODE") {
	case "unsynced":
		if err := os.WriteFile(path, []byte("unsynced"), 0o600); err != nil {
			out.Write([]byte("ERR " + err.Error() + "\n"))
			return
		}
	default:
		db, err := bolt.Open(path, 0o600, nil)
		if err != nil {
			out.Write([]byte("ERR " + err.Error() + "\n"))
			return
		}
		if os.Getenv("BOLTNAME_MODE") != "open" {
			err = db.Update(func(tx *bolt.Tx) error {
				b, err := tx.CreateBucket([]byte("b"))
				if err != nil {
					return err
				}
				return b.Put([]byte("k"), []byte("v"))
			})
			if err != nil {
				out.Write([]byte("ERR " + err.Error() + "\n"))
				return
			}
		}
	}
	out.Write([]byte("DONE\n"))
	select {}
}

func TestNewFileNameSurvivesPowerLoss(t *testing.T) {
	trials := 20
	if n, err := strconv.Atoi(os.Getenv("BOLTNAME_TRIALS")); err == nil {
		trials = n
	}
	mode := os.Getenv("BOLTNAME_MODE")
	if mode == "" {
		mode = "commit"
	}
	d := newDisk(t, 0)
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	present, withData := 0, 0
	for trial := 0; trial < trials; trial++ {
		dir := filepath.Join(d.mnt, fmt.Sprintf("d%d", trial))
		if err := os.Mkdir(dir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := syncDir(dir); err != nil {
			t.Fatal(err)
		}
		if err := syncDir(d.mnt); err != nil {
			t.Fatal(err)
		}
		path := filepath.Join(dir, "db")
		pr, pw, err := os.Pipe()
		if err != nil {
			t.Fatal(err)
		}
		cmd := exec.Command(exe, "-test.run=^TestChild$")
		cmd.Env = append(os.Environ(), "BOLTNAME_CHILD="+path, "BOLTNAME_MODE="+mode)
		cmd.ExtraFiles = []*os.File{pw}
		cmd.Stdout, cmd.Stderr = os.Stderr, os.Stderr
		if err := cmd.Start(); err != nil {
			t.Fatal(err)
		}
		pw.Close()
		line := make(chan string, 1)
		go func() {
			sc := bufio.NewScanner(pr)
			if sc.Scan() {
				line <- sc.Text()
			}
			close(line)
		}()
		select {
		case l := <-line:
			if l != "DONE" {
				cmd.Process.Kill()
				t.Fatalf("trial %d: child: %q", trial, l)
			}
		case <-time.After(30 * time.Second):
			cmd.Process.Kill()
			t.Fatalf("trial %d: child never done", trial)
		}
		if err := d.cut(); err != nil {
			t.Fatal(err)
		}
		cmd.Process.Signal(syscall.SIGKILL)
		cmd.Wait()
		pr.Close()
		if err := d.restore(); err != nil {
			t.Fatal(err)
		}
		verdict := "file gone"
		if st, err := os.Stat(path); err == nil {
			present++
			verdict = fmt.Sprintf("file present (%d bytes)", st.Size())
			if mode == "commit" {
				db, err := bolt.Open(path, 0o600, nil)
				if err != nil {
					verdict += fmt.Sprintf(", does not open: %v", err)
				} else {
					var v string
					db.View(func(tx *bolt.Tx) error {
						if b := tx.Bucket([]byte("b")); b != nil {
							v = string(b.Get([]byte("k")))
						}
						return nil
					})
					db.Close()
					if v == "v" {
						withData++
						verdict += ", commit present"
					} else {
						verdict += ", COMMIT LOST"
					}
				}
			}
		}
		t.Logf("trial %d (%s): %s", trial, mode, verdict)
	}
	t.Logf("%d trials (%s): the file present after the power loss in %d, the commit in %d", trials, mode, present, withData)
	if mode != "unsynced" && present < trials {
		t.Fail()
	}
	if mode == "commit" && withData < trials {
		t.Fail()
	}
}
