// Package boltlongname holds the test of issues/bbolt-long-bucket-name-unreadable.md.
package boltlongname

import (
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	bolt "go.etcd.io/bbolt"
)

// CreateBucket checks only that a bucket name is not empty. A name whose leaf
// entry (the name and the 32-byte inline bucket header) cannot be addressed within
// 2 GiB of its page element is accepted and committed, and a later lookup of a
// bucket in that page panics. Either CreateBucket should refuse the name, or the
// committed bucket should be readable.
//
// Run one subtest at a time (-run 'TestLongBucketName/^one$', then /^two$): each
// needs a few GB of memory and of disk. The database is created in /dev/shm when
// it exists (BOLT_TEST_DIR overrides), and removed afterwards.
func TestLongBucketName(t *testing.T) {
	for _, tc := range []struct {
		name  string
		n     int // bytes per bucket name
		count int // number of such buckets created in one transaction
	}{
		// One name: its element header, name and 32-byte value span 2^31 bytes.
		{"one", 2147483600, 1},
		// Two names of about 1 GiB each on the root's leaf page.
		{"two", 1073741800, 2},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := filepath.Join(testDir(t), "db")
			db, err := bolt.Open(path, 0600, nil)
			if err != nil {
				t.Fatal(err)
			}
			defer db.Close()

			names := make([][]byte, tc.count)
			for i := range names {
				names[i] = bytes.Repeat([]byte("n"), tc.n)
				names[i][0] = byte('a' + i)
			}
			err = db.Update(func(tx *bolt.Tx) error {
				for _, name := range names {
					if _, err := tx.CreateBucket(name); err != nil {
						return err
					}
				}
				return nil
			})
			if err != nil {
				t.Logf("CreateBucket refused %d name(s) of %d bytes: %v", tc.count, tc.n, err)
				return
			}

			err = db.View(func(tx *bolt.Tx) (err error) {
				defer func() {
					if r := recover(); r != nil {
						err = fmt.Errorf("panic: %v\n%s", r, bboltFrames())
					}
				}()
				if tx.Bucket(names[0]) == nil {
					return fmt.Errorf("bucket not found")
				}
				return nil
			})
			if err != nil {
				t.Fatalf("%d bucket name(s) of %d bytes were created and committed, but looking one up failed: %v",
					tc.count, tc.n, err)
			}
		})
	}
}

// bboltFrames lists the panicking goroutine's bbolt frames, innermost first.
func bboltFrames() string {
	pcs := make([]uintptr, 64)
	frames := runtime.CallersFrames(pcs[:runtime.Callers(1, pcs)])
	var b strings.Builder
	for {
		f, more := frames.Next()
		if strings.HasPrefix(f.Function, "go.etcd.io/bbolt") {
			fmt.Fprintf(&b, "\t%s (%s:%d)\n", f.Function, filepath.Base(f.File), f.Line)
		}
		if !more {
			return b.String()
		}
	}
}

func testDir(t *testing.T) string {
	base := os.Getenv("BOLT_TEST_DIR")
	if base == "" {
		if fi, err := os.Stat("/dev/shm"); err == nil && fi.IsDir() {
			base = "/dev/shm"
		}
	}
	if base == "" {
		return t.TempDir()
	}
	dir, err := os.MkdirTemp(base, "boltlongname-")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { os.RemoveAll(dir) })
	return dir
}
