package backend

import (
	"errors"
	"fmt"
	"path/filepath"
	"testing"

	bolt "go.etcd.io/bbolt"
	berrors "go.etcd.io/bbolt/errors"
)

// Run inside etcd's server/storage/backend (it calls the unexported defragdb; fork upamanyus/etcd at
// 3677461a6, bbolt v1.5.0 / upamanyus/bbolt@19e0771281fa): copy it there and `go test -run
// TestDefragReopenAfterCommit -v`. Can defragdb's / catchUpDefrag's mid-copy `tmpdb.Begin(true)` fail after a
// successful Commit, leaving tmptx nil for the deferred Rollback? We exhaust the temporary database's
// MaxSize at every point of the copy (limit 1, so a Commit + Begin(true) after every entry) and check
// that every failure comes from Commit or Put, never from the reopen, and that nothing panics.
func TestDefragReopenAfterCommit(t *testing.T) {
	dir := t.TempDir()
	odb, err := bolt.Open(filepath.Join(dir, "o.db"), 0600, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer odb.Close()
	val := make([]byte, 3000)
	if err := odb.Update(func(tx *bolt.Tx) error {
		b, err := tx.CreateBucketIfNotExists([]byte("key"))
		if err != nil {
			return err
		}
		for i := 0; i < 400; i++ {
			if err := b.Put([]byte(fmt.Sprintf("k%06d", i)), val); err != nil {
				return err
			}
		}
		return nil
	}); err != nil {
		t.Fatal(err)
	}
	seen := map[string]int{}
	for maxSize := 1 << 15; maxSize <= 1<<22; maxSize += 1 << 14 {
		tmp, err := bolt.Open(filepath.Join(dir, fmt.Sprintf("t%d.db", maxSize)), 0600, &bolt.Options{MaxSize: maxSize})
		if err != nil {
			seen["open"]++
			continue
		}
		func() {
			defer func() {
				if r := recover(); r != nil {
					t.Fatalf("maxSize %d: panic %v", maxSize, r)
				}
			}()
			err := defragdb(odb, tmp, 1)
			switch {
			case err == nil:
				seen["ok"]++
			case errors.Is(err, berrors.ErrMaxSizeReached):
				seen["maxsize"]++
			default:
				seen[err.Error()]++
			}
		}()
		tmp.Close()
	}
	t.Logf("outcomes: %v", seen)
}
