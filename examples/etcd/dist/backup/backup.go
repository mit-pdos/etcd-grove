// Package backup checks a single voter's snapshot against its offline restore.
package backup

import (
	"context"
	"crypto/sha256"
	"io"
	"os"
	"time"

	bolt "go.etcd.io/bbolt"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/etcdutl/v3/snapshot"
	"go.etcd.io/etcd/server/v3/storage/schema"
	"go.uber.org/zap"
)

// Run needs a private directory containing only an empty subdirectory out.
// Run returns false if Save fails. Once Save succeeds, a failure to
// restore or compare the backup is a test failure, including local I/O
// errors. The checker assumes a working filesystem.
func Run(addr, dir string) bool {
	lg := zap.NewNop()
	m := snapshot.NewV3(lg)
	src := dir + "/db"
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	_, err := m.Save(ctx, clientv3.Config{Endpoints: []string{addr}, Logger: lg}, src)
	cancel()
	if err != nil {
		return false
	}
	if !copyImage(src, dir+"/before") {
		panic("cannot copy saved snapshot or strip its checksum")
	}
	before, ok := history(dir + "/before")
	if !ok {
		panic("cannot read saved snapshot")
	}
	const peer = "http://127.0.0.1:2381"
	err = m.Restore(snapshot.RestoreConfig{
		SnapshotPath: src, OutputDataDir: dir + "/out",
		Name: "copy", InitialClusterToken: "copy",
		PeerURLs: []string{peer}, InitialCluster: "copy=" + peer,
	})
	if err != nil {
		panic(err)
	}
	// Writable bbolt Open would create a missing database. Check the
	// private output path before letting history open it.
	dst := dir + "/out/member/snap/db"
	if _, err := os.Stat(dst); err != nil {
		panic(err)
	}
	after, ok := history(dst)
	if !ok {
		panic("cannot read restored database")
	}
	checkHistory(before, after)
	return true
}

// Leave the checksum on the original for Restore. Only the whole-page
// database image is opened by the checker.
func copyImage(src, dst string) bool {
	in, err := os.Open(src)
	if err != nil {
		return false
	}
	defer in.Close()
	out, err := os.OpenFile(dst, os.O_RDWR|os.O_CREATE, 0600)
	if err != nil {
		return false
	}
	// Read the actual file size. A fallback after a partial kernel copy
	// can make io.Copy report only the bytes transferred by the fallback.
	_, err = io.Copy(out, in)
	if err != nil {
		out.Close()
		return false
	}
	n, err := out.Seek(0, io.SeekEnd)
	if err != nil || n <= sha256.Size || n%512 != sha256.Size {
		out.Close()
		return false
	}
	err = out.Truncate(n - sha256.Size)
	closeErr := out.Close()
	return err == nil && closeErr == nil
}

// Membership and consistent index change on restore. Compare the ordered
// raw MVCC records, including revisions that no longer have a live key.
type record struct{ revision, value string }
type bucket struct {
	present bool
	rows    []record
}

func history(path string) (bucket, bool) {
	db, err := bolt.Open(path, 0600, &bolt.Options{NoFreelistSync: true})
	if err != nil {
		return bucket{}, false
	}
	defer db.Close()
	var result bucket
	err = db.View(func(tx *bolt.Tx) error {
		b := tx.Bucket(schema.Key.Name())
		if b == nil {
			return nil
		}
		result.present = true
		return b.ForEach(func(k, v []byte) error {
			if v == nil {
				panic("nested MVCC bucket")
			}
			result.rows = append(result.rows, record{string(k), string(v)})
			return nil
		})
	})
	return result, err == nil
}

func checkHistory(a, b bucket) {
	if a.present != b.present {
		panic("restore changed MVCC bucket presence")
	}
	before, after := a.rows, b.rows
	if len(before) != len(after) {
		panic("restore changed MVCC record count")
	}
	for i, r := range before {
		if r.revision != after[i].revision || r.value != after[i].value {
			panic("restore changed MVCC record")
		}
	}
}
