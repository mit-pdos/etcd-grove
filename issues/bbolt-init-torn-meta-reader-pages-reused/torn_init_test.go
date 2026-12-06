package bolttxid0

import (
	"encoding/binary"
	"fmt"
	"os"
	"path/filepath"
	"testing"

	bolt "go.etcd.io/bbolt"
)

// TestTornInitReaderSnapshotOverwritten: after a power loss that tears the meta pages of a new
// database (meta page 0 whole, meta page 1 zero or its first half lost), Open succeeds, a read
// transaction started before any write sees later writers' data: its pages were freed and reused
// while it was open.
//
// The crash image: init's last write is the two meta pages in one write (8 KiB at 4 KiB pages; upstream
// bbolt: all four pages in one write), and a filesystem persists the file's 4 KiB blocks
// independently (ext4 makes no multi-block write atomic), so a power loss before the following
// fdatasync completes can persist meta page 0 and not meta page 1, or only part of it. The test
// builds that image directly: a database created by Open and closed (init's whole image), with meta
// page 1 overwritten.
func TestTornInitReaderSnapshotOverwritten(t *testing.T) {
	pageSize := os.Getpagesize()
	tears := []struct {
		name string
		tear func(meta1 []byte)
	}{
		{"meta1-zero", func(m []byte) { clear(m) }},
		{"meta1-first-half-lost", func(m []byte) { clear(m[:len(m)/2]) }},
	}
	opts := []struct {
		name string
		o    bolt.Options
	}{
		// etcd's backend (server/storage/backend: NoFreelistSync, the map free list, a large
		// initial mmap so that writers never remap under an open reader).
		{"etcd", bolt.Options{NoFreelistSync: true, FreelistType: bolt.FreelistMapType, InitialMmapSize: 1 << 24}},
		{"default", bolt.Options{InitialMmapSize: 1 << 24}},
	}
	for _, tc := range tears {
		for _, oc := range opts {
			t.Run(tc.name+"/"+oc.name, func(t *testing.T) {
				path := filepath.Join(t.TempDir(), "db")
				db, err := bolt.Open(path, 0600, &oc.o)
				if err != nil {
					t.Fatal(err)
				}
				if err := db.Close(); err != nil {
					t.Fatal(err)
				}
				img, err := os.ReadFile(path)
				if err != nil {
					t.Fatal(err)
				}
				if len(img) != 4*pageSize {
					t.Fatalf("new database is %d bytes, want init's 4 pages", len(img))
				}
				// The root page of the database's (empty) top-level bucket, as meta page 0 names it:
				// the page the reader below reads its snapshot from.
				root := int(binary.LittleEndian.Uint64(img[32:40]))
				rootImage := append([]byte(nil), img[root*pageSize:(root+1)*pageSize]...)
				tc.tear(img[pageSize : 2*pageSize])
				if err := os.WriteFile(path, img, 0600); err != nil {
					t.Fatal(err)
				}

				o := oc.o
				db, err = bolt.Open(path, 0600, &o)
				if err != nil {
					// Refusing the file would be another bug (issues/bbolt-init-not-crash-safe.md).
					t.Fatalf("Open after a torn init: %v", err)
				}
				defer db.Close()

				reader, err := db.Begin(false)
				if err != nil {
					t.Fatal(err)
				}
				defer reader.Rollback()
				t.Logf("reader's txid: %d", reader.ID())
				snapshot := func() string {
					var keys []string
					c := reader.Cursor()
					for k, _ := c.First(); k != nil; k, _ = c.Next() {
						if len(keys) == 100 {
							// The snapshot was empty; a reused page can also make the
							// cursor loop.
							keys = append(keys, "...")
							break
						}
						keys = append(keys, fmt.Sprintf("%q", k))
					}
					return fmt.Sprint(keys)
				}
				before := snapshot()

				for i := 0; i < 20; i++ {
					err := db.Update(func(tx *bolt.Tx) error {
						b, err := tx.CreateBucketIfNotExists([]byte(fmt.Sprintf("bucket%d", i)))
						if err != nil {
							return err
						}
						return b.Put([]byte("k"), []byte(fmt.Sprintf("v%d", i)))
					})
					if err != nil {
						t.Fatal(err)
					}
					// The reader's root page, read from the file (the reader reads the same
					// bytes through bbolt's mapping of the file).
					cur, err := os.ReadFile(path)
					if err != nil {
						t.Fatal(err)
					}
					if pg := cur[root*pageSize : (root+1)*pageSize]; string(pg) != string(rootImage) {
						if binary.LittleEndian.Uint16(pg[8:10]) == 0x02 { // a leaf: safe to list
							t.Errorf("the open read transaction now lists %s; its snapshot listed %s", snapshot(), before)
						}
						t.Fatalf("after %d commits, page %d, the root of the open read transaction's (txid %d) snapshot, was overwritten (page id %d, flags %#x, count %d): it was reused while the transaction reads it",
							i+1, root, reader.ID(), binary.LittleEndian.Uint64(pg[0:8]), binary.LittleEndian.Uint16(pg[8:10]), binary.LittleEndian.Uint16(pg[10:12]))
					}
					if got := snapshot(); got != before {
						t.Fatalf("after %d commits, the open read transaction (txid %d) lists %s, its snapshot listed %s: its pages were reused",
							i+1, reader.ID(), got, before)
					}
				}
			})
		}
	}
}
