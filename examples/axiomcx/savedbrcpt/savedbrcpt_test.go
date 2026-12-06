package savedbrcpt

import (
	"encoding/binary"
	"hash/fnv"
	"os"
	"path/filepath"
	"testing"

	bolt "go.etcd.io/bbolt"
)

// bigTxidImage makes a bbolt database holding one key, then sets its two metas' txids to 2^61
// (meta 0, the current one: txid even at slot 0) and 2^61-1 (meta 1) (checksums recomputed): a
// valid image (also in the Lean model's `CommitSt.metaOk`) whose txid no 2^60-step run reaches.
func bigTxidImage(t *testing.T) []byte {
	p := filepath.Join(t.TempDir(), "db")
	db, err := bolt.Open(p, 0600, nil)
	if err != nil {
		t.Fatal(err)
	}
	if err := db.Update(func(tx *bolt.Tx) error {
		b, err := tx.CreateBucketIfNotExists([]byte("key"))
		if err != nil {
			return err
		}
		return b.Put([]byte("k"), []byte("v"))
	}); err != nil {
		t.Fatal(err)
	}
	db.Close()
	bs, err := os.ReadFile(p)
	if err != nil {
		t.Fatal(err)
	}
	for m := 0; m < 2; m++ {
		off := m*pageSize + 16
		binary.LittleEndian.PutUint64(bs[off+48:], uint64(1)<<61-uint64(m)) // meta 0 the newer (even txid at slot 0, as the Update wrote txid 2)
		h := fnv.New64a()
		h.Write(bs[off : off+56])
		binary.LittleEndian.PutUint64(bs[off+56:], h.Sum64())
	}
	// bbolt itself opens it and reports the txid.
	if err := os.WriteFile(p, bs, 0600); err != nil {
		t.Fatal(err)
	}
	db, err = bolt.Open(p, 0600, nil)
	if err != nil {
		t.Fatalf("bbolt refuses the image: %v", err)
	}
	tx, err := db.Begin(false)
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("bbolt opens the image: tx.ID() = %d (2^61 = %d), key k = %q", tx.ID(), uint64(1)<<61,
		tx.Bucket([]byte("key")).Get([]byte("k")))
	tx.Rollback()
	db.Close()
	return bs
}

func TestSaveDBFromBigTxid(t *testing.T) {
	img := bigTxidImage(t)
	dir := filepath.Join(t.TempDir(), "member", "snap")
	if err := os.MkdirAll(dir, 0700); err != nil {
		t.Fatal(err)
	}
	defer func() {
		r := recover()
		if r == nil {
			t.Fatal("no panic")
		}
		t.Logf("panic: %v", r)
	}()
	Run(dir, img)
}
