package etcdapi

import (
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"

	bolt "go.etcd.io/bbolt"
)

// R2: dir/db fits, dir/db.tmp does not: defrag must answer codeErr, not panic.
func TestH37LongPath(t *testing.T) {
	base := t.TempDir()
	dir := base
	for len(dir) < 4096-5-260 {
		dir = filepath.Join(dir, strings.Repeat("x", 250))
	}
	pad := 4096 - 5 - len(dir) - 1 // len(dir/db) = len(dir)+3 ; want len(dir)+3 <= 4095 < len(dir)+7
	dir = filepath.Join(dir, strings.Repeat("y", pad))
	if err := os.MkdirAll(dir, 0o700); err != nil {
		t.Fatal(err)
	}
	t.Logf("len(dir/db)=%d len(dir/db.tmp)=%d", len(dir)+3, len(dir)+7)
	db, err := bolt.Open(dir+"/db", 0o600, etcdOptions())
	if err != nil {
		t.Fatalf("open db: %v", err)
	}
	s := &server{dir: dir, db: db}
	db.Update(func(tx *bolt.Tx) error { b, _ := tx.CreateBucketIfNotExists([]byte("a")); return b.Put([]byte("k"), []byte("v")) })
	code := s.defrag(1)
	t.Logf("defrag code=%d (codeErr=%d)", code, codeErr)
	if code != codeErr {
		t.Fatalf("expected codeErr")
	}
	s.db.View(func(tx *bolt.Tx) error {
		if string(tx.Bucket([]byte("a")).Get([]byte("k"))) != "v" {
			t.Fatal("data changed")
		}
		return nil
	})
}

// db.tmp a non-empty directory: Remove fails, Open fails, codeErr.
func TestH37TmpDir(t *testing.T) {
	dir := t.TempDir()
	os.MkdirAll(dir+"/db.tmp/sub", 0o700)
	db, _ := bolt.Open(dir+"/db", 0o600, etcdOptions())
	s := &server{dir: dir, db: db}
	if c := s.defrag(0); c != codeErr {
		t.Fatalf("code %d", c)
	}
}

// defrag concurrent with readers under s.mu.RLock, as serve does.
func TestH37Concurrent(t *testing.T) {
	dir := t.TempDir()
	db, _ := bolt.Open(dir+"/db", 0o600, etcdOptions())
	s := &server{dir: dir, db: db}
	s.db.Update(func(tx *bolt.Tx) error {
		for _, n := range []string{"a", "b", "c"} {
			b, _ := tx.CreateBucketIfNotExists([]byte(n))
			for _, k := range []string{"a", "b", "c", "d", "ab"} {
				b.Put([]byte(k), []byte(n+k))
			}
		}
		return nil
	})
	tx0, _ := s.db.Begin(false)
	want := hashRead(tx0)
	rollback(tx0)
	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func(g int) {
			defer wg.Done()
			for i := 0; i < 200; i++ {
				if g == 0 {
					if s.defrag(uint64(i%5)) != codeOK {
						t.Error("defrag failed")
					}
					continue
				}
				s.mu.RLock()
				code, rs := s.view([]Op{{Kind: opHash}})
				if code != codeOK || len(rs[0].Dump) != len(want) {
					t.Error("view")
				}
				code, rs = s.shared([]Op{{Kind: opHash}, {Kind: opSnapshot}})
				if code != codeOK || rs[1].Code != 0 && rs[1].Code != codeErr {
					t.Error("shared")
				}
				s.mu.RUnlock()
			}
		}(g)
	}
	wg.Wait()
}
