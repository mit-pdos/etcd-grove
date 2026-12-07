package etcdapi

import (
	"os"
	"sync"
	"testing"

	bolt "go.etcd.io/bbolt"
)

func h47Srv(t *testing.T) *server {
	dir := t.TempDir()
	db, err := bolt.Open(dir+"/db", 0o600, etcdOptions())
	if err != nil {
		t.Fatal(err)
	}
	return &server{dir: dir, db: db}
}

func h47Run(s *server, writable, commit bool, ops ...Op) (byte, []Result) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.oneShot(writable, commit, ops)
}

// Empty value: Found before and after defrag must agree (data unchanged).
func TestH47EmptyValue(t *testing.T) {
	s := h47Srv(t)
	h47Run(s, true, true, Op{Kind: opCreateBucket, Bucket: "a"}, Op{Kind: opPut, Bucket: "a", Key: "k", Val: ""})
	_, r0 := h47Run(s, false, false, Op{Kind: opGet, Bucket: "a", Key: "k"})
	if c := s.defrag(0); c != codeOK {
		t.Fatalf("defrag %d", c)
	}
	_, r1 := h47Run(s, false, false, Op{Kind: opGet, Bucket: "a", Key: "k"})
	t.Logf("before %+v after %+v", r0[0], r1[0])
	if r0[0].Found != r1[0].Found {
		t.Fatalf("Found changed across defrag")
	}
}

// Defrag racing snapshots run as serve runs them (RLock, view/shared with opSnapshot), and a
// leftover snap directory / db.tmp directory.
func TestH47SnapRace(t *testing.T) {
	s := h47Srv(t)
	os.Mkdir(s.dir+"/db.tmp", 0o700) // empty dir: Remove = rmdir
	h47Run(s, true, true, Op{Kind: opCreateBucket, Bucket: "a"}, Op{Kind: opPut, Bucket: "a", Key: "k", Val: "v"},
		Op{Kind: opCreateBucket, Bucket: "e"})
	var wg sync.WaitGroup
	errs := make(chan string, 100)
	for g := 0; g < 6; g++ {
		wg.Add(1)
		go func(g int) {
			defer wg.Done()
			for i := 0; i < 150; i++ {
				if g == 0 {
					if c := s.defrag(uint64(i % 3)); c != codeOK {
						errs <- "defrag not OK"
						return
					}
					continue
				}
				s.mu.RLock()
				var rs []Result
				if g%2 == 0 {
					_, rs = s.view([]Op{{Kind: opSnapshot}, {Kind: opHash}})
				} else {
					_, rs = s.shared([]Op{{Kind: opSnapshot}, {Kind: opSnapshot}, {Kind: opHash}})
				}
				s.mu.RUnlock()
				for _, r := range rs {
					if r.Code != codeOK || len(r.Dump) != 2 {
						errs <- "bad result"
						return
					}
				}
			}
		}(g)
	}
	wg.Wait()
	close(errs)
	for e := range errs {
		t.Fatal(e)
	}
	if _, err := os.Stat(s.dir + "/snap"); !os.IsNotExist(err) {
		t.Logf("snap left: %v", err)
	}
}
