package wal_test

import (
	"os"
	"path/filepath"
	"testing"

	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/etcd/server/v3/storage/wal/walpb"
	"go.etcd.io/raft/v3/raftpb"
	"go.uber.org/zap"
)

func u(x uint64) *uint64 { return &x }

func mk(t *testing.T) string {
	dir := filepath.Join(t.TempDir(), "wal")
	lg := zap.NewNop()
	w, err := wal.Create(lg, dir, []byte("md"))
	if err != nil {
		t.Fatal(err)
	}
	ents := []*raftpb.Entry{{Term: u(1), Index: u(1)}, {Term: u(1), Index: u(2)}}
	if err := w.Save(&raftpb.HardState{Term: u(1), Commit: u(2)}, ents); err != nil {
		t.Fatal(err)
	}
	w.Close()
	return dir
}

func read(t *testing.T, dir string) (int, error) {
	lg := zap.NewNop()
	w, err := wal.Open(lg, dir, &walpb.Snapshot{Index: u(0), Term: u(0)})
	if err != nil {
		return -1, err
	}
	defer w.Close()
	_, _, ents, err := w.ReadAll()
	return len(ents), err
}

func ls(t *testing.T, dir string) []string {
	es, _ := os.ReadDir(dir)
	var n []string
	for _, e := range es {
		n = append(n, e.Name())
	}
	return n
}

// Extra entries Go ignores: a cut's leftover tmp, Repair's .broken, a .wal name that does not parse.
func TestIgnored(t *testing.T) {
	dir := mk(t)
	for _, n := range []string{"0.tmp", "0000000000000000-0000000000000000.wal.broken", "foo.wal"} {
		os.WriteFile(filepath.Join(dir, n), []byte("junk"), 0o600)
	}
	n, err := read(t, dir)
	t.Logf("names=%v ents=%d err=%v", ls(t, dir), n, err)
}

// A short-hex name Sscanf accepts ("%016x" is a maximum width): seq 1, index 3, a second segment.
func TestShortHex(t *testing.T) {
	dir := mk(t)
	os.WriteFile(filepath.Join(dir, "1-3.wal"), []byte{}, 0o600)
	n, err := read(t, dir)
	t.Logf("names=%v ents=%d err=%v", ls(t, dir), n, err)
}

// A gap in the sequence numbers.
func TestGap(t *testing.T) {
	dir := mk(t)
	os.WriteFile(filepath.Join(dir, "0000000000000002-0000000000000003.wal"), []byte{}, 0o600)
	n, err := read(t, dir)
	t.Logf("names=%v ents=%d err=%v", ls(t, dir), n, err)
}

// A directory under a parsing .wal name.
func TestDirEntry(t *testing.T) {
	dir := mk(t)
	os.Mkdir(filepath.Join(dir, "0000000000000001-0000000000000003.wal"), 0o700)
	n, err := read(t, dir)
	t.Logf("names=%v ents=%d err=%v", ls(t, dir), n, err)
}
