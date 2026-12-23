package snapdbfilepath

// `snap.Snapshotter.DBFilePath` over its body (#102 item 12), checked on the real function at the pin: the path of
// an index's file when it is there; `ErrNoDBSnapshot` when it is not; `fileutil.ReadDir`'s `*fs.PathError` when the
// directory cannot be read; with and without a logger.

import (
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"testing"

	"go.etcd.io/etcd/server/v3/etcdserver/api/snap"
	"go.uber.org/zap"
)

func TestDBFilePath(t *testing.T) {
	for _, lg := range []*zap.Logger{nil, zap.NewNop()} {
		d := t.TempDir()
		s := snap.New(lg, d)
		if _, err := s.DBFilePath(3); err != snap.ErrNoDBSnapshot {
			t.Fatal(err)
		}
		for _, id := range []uint64{0, 3, 1<<64 - 1} {
			p := filepath.Join(d, fmt.Sprintf("%016x.snap.db", id))
			if err := os.WriteFile(p, nil, 0o600); err != nil {
				t.Fatal(err)
			}
			if got, err := s.DBFilePath(id); err != nil || got != p {
				t.Fatal(got, err)
			}
		}
		os.RemoveAll(d)
		_, err := s.DBFilePath(3)
		if _, ok := err.(*fs.PathError); !ok {
			t.Fatalf("%T %v", err, err)
		}
	}
}
