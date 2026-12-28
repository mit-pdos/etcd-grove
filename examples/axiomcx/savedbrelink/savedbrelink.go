// Package savedbrelink is a candidate counterexample to snap.Snapshotter.SaveDBFrom.implOk: a second
// save of an index whose file was taken from the snapshot directory puts a file at the path again.
//
// The directory's take (`snapDir_take`) hands out the claim on the file's name, and
// `storage.snapHeld_lend` gives half of it to the taker in the open. `OpenSnapshotBackend` renames the
// file onto the backend's path; its caller's share of the claim (`renStep`'s `s1`) then says that the
// name is absent, and nothing gives it back to the directory. The name is free on disk, so a second
// SaveDBFrom of the index links a new file there, while `SaveDBFrom.spec` tells the holder of the claim
// nothing: its docstring's ghost steps cover a link at an index not saved before, or a kept file.
package savedbrelink

import (
	"bytes"
	"os"
	"path/filepath"

	"go.etcd.io/etcd/server/v3/etcdserver/api/snap"
	"go.uber.org/zap"
)

// Run saves `img` at index 5 of `dir`, moves the file onto `dir/db` as OpenSnapshotBackend does, saves
// `img` at index 5 again, and panics if the index's path names a file.
func Run(dir string, img []byte) {
	ss := snap.New(zap.NewNop(), dir)
	if _, err := ss.SaveDBFrom(bytes.NewReader(img), 5); err != nil {
		return
	}
	p := filepath.Join(dir, "0000000000000005.snap.db")
	if err := os.Rename(p, filepath.Join(dir, "db")); err != nil {
		return
	}
	if _, err := ss.SaveDBFrom(bytes.NewReader(img), 5); err != nil {
		return
	}
	if _, err := os.Stat(p); err == nil {
		panic("the taken index's name is a file again")
	}
}
