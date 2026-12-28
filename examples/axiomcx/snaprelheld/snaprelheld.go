// Package snaprelheld is a candidate counterexample to snap.Snapshotter.ReleaseSnapDBs.implOk: a release of
// an index whose file was taken from the snapshot directory and not renamed yet.
//
// The axiom asks for the removal fact `Rm j` of every index below the snapshot's. The directory's take
// (`snapDir_takeQ`) makes `Rm i` of the index it takes, and lets the taker keep it (its `Q`), so the taker can
// call ReleaseSnapDBs while it holds the file's claim. Go lists the directory and removes the file.
package snaprelheld

import (
	"bytes"
	"os"
	"path/filepath"

	"go.etcd.io/etcd/server/v3/etcdserver/api/snap"
	"go.etcd.io/raft/v3/raftpb"
	"go.uber.org/zap"
)

// Run saves `img` at index 5 of `dir`, releases the files below index 6, moves the file of index 5 onto
// `dir/db` as OpenSnapshotBackend does, and panics if the move fails.
func Run(dir string, img []byte) {
	ss := snap.New(zap.NewNop(), dir)
	if _, err := ss.SaveDBFrom(bytes.NewReader(img), 5); err != nil {
		return
	}
	i := uint64(6)
	ss.ReleaseSnapDBs(&raftpb.Snapshot{Metadata: &raftpb.SnapshotMetadata{Index: &i}})
	if err := os.Rename(filepath.Join(dir, "0000000000000005.snap.db"), filepath.Join(dir, "db")); err != nil {
		panic(err)
	}
}
