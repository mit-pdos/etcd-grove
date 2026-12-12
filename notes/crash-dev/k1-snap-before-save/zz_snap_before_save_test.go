// Copy into server/storage/wal at the etcd fork pin 8b012706e and run
// `GOWORK=off go test ./storage/wal/ -run TestSnapRecordBeforeFirstSave -v` in server/ (passes at the pin).
// Evidence for the ledger entry "option 4 amended (A)" (notes/specs-only/ledger.md, 2026-12-11).
//
package wal

import (
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"go.uber.org/zap/zaptest"

	"go.etcd.io/etcd/server/v3/storage/wal/walpb"
	"go.etcd.io/raft/v3/raftpb"
)

// raftNode saves a received snapshot's WAL record (storage.SaveSnap -> WAL.SaveSnapshot, which syncs)
// before Save(HardState, Entries) (server/etcdserver/raft.go:267-276). A crash between the two, on a
// member whose WAL has no Save yet, leaves the WAL [snap k], k > 0. (raftcrash K1 finding, not an etcd bug:
// Go restarts correctly; our K1 model reads this WAL as blank.)
func TestSnapRecordBeforeFirstSave(t *testing.T) {
	lg := zaptest.NewLogger(t)
	dir := filepath.Join(t.TempDir(), "wal")
	w, err := Create(lg, dir, []byte("meta"))
	require.NoError(t, err)
	cs := &raftpb.ConfState{Voters: []uint64{1, 2, 3}}
	require.NoError(t, w.SaveSnapshot(&walpb.Snapshot{Index: new(uint64(5)), Term: new(uint64(2)), ConfState: cs}))
	require.NoError(t, w.Close()) // the crash: SaveSnapshot synced, the Save never ran

	// bootstrap.go:89: Unsaved answers (false, nil), so bootstrap keeps the WAL (haveWAL = true)
	unsaved, err := Unsaved(lg, dir)
	require.NoError(t, err)
	assert.False(t, unsaved)

	// recoverSnapshot (bootstrap.go:527): the record at 5 is above the saved commit (0): not valid
	snaps, err := ValidSnapshotEntries(lg, dir)
	require.NoError(t, err)
	for _, s := range snaps {
		assert.Equal(t, uint64(0), s.GetIndex(), "only Create's index-0 record is valid")
	}

	// openWALFromSnapshot at the zero snapshot (no valid record above 0): Open then ReadAll succeed
	w2, err := Open(lg, dir, &walpb.Snapshot{Index: new(uint64(0)), Term: new(uint64(0))})
	require.NoError(t, err)
	defer w2.Close()
	md, st, ents, err := w2.ReadAll()
	require.NoError(t, err)
	assert.Equal(t, []byte("meta"), md)
	assert.True(t, st.GetTerm() == 0 && st.GetVote() == 0 && st.GetCommit() == 0, "empty hard state")
	assert.Empty(t, ents)
}
