// Copy into server/storage/wal of the fork upamanyus/etcd at 8b012706e4ed (it uses the fork's
// torn_save_test.go helpers ent and hs) and run:
//
//	GOTOOLCHAIN=go1.27.3 go test ./storage/wal -run TestTornTypeRevivesDanglingSnapshot -v

package wal

import (
	"bytes"
	"errors"
	"io"
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/require"
	"go.uber.org/zap/zaptest"

	"go.etcd.io/etcd/server/v3/storage/wal/walpb"
	"go.etcd.io/raft/v3/raftpb"
)

// A received snapshot's record at j above the commit (SaveSnap, synced), then the Save of a hard
// state with commit j and entries, whose first entry frame's type byte reads back 0 after a power
// loss (every other byte as written). ValidSnapshotEntries keeps j (it reads past the type-0
// record to the state record); ReadAll at j fails with "unexpected block type 0", not
// ErrUnexpectedEOF (so bootstrap does not call Repair, and Fatals); Repair, if called, changes
// nothing; and nothing of the restart writes the WAL, so every later restart does the same.
func TestTornTypeRevivesDanglingSnapshot(t *testing.T) {
	for _, nents := range []int{1, 3} {
		lg := zaptest.NewLogger(t)
		dir := t.TempDir()
		w, err := Create(lg, dir, []byte("meta"))
		require.NoError(t, err)
		require.NoError(t, w.Save(hs(1, 1, 2), []*raftpb.Entry{ent(1, 1, "a"), ent(2, 1, "b")}))
		j := uint64(10)
		snap := &walpb.Snapshot{Index: new(j), Term: new(uint64(2)), ConfState: &raftpb.ConfState{Voters: []uint64{1}}}
		require.NoError(t, w.SaveSnapshot(snap))
		off0, err := w.tail().Seek(0, io.SeekCurrent)
		require.NoError(t, err)
		var ents []*raftpb.Entry
		for i := 0; i < nents; i++ {
			ents = append(ents, ent(j+1+uint64(i), 2, "x"))
		}
		require.NoError(t, w.Save(hs(2, 1, j), ents))
		require.NoError(t, w.Close())

		names, err := readWALNames(lg, dir)
		require.NoError(t, err)
		p := filepath.Join(dir, names[len(names)-1])
		data, err := os.ReadFile(p)
		require.NoError(t, err)
		require.Equal(t, byte(0x08), data[off0+8]) // the Type field's tag
		require.Equal(t, byte(EntryType), data[off0+9])
		data[off0+9] = 0 // the tear: the type byte reads back 0 (the preallocated zero under it)
		require.NoError(t, os.WriteFile(p, data, 0o600))

		for restart := 1; restart <= 3; restart++ {
			before, err := os.ReadFile(p)
			require.NoError(t, err)

			unsaved, err := Unsaved(lg, dir)
			require.NoError(t, err)
			require.False(t, unsaved) // the snapshot record at j != 0: bootstrap does not discard

			snaps, err := ValidSnapshotEntries(lg, dir)
			require.NoError(t, err)
			require.Equal(t, j, snaps[len(snaps)-1].GetIndex(), "ValidSnapshotEntries keeps j")

			w2, err := Open(lg, dir, snap)
			require.NoError(t, err)
			_, _, _, rerr := w2.ReadAll()
			require.ErrorContains(t, rerr, "unexpected block type 0")
			require.False(t, errors.Is(rerr, io.ErrUnexpectedEOF)) // openWALFromSnapshot: Fatal, no Repair
			require.NoError(t, w2.Close())

			require.True(t, Repair(lg, dir)) // io.EOF: it accepts the type-0 record
			w3, err := Open(lg, dir, snap)
			require.NoError(t, err)
			_, _, _, rerr = w3.ReadAll()
			require.ErrorContains(t, rerr, "unexpected block type 0")
			require.NoError(t, w3.Close())

			after, err := os.ReadFile(p)
			require.NoError(t, err)
			require.True(t, bytes.Equal(before, after), "the WAL is unchanged: the next restart reads the same")
		}
	}
}
