package wal

import (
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

// TestTornFirstSaveMidSector: a first Save torn mid-sector, byte by byte (some of its bytes
// on disk new, others still the preallocated segment's zeros, inside one 512-byte sector), as
// the per-byte crash rule of the Linux file extension (GooseLang/Ext/Fs/Impl.lean, CrashFile)
// admits. Reports what Unsaved returns, and what bootstrap's openWALFromSnapshot loop
// (bootstrap.go:829-862: Open, ReadAll, Repair once on ErrUnexpectedEOF, else Fatal) sees.
func TestTornFirstSaveMidSector(t *testing.T) {
	lg := zaptest.NewLogger(t)
	three := []*raftpb.Entry{ent(1, 1, "aaaaaaaa"), ent(2, 1, "bbbbbbbb"), ent(3, 1, "cccccccc")}
	type tear func(t *testing.T, b []byte, start, end int64)
	// zero one byte at offset off of the first Save's bytes [start, end)
	zeroAt := func(rel int64) tear {
		return func(t *testing.T, b []byte, start, end int64) {
			require.Less(t, start+rel, end)
			require.NotZero(t, b[start+rel])
			b[start+rel] = 0
		}
	}
	// new bytes up to start+rel, then zeros to end, but one new byte kept further on in the
	// same sector (a mix: neither a prefix nor whole sectors)
	prefixPlusOne := func(rel, keep int64) tear {
		return func(t *testing.T, b []byte, start, end int64) {
			saved := b[start+keep]
			for i := start + rel; i < end; i++ {
				b[i] = 0
			}
			b[start+keep] = saved
			require.Equal(t, (start+rel)/minSectorSize, (start+keep)/minSectorSize, "same sector")
		}
	}
	// whole-sector control: new bytes up to start+rel, zeros after (a byte prefix)
	prefix := func(rel int64) tear {
		return func(t *testing.T, b []byte, start, end int64) {
			for i := start + rel; i < end; i++ {
				b[i] = 0
			}
		}
	}
	for _, tc := range []struct {
		name string
		tear tear
	}{
		{"control: byte prefix (first record's data cut)", prefix(12)},
		{"one byte of the 2nd entry record's data zero", zeroAt(-1)}, // filled below
		{"one byte of the 3rd (last) entry record's data zero", zeroAt(-2)},
		{"prefix then zeros, one later byte of the sector new", prefixPlusOne(12, 40)},
		{"one byte of the 3rd entry's payload zero (parses, CRC fails)", zeroAt(-3)},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := filepath.Join(t.TempDir(), "wal")
			w, err := Create(lg, dir, []byte("meta"))
			require.NoError(t, err)
			start, err := w.tail().Seek(0, io.SeekCurrent)
			require.NoError(t, err)
			tornSave(t, w, three)
			end, err := w.tail().Seek(0, io.SeekCurrent)
			require.NoError(t, err)
			path := filepath.Join(dir, filepath.Base(w.tail().Name()))
			require.NoError(t, w.Close())
			t.Logf("first Save's entry records at [%d, %d) of %s (sector %d..%d)", start, end, filepath.Base(path),
				start/minSectorSize, (end-1)/minSectorSize)

			b, err := os.ReadFile(path)
			require.NoError(t, err)
			tr := tc.tear
			// the records are 3 equal frames: put the single-byte tears inside the 2nd/3rd's data
			rl := (end - start) / 3
			switch tc.name {
			case "one byte of the 2nd entry record's data zero":
				tr = zeroAt(rl + 12)
			case "one byte of the 3rd (last) entry record's data zero":
				tr = zeroAt(2*rl + 12)
			case "one byte of the 3rd entry's payload zero (parses, CRC fails)":
				// the last 'c' of the payload "cccccccc"
				i := int64(len(b[:end])) - 1
				for b[i] != 'c' {
					i--
				}
				tr = zeroAt(i - start)
			}
			tr(t, b, start, end)
			require.NoError(t, os.WriteFile(path, b, 0o600))

			unsaved, uerr := Unsaved(lg, dir)
			t.Logf("Unsaved = (%v, %v); CRC mismatch: %v", unsaved, uerr, errors.Is(uerr, ErrCRCMismatch))

			// bootstrapBackend(haveWAL = true)'s recoverSnapshot reads the WAL's snapshot records first
			snaps, verr := ValidSnapshotEntries(lg, dir)
			t.Logf("ValidSnapshotEntries = (%d snapshots, %v)", len(snaps), verr)

			// bootstrap's openWALFromSnapshot loop, Fatal reported instead of exiting
			repaired := false
			for {
				w, err := Open(lg, dir, &walpb.Snapshot{})
				require.NoError(t, err)
				_, st, ents, rerr := w.ReadAll()
				if rerr != nil {
					w.Close()
					if repaired || !errors.Is(rerr, io.ErrUnexpectedEOF) {
						t.Logf("ReadAll err %v (CRC mismatch: %v, repaired before: %v) -> bootstrap: Fatal \"failed to read WAL, cannot be repaired\"",
							rerr, errors.Is(rerr, ErrCRCMismatch), repaired)
						break
					}
					ok := Repair(lg, dir)
					t.Logf("ReadAll err %v -> Repair = %v", rerr, ok)
					if !ok {
						t.Logf("-> bootstrap: Fatal \"failed to repair WAL\"")
						break
					}
					repaired = true
					continue
				}
				t.Logf("ReadAll ok: HardState {term %d commit %d}, entries %s -> bootstrap restarts raft from it", st.GetTerm(), st.GetCommit(), idxTerms(ents))
				w.Close()
				break
			}
		})
	}
}
