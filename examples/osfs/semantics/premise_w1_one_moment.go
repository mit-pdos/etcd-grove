//go:build linux

package semantics

import (
	"os"
)

// W1: a client premise, assumed only for etcd's WAL.
//
// Decision: not part of the semantics. etcd's WAL theorem (etcd_wal_safe)
// assumes, of its crashes, the approved text (2026-11-29): "after a power
// loss, every frame a fresh WAL reader accepts has its length word, CRC field
// and Data as of one moment: the last sync, or one change since it by which
// each of those bytes had been changed". The general crash rule allows any
// byte-wise mix of a frame's candidates (data_crash_candidates.go). The
// premise removes the mixes that the reader would accept. The frame's core
// (the length word and the record bytes, not the padding) is taken but its
// bytes 8-9 (W1Bytes): in every frame etcd writes, the record's Type field
// (its tag 0x08 and the one-byte type), which the approved text does not
// name either. A torn type is proved harmless: the reader reads it as a
// record of Type 0, ReadAll fails on it, ValidSnapshotEntries and Repair read
// past it; where the bytes under a frame are the old image's, the WAL's
// invariant keeps them a writer's type or zero (Typ89). That was the user's
// decision (2026-12-01, notes/axiom-review/w1-typebytes-design.md), replacing
// that of 2026-11-30 (notes/axiom-review/w1-restate.md §30), which kept the
// Type field in the core.
//
// Lean: Proof/go_etcd_io/etcd/server/v3/storage/wal/W1.lean: W1 (the premise),
// AsOfOne and AsOfW (a core as of one moment), frameCore (the length word and
// the record bytes, not the padding), W1Bytes (the core but bytes 8-9, the
// bytes AsOfOne speaks of), acceptsFiles (the frames a fresh reader
// accepts), W1Sat (a crash satisfying it always exists). The theorem takes it
// as its crash filter: WalTester/.../examples/etcd/wal/TopLevelDefs.lean, tQ.
//
// Allowed under the premise: after the crash below, the reader accepts the
// frame whole, or rejects it (any torn mix that fails the reader's checks),
// or accepts the frame whole but its bytes 8-9, which come from any of their
// states (a type torn to 0 is read as a record of Type 0, the case the WAL's
// proof handles). Excluded under the premise: the reader accepting a frame
// whose core but bytes 8-9 mixes bytes of two moments, for example the
// frame's first page and the old zeros after it. Without the premise (the
// semantics): any mix, accepted or not.
//
// Why: it is the WAL's own assumption. etcd relies on the record's CRC to
// reject a torn tail (decoder.go:133-150), so it assumes no CRC32-C
// collision on torn data (WAL W3, notes/decisions.md). Measured as support,
// in simulated crash models rather than on C: the W4c CP1 runs of the WAL
// tester (examples/etcd/wal; kill, ordered, posix and kill-then-power-loss
// models, about 11,000 restarts, 9 of 9 runs with 0 violations, 2026-11-12,
// notes/wal-w4c-handoff.md). Assumed beyond that. Nothing is assumed of bytes
// 8-9, which the CRC does not cover: a tear confined to the Type field is
// allowed, and the WAL's proof shows it harmless
// (examples/stdlib/walpb/record_typ0_test.go measures that a record with its
// type byte zeroed is accepted as Type 0). W1 still excludes one crash that
// the CRC does not reject: a frame whose unflushed rest is all zeros over the
// last sync's zeros (W1.lean's header describes it). It is rare, and W1
// excludes it by the user's decision.
//
// Client: etcd's WAL (Open, ReadAll, ValidSnapshotEntries, Repair).
func W1OneMoment(dir string) {
	f, _ := os.Create(dir + "/0.wal")
	f.Truncate(64 * 1024 * 1024) // preallocated: zeros
	f.Sync()
	frame := fill(6000, 'F')      // a frame spanning a page boundary
	f.WriteAt(frame[:4096], 0)    // the page writer's first page
	f.WriteAt(frame[4096:], 4096) // the rest, a later change
	// crash here
	// allowed (premise): the reader accepts the frame whole, or rejects it,
	//   or accepts it whole but bytes 8-9, which come from any of their states
	// excluded (premise): the reader accepts a frame whose core but bytes 8-9
	//   mixes F bytes and old zeros
}
