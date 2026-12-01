//go:build linux

package semantics

import (
	"os"
)

// W1: a client premise, assumed only for the WAL's crash theorems.
//
// Decision: not part of the semantics. The WAL's crash theorems (etcd_wal_safe.spec's
// tQ) assume, of their crashes, that every frame a fresh reader accepts over a
// directory's .wal files has its core (the length word and the record's bytes, not
// the 0-7 padding bytes) but bytes 8-9 as of one moment: the file's last sync, or a
// change by which each of those bytes had been changed. Bytes 8-9 of the core are,
// in every frame etcd writes, the record's Type field (its tag 0x08 and the one-byte
// type), of which the premise says nothing. The general crash rule allows any
// byte-wise mix of a frame's states (data_crash_candidates.go); the premise removes
// only the mixes that pass the reader and are no one moment's.
//
// Lean: Proof/go_etcd_io/etcd/server/v3/storage/wal/W1.lean: W1, W1Bytes (the core
// but bytes 8-9), AsOfW, AsOfOne; W1Sat (a crash keeping every file as of its last
// sync satisfies it, so a crash satisfying it always exists).
//
// Allowed under the premise: after the crash below, the frame as of the sync
// (zeros), the intended frame, any mix the reader rejects, and the intended frame
// with bytes 8-9 from any of their states (its type torn to 0: accepted as a record
// of Type 0, which the WAL's proof shows harmless: ReadAll fails on it,
// ValidSnapshotEntries and Repair read past it). Excluded under the premise: a mix
// of the length word, CRC field and Data (the core's bytes other than 8-9) that the
// reader accepts and that is no one moment's. Without the premise (the semantics):
// any mix.
//
// Why: the WAL relies on CRC32-C to reject a torn Data (decoder.go:133-150): a torn
// record passes only if CRC32-C of its torn data equals its torn CRC field. Assumed
// (the WAL W3 decision, notes/decisions.md, "WAL W3": no CRC32-C collision on torn
// data); the W4c CP1 crash-point runs (notes/wal-crash-handoff/) never saw one, as
// support. Nothing is assumed of bytes 8-9 (the CRC does not cover them):
// examples/stdlib/walpb/record_typ0_test.go measures that a record with its type
// byte zeroed is accepted as Type 0, the case the proof handles.
func W1Premise(dir string, rec []byte) {
	f, _ := os.OpenFile(dir+"/0000000000000000-0000000000000000.wal", os.O_RDWR|os.O_CREATE, 0o600)
	f.Truncate(64 * 1024) // preallocated: zeros
	f.Sync()              // the frame's bytes durable as zeros
	// rec: a walpb.Record as etcd marshals it, 08 t 10 <crc> 1a <len> <data>, the CRC
	// (CRC32-C of the data, chained) inside it
	pad := (8 - len(rec)%8) % 8
	frame := make([]byte, 8+len(rec)+pad)
	lw := uint64(len(rec))
	if pad > 0 {
		lw |= uint64(0x80|pad) << 56
	}
	for i := 0; i < 8; i++ {
		frame[i] = byte(lw >> (8 * i)) // the length word, little-endian
	}
	copy(frame[8:], rec)
	f.WriteAt(frame, 0) // the append: the frame over the zeros
	// crash here
	// allowed (premise): the zeros, the intended frame, a mix the reader rejects,
	//   the intended frame with bytes 8-9 (08 t) from any of their states
	// excluded (premise): a mix of the other core bytes that the reader accepts
}
