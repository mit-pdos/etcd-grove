package kvraft

import (
	pb "go.etcd.io/raft/v3/raftpb"
)

// This file is the sequential write of Replica.run (notes/kvraft-contract-design.md, section 4;
// #66 T3): a Ready is persisted in etcd's order (raft's README, Usage, step 1, with the snapshot
// first), one piece per durable write. The replica keeps its one file, in the same format (encode),
// read back the same way at restart (openStorage), and written whole with durable.Write; each write
// is an image of the storage, so the states a crash can leave are the prefixes of a Ready's
// sequence of writes.
//
// Every written Ready, whether or not it changes the term or the vote, is written as, in order
// (saveReady, splitImages):
//  1. if it has a snapshot: the image with the snapshot installed (and no entries above it);
//  2. for each of its entries in order: the image with one more entry appended (as
//     MemoryStorage.Append puts it: the first truncates the log at its index);
//  3. the image with the Ready's hard state (encode).
//
// Every image before the last holds the hard state before the Ready. There is no condition and no
// exception: every prefix of this sequence is a state a crash can leave. The restart accepts every
// one of these images: a stored commit below the log's start (after a snapshot) is raised by raft to
// the log's start (fix 2 of the fork's newRaft), and a stored term below the log's last entry's is
// raised to it, with no vote (step 1; openStorage raises it too).

// encodeWith is the encoding of the image m (encode's) with the hard state hs in place of m's. The
// caller holds the replica's dmu if m is the storage's image.
func encodeWith(m *image, hs *pb.HardState) []byte {
	buf := putUint64(nil, hs.GetTerm())
	buf = putUint64(buf, hs.GetVote())
	buf = putUint64(buf, hs.GetCommit())
	buf = putSnapshot(buf, m.snap)
	buf = putUint64(buf, m.prev)
	buf = putUint64(buf, m.prevTerm)
	buf = putUint64(buf, uint64(len(m.ents)))
	for _, e := range m.ents {
		buf = putEntry(buf, e)
	}
	return buf
}

// splitImages is the writes 1 and 2 of a Ready (the file comment), each the encoding of an image
// with the hard state before the Ready, before.hs: before is the image the Ready starts from, snap
// the Ready's snapshot (nil if it has none), ents its entries, and changed whether it changes the
// hard state. It counts the writes in st.
func splitImages(before *image, snap *pb.Snapshot, ents []*pb.Entry, changed bool, st *Stats) [][]byte {
	var imgs [][]byte
	base := *before
	if snap != nil {
		base.applySnapshot(snap)
		imgs = append(imgs, encodeWith(&base, before.hs))
		st.add(StSnapshotsWrittenApart)
	}
	for i := range ents {
		m := base
		m.append(ents[:i+1])
		imgs = append(imgs, encodeWith(&m, before.hs))
		st.add(StEntryChunksWritten)
	}
	if changed && len(ents) != 0 {
		st.add(StEntriesWrittenApart)
	}
	return imgs
}

// saveReady applies a Ready to the storage and its image -- its snapshot sn if snap, its hard state
// hs if changed, its entries ents -- and returns the images of the replica's file to write for it,
// in order: none if write is false; otherwise splitImages's (on the image before the Ready), then
// the image after the Ready (encode). The caller holds the replica's
// dmu, and writes the images in the same hold, so that no other write (the snapshotter's) comes
// between them.
func (s *Storage) saveReady(snap bool, sn *pb.Snapshot, changed bool, hs *pb.HardState, ents []*pb.Entry,
	write bool, st *Stats) [][]byte {
	before := *s.img
	if snap {
		s.ApplySnapshot(sn)
	}
	if changed {
		s.SetHardState(hs)
	}
	s.Append(ents)
	var imgs [][]byte
	if !write {
		return imgs
	}
	var rs *pb.Snapshot
	if snap {
		rs = sn
	}
	imgs = splitImages(&before, rs, ents, changed, st)
	return append(imgs, s.encode())
}
