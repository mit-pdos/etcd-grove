package kvraft

import (
	pb "go.etcd.io/raft/v3/raftpb"
)

// This file is the split write of Replica.run (notes/kvraft-contract-design.md, section 4): a Ready is persisted in etcd's order (raft's README, Usage,
// step 1, with the snapshot first), as several durable writes, not only as one atomic write of the
// whole storage. The replica keeps its one file, in the same format (encode), read back the same way
// at restart (openStorage), and written whole with durable.Write; each write is an image of the
// storage, so the states a crash can leave are the prefixes of a Ready's sequence of writes.
//
// A Ready that keeps the term and the vote (splitAllowed) is written as, in order (saveReady,
// splitImages), every image but the last with the hard state before the Ready:
//  1. the snapshot alone: the image with the Ready's snapshot installed and no entries above it, if
//     the Ready has a snapshot and snapSplit holds;
//  2. entry chunks: for a random number (possibly zero) of random cut points 1 <= c1 < c2 < ... <
//     len(Entries), the image with the log cut after the entry at Entries[0].Index - 1 + c (on the
//     image of write 1 if the Ready has a snapshot), if entsSplit holds, and snapSplit too if the
//     Ready has a snapshot;
//  3. all the entries: the image with the Ready's snapshot and entries, if it has either and its
//     hard state changed;
//  4. the full image, with the Ready's hard state (encode).
//
// A condition that does not hold skips its writes (the Ready's snapshot and entries then go in
// write 3 or 4 whole). A Ready that changes the term or the vote is written as the atomic image
// (write 4 alone). The restart accepts every one of these images: a stored commit below the log's
// start (writes 1 and 2 after a snapshot) is raised by raft to the log's start (fix 2 of the fork's
// newRaft), and a stored term below the log's last term is raised to it.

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

// splitAllowed is the condition for persisting a Ready as several writes: the hard state after it
// (hs) has the term and the vote of the one before it (prev). A Ready that changes the term or the
// vote and is torn from its entries (the entries durable, the term lost) can make raft panic after a
// restart, so such a Ready is always written whole. The term and the vote before a Ready are the
// durable ones: a Ready that changes them is MustSync, so it is written before the next Ready.
func splitAllowed(hs *pb.HardState, prev *pb.HardState) bool {
	return hs.GetTerm() == prev.GetTerm() && hs.GetVote() == prev.GetVote()
}

// holds says whether the image m's log holds an entry at index i (above its start) at term term.
func holds(m *image, i uint64, term uint64) bool {
	return i > m.prev && i-m.prev <= uint64(len(m.ents)) && m.ents[i-m.prev-1].GetTerm() == term
}

// snapSplit is the condition under which raft's proof covers the image of a Ready's snapshot written
// alone (write 1), on the image m the Ready starts from: m's log starts below the snapshot's index,
// and m does not hold an entry at the snapshot's index with the snapshot's term (its log ends before
// it, or has another term there). Raft hands a snapshot in a Ready only in that case (a follower
// restores a snapshot whose index is above its commit and whose entry its log does not match), so
// that installing it, which drops m's log, drops no entry the snapshot covers.
// At this milestone (#66 landing point A) the driver writes a Ready's snapshot alone only when this
// holds and with its entries otherwise; tier 2's T1 removes this check (the proof gets the divergence
// witness from raft's restore path), and the end state has no such check in the driver.
func snapSplit(m *image, snap *pb.Snapshot) bool {
	md := snap.GetMetadata()
	return m.prev < md.GetIndex() && !holds(m, md.GetIndex(), md.GetTerm())
}

// entsSplit is the condition under which raft's proof covers the images of a Ready's entries cut
// part way (write 2), on the image m the Ready starts from: there are entries, the first one's index
// is above m's log start, and m does not hold an entry at that index with that entry's term. Raft
// appends a Ready's entries at the log's end or at a conflict; a cut image truncates m's log at the
// first entry's index, as MemoryStorage.Append does, which drops only conflicting stored entries in
// that case. At this milestone (#66 landing point A) the driver splits a Ready's entries only when
// this holds and writes them whole otherwise; tier 2's T1 removes this check (the proof gets the
// divergence witness from raft's append path), and the end state has no such check in the driver.
func entsSplit(m *image, ents []*pb.Entry) bool {
	if len(ents) == 0 {
		return false
	}
	i := ents[0].GetIndex()
	return i > m.prev && !holds(m, i, ents[0].GetTerm())
}

// splitImages is the writes 1 to 3 of a split Ready (the file comment), each the encoding of an
// image with the hard state before the Ready, before.hs: before is the image the Ready starts from,
// after the image with the Ready applied, snap the Ready's snapshot (nil if it has none), ents its
// entries, and changed whether it changes the hard state. It counts the writes 1, 2 and 3 in st.
func splitImages(before *image, after *image, snap *pb.Snapshot, ents []*pb.Entry, changed bool, st *Stats) [][]byte {
	var imgs [][]byte
	hasSnap := snap != nil
	ss := hasSnap && snapSplit(before, snap)
	base := before
	if ss {
		m := *before
		m.applySnapshot(snap)
		imgs = append(imgs, encodeWith(&m, before.hs))
		st.add(StSnapshotsWrittenApart)
		base = &m
	}
	if (!hasSnap || ss) && entsSplit(before, ents) {
		n := uint64(len(ents))
		k := below(4)
		c := uint64(0)
		for j := uint64(0); j < k && c+1 < n; j++ {
			c = c + 1 + below(n-1-c)
			m := *base
			m.append(ents[:c])
			imgs = append(imgs, encodeWith(&m, before.hs))
			st.add(StEntryChunksWritten)
		}
	}
	if changed && (hasSnap || len(ents) != 0) {
		imgs = append(imgs, encodeWith(after, before.hs))
		st.add(StEntriesWrittenApart)
	}
	return imgs
}

// saveReady applies a Ready to the storage and its image -- its snapshot sn if snap, its hard state
// hs if changed, its entries ents -- and returns the images of the replica's file to write for it,
// in order: none if write is false; otherwise, if split, splitImages's (on the image before the
// Ready and the one after), then the image after the Ready (encode). The caller holds the replica's
// dmu, and writes the images in the same hold, so that no other write (the snapshotter's) comes
// between them.
func (s *Storage) saveReady(snap bool, sn *pb.Snapshot, changed bool, hs *pb.HardState, ents []*pb.Entry,
	write bool, split bool, st *Stats) [][]byte {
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
	if split {
		var rs *pb.Snapshot
		if snap {
			rs = sn
		}
		imgs = splitImages(&before, s.img, rs, ents, changed, st)
	}
	return append(imgs, s.encode())
}
