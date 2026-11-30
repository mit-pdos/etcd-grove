package kvraft

import (
	"github.com/mit-pdos/etcd-grove/examples/lib/durable"
	pb "go.etcd.io/raft/v3/raftpb"
)

// This file is the split write of Replica.run (notes/kvraft-contract-design.md, section 4): a Ready
// is persisted as raft's storage contract (its README, Usage, step 1) allows, not only as one atomic
// write of the whole storage. The replica keeps its one file, in the same format (encode), read back
// the same way at restart (openStorage), and written with durable.Write; a Ready that installs no
// snapshot and keeps the term and the vote (splitAllowed) is written to it twice, its entries with
// the commit before it first (persistEntries, skipped if it has none), then the image with its hard
// state (persist). A Ready that changes the term or the vote, or installs a snapshot, is written as
// the atomic image (persist).

// encodeWith is encode with the hard state hs in place of the image's. The caller holds the
// replica's dmu.
func encodeWith(s *Storage, hs *pb.HardState) []byte {
	m := s.img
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

// splitAllowed is tier 1's condition for persisting a Ready as two writes (its entries, then its
// hard state): the Ready installs no snapshot (snap false), and the hard state after it (hs) has
// the term and the vote of the one before it (prev). A Ready that changes the term or the vote and
// is torn from its entries (the entries durable, the term lost) can make raft panic after a
// restart, so such a Ready is always written whole. The term and the vote before a Ready are the
// durable ones: a Ready that changes them is MustSync, so it is written before the next Ready.
func splitAllowed(snap bool, hs *pb.HardState, prev *pb.HardState) bool {
	return !snap && hs.GetTerm() == prev.GetTerm() && hs.GetVote() == prev.GetVote()
}

// entriesHardState is the hard state a split Ready's first write (its entries) holds, on the image
// m (the storage's, at the write): m's term and vote (those of the hard state before the Ready, when
// the split is allowed), and the commit before the Ready (prevCommit), raised to m's snapshot index
// and log start if they are above it, as a restart needs (openStorage's checks: both at or below the
// commit), and capped at m's own commit. The cap makes the result at most the current commit
// whatever prevCommit is, and it does not undo the raise: m's snapshot index and log start are at
// most m's commit (a snapshot is taken, and a compaction made, at or below the applied index, which
// is at most the commit; an installed snapshot's Ready commits its index; a restarted storage has
// both at or below its commit, openStorage's checks). (prevCommit is itself at most m's commit: raft
// never lowers the commit.)
func entriesHardState(m *image, prevCommit uint64) *pb.HardState {
	commit := prevCommit
	si := m.snap.GetMetadata().GetIndex()
	if commit < si {
		commit = si
	}
	if commit < m.prev {
		commit = m.prev
	}
	if commit > m.hs.GetCommit() {
		commit = m.hs.GetCommit()
	}
	return &pb.HardState{Term: new(m.hs.GetTerm()), Vote: new(m.hs.GetVote()), Commit: new(commit)}
}

// persistEntries is persist with the hard state entriesHardState(img, prevCommit) in place of the
// image's, computed under the same hold of dmu as the write (so that it is of the image written,
// after any snapshot or compaction the snapshotter made since the Ready): a split Ready's first
// write, its entries without its commit.
func persistEntries(r *Replica, prevCommit uint64) {
	r.dmu.Lock()
	hs := entriesHardState(r.storage.img, prevCommit)
	durable.Write(r.file, string(encodeWith(r.storage, hs)))
	r.stats.add(StFileWrites)
	r.dmu.Unlock()
}
