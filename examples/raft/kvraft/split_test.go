package kvraft

import (
	"bytes"
	"strconv"
	"testing"

	"github.com/mit-pdos/etcd-grove/examples/lib/durable"
	"go.etcd.io/raft/v3"
	pb "go.etcd.io/raft/v3/raftpb"
)

func ent(index, term uint64) *pb.Entry {
	return &pb.Entry{Index: new(index), Term: new(term), Type: pb.EntryNormal.Enum()}
}

func ents(first, last, term uint64) []*pb.Entry {
	var es []*pb.Entry
	for i := first; i <= last; i++ {
		es = append(es, ent(i, term))
	}
	return es
}

func snapAt(index, term uint64) *pb.Snapshot {
	return &pb.Snapshot{Metadata: &pb.SnapshotMetadata{Index: new(index), Term: new(term),
		ConfState: &pb.ConfState{Voters: []uint64{1}}}, Data: encodeApp(0, index)}
}

// TestSplitConditions checks snapSplit and entsSplit on an image whose log starts at 2 (term 1) and
// holds 3..6 at term 1, 7..8 at term 2.
func TestSplitConditions(t *testing.T) {
	m := &image{hs: hsOf(2, 1, 4), snap: snapAt(2, 1), prev: 2, prevTerm: 1,
		ents: append(ents(3, 6, 1), ents(7, 8, 2)...)}
	for _, c := range []struct {
		index, term uint64
		want        bool
	}{
		{2, 1, false}, // at the log's start
		{1, 1, false}, // below it
		{5, 1, false}, // an entry the log holds
		{8, 2, false},
		{5, 3, true}, // a conflict
		{8, 3, true},
		{9, 2, true}, // past the log's end
		{20, 3, true},
	} {
		if got := snapSplit(m, snapAt(c.index, c.term)); got != c.want {
			t.Fatalf("snapSplit at %d@%d = %v", c.index, c.term, got)
		}
		if got := entsSplit(m, []*pb.Entry{ent(c.index, c.term), ent(c.index+1, c.term)}); got != c.want {
			t.Fatalf("entsSplit at %d@%d = %v", c.index, c.term, got)
		}
	}
	if entsSplit(m, nil) {
		t.Fatal("entsSplit of no entries")
	}
}

// checkImages checks the images of one split Ready (saveReady's), from the image before the Ready
// (before) to the one after (s's): each opens (openStorage); every one but the last has before's
// hard state (as openStorage raises it) and the last is s's encoding; and the logs grow: each image's log is its predecessor's
// cut at the Ready's first entry and extended.
func checkImages(t *testing.T, boot *pb.ConfState, before *image, s *Storage, imgs [][]byte) {
	t.Helper()
	if len(imgs) == 0 || !bytes.Equal(imgs[len(imgs)-1], s.encode()) {
		t.Fatal("the last image is not the storage's")
	}
	for i, b := range imgs {
		o, good := openStorage(boot, b)
		if !good {
			t.Fatalf("image %d of %d does not open", i+1, len(imgs))
		}
		// before's hard state, its term raised to the log's last entry's with no vote if below it
		// (openStorage, as raft's restart)
		term, vote := before.hs.GetTerm(), before.hs.GetVote()
		lt := o.img.prevTerm
		if len(o.img.ents) > 0 {
			lt = o.img.ents[len(o.img.ents)-1].GetTerm()
		}
		if term < lt {
			term, vote = lt, 0
		}
		if i < len(imgs)-1 && (o.img.hs.GetTerm() != term || o.img.hs.GetVote() != vote ||
			o.img.hs.GetCommit() != before.hs.GetCommit()) {
			t.Fatalf("image %d of %d has hard state %v, want %v (raised to %d, %d)", i+1, len(imgs), o.img.hs, before.hs, term, vote)
		}
	}
}

// TestSaveReadyImages checks the sequence of images of a split Ready with a snapshot and entries,
// and of one with entries at a conflict, over many random draws of the cut points.
func TestSaveReadyImages(t *testing.T) {
	boot := &pb.ConfState{Voters: []uint64{1}}
	mk := func() *Storage {
		s := newStorage(boot)
		s.SetHardState(hsOf(2, 1, 3))
		s.Append(append(ents(1, 4, 1), ents(5, 6, 2)...))
		return s
	}
	chunks := 0
	for i := 0; i < 200; i++ {
		// a snapshot at 10@3 with entries 11..15@3, the commit raised to 10
		s := mk()
		before := *s.img
		st := &Stats{}
		imgs := s.saveReady(true, snapAt(10, 3), true, hsOf(2, 1, 10), ents(11, 15, 3), true, st)
		checkImages(t, boot, &before, s, imgs)
		v := st.Snapshot()
		if v[StSnapshotsWrittenApart] != 1 || v[StEntriesWrittenApart] != 1 ||
			uint64(len(imgs)) != 3+v[StEntryChunksWritten] {
			t.Fatalf("%d images: %s", len(imgs), FormatStats(v))
		}
		o, _ := openStorage(boot, imgs[0])
		if o.img.prev != 10 || len(o.img.ents) != 0 {
			t.Fatalf("write 1: log start %d, %d entries", o.img.prev, len(o.img.ents))
		}
		chunks += int(v[StEntryChunksWritten])
		// entries 5..9@3 at a conflict (the stored 5..6@2 dropped), the hard state unchanged
		s = mk()
		before = *s.img
		st = &Stats{}
		imgs = s.saveReady(false, nil, false, nil, ents(5, 9, 3), true, st)
		checkImages(t, boot, &before, s, imgs)
		v = st.Snapshot()
		if v[StEntriesWrittenApart] != 0 || uint64(len(imgs)) != 1+v[StEntryChunksWritten] {
			t.Fatalf("%d images: %s", len(imgs), FormatStats(v))
		}
		for j := 0; j+1 < len(imgs); j++ {
			o, _ := openStorage(boot, imgs[j])
			if last := o.img.prev + uint64(len(o.img.ents)); last < 5 || last >= 9 || o.img.ents[5-1].GetTerm() != 3 {
				t.Fatalf("chunk %d: log ends at %d", j+1, last)
			}
		}
		// a snapshot the stored log holds (4@1): written whole, with the hard state (#66 T3a: write 3
		// too is taken only where raft's proof covers the partial image)
		s = mk()
		before = *s.img
		st = &Stats{}
		imgs = s.saveReady(true, snapAt(4, 1), true, hsOf(2, 1, 4), ents(5, 7, 3), true, st)
		checkImages(t, boot, &before, s, imgs)
		if v = st.Snapshot(); len(imgs) != 1 || v[StSnapshotsWrittenApart] != 0 || v[StEntryChunksWritten] != 0 {
			t.Fatalf("%d images: %s", len(imgs), FormatStats(v))
		}
	}
	if chunks == 0 {
		t.Fatal("no entry chunk written")
	}
}

// restartAll restarts from b, a crash state of the file, as start does, with raft.RestartNode at
// every Config.Applied start may choose (0, and the log's start to the snapshot's index), and stops
// the node: none may panic.
func restartAll(t *testing.T, id uint64, boot *pb.ConfState, b []byte) {
	t.Helper()
	s, good := openStorage(boot, b)
	if !good {
		t.Fatal("a crash state does not open")
	}
	first, _ := s.FirstIndex()
	index := s.snapIndex()
	choices := []uint64{0}
	for a := first - 1; a <= index; a++ {
		choices = append(choices, a)
	}
	for _, a := range choices {
		s, _ := openStorage(boot, b)
		cfg := memberConfig(id, s, a)
		n := raft.RestartNode(cfg)
		n.Stop()
	}
}

// TestContractLaggingSnapshot is etcd's write order at a lagging follower: replica 3 knows the
// leader's term but misses entries the leader then compacts, receives them as a MsgSnap (a Ready
// with the snapshot and a commit raised to it, split: the snapshot written alone first, with the old
// commit), and later receives several entries in one MsgApp (a Ready with entries cut in chunks). It
// crashes after each write of each of these two Readys in turn (every crash state is also restarted
// with raft.RestartNode at every Config.Applied start may choose), restarts from the file, and must
// catch up and agree with the others on every index.
func TestContractLaggingSnapshot(t *testing.T) {
	chunks := uint64(0)
	for _, which := range []int{0, 1} {
		for k := 0; k < 8; k++ {
			for rep := 0; rep < 3; rep++ {
				chunks += lagging(t, which, k)
			}
		}
	}
	if chunks == 0 {
		t.Fatal("no entry chunk written")
	}
}

// lagging is one run of TestContractLaggingSnapshot: the crash after write k (if the Ready has as
// many) of replica 3's Ready with the snapshot (which 0) or with the entries (which 1). It returns
// the number of entry chunks written in that Ready.
func lagging(t *testing.T, which int, k int) uint64 {
	boot := &pb.ConfState{Voters: []uint64{1, 2, 3}}
	dir := t.TempDir()
	applied := map[uint64]uint64{}
	ms := map[uint64]*member{}
	for id := uint64(1); id <= 3; id++ {
		ms[id] = newMember(t, dir, id, boot)
		ms[id].applied = applied
		ms[id].commitWrite = func() bool { return true }
	}
	var net []*pb.Message
	cut := false
	// stage: 0 before the snapshot's Ready, 1 before the entries', 2 after both
	stage := 0
	hit := false
	chunks := uint64(0)
	hook := func(rd *raft.Ready, imgs [][]byte) int {
		target := (stage == 0 && !raft.IsEmptySnap(rd.Snapshot)) || (stage == 1 && len(rd.Entries) > 1)
		if !target || hit {
			return -1
		}
		hit = true
		st := ms[3].r.stats.Snapshot()
		if stage == 0 && (st[StSnapshotsWrittenApart] == 0 || len(imgs) < 3) {
			t.Fatalf("the snapshot's Ready: %d writes, %s", len(imgs), FormatStats(st))
		}
		if stage == 1 && (st[StEntriesWrittenApart] == 0 || len(imgs) < 2) {
			t.Fatalf("the entries' Ready: %d writes, %s", len(imgs), FormatStats(st))
		}
		chunks = st[StEntryChunksWritten]
		// every crash state of the Ready restarts
		data, _ := durable.Read(ms[3].r.file)
		restartAll(t, 3, boot, []byte(data))
		for _, b := range imgs {
			restartAll(t, 3, boot, b)
		}
		if stage == which && k < len(imgs) {
			ms[1].rn.ReportSnapshot(3, raft.SnapshotFailure)
			return k
		}
		return -1
	}
	readys := func() {
		for id := uint64(1); id <= 3; id++ {
			m := ms[id]
			for m.rn.HasReady() {
				var crash func(*raft.Ready, [][]byte) int
				if id == 3 {
					crash = hook
				}
				msgs, _ := m.ready(crash)
				net = append(net, msgs...)
			}
		}
	}
	deliver := func() {
		for len(net) != 0 {
			msgs := net
			net = nil
			for _, msg := range msgs {
				if cut && (msg.GetTo() == 3 || msg.GetFrom() == 3) {
					if msg.GetType() == pb.MessageType_MsgSnap {
						ms[1].rn.ReportSnapshot(3, raft.SnapshotFailure)
					}
					continue
				}
				ms[msg.GetTo()].rn.Step(msg)
			}
			readys()
		}
	}
	// settle: the leader ticks (heartbeats, and snapshots retried after a temporary unavailability)
	settle := func() {
		for i := 0; i < 50; i++ {
			ms[1].rn.Tick()
			readys()
			deliver()
		}
	}
	// replica 1 leads term 1, with everyone's votes
	ms[1].rn.Campaign()
	readys()
	deliver()
	settle()
	if ms[1].rn.Status().RaftState != raft.StateLeader || ms[3].rn.Status().HardState.GetTerm() != 1 {
		t.Fatalf("replica 1 is %v; replica 3 at term %d", ms[1].rn.Status().RaftState, ms[3].rn.Status().HardState.GetTerm())
	}
	// replica 3 cut off; entries committed without it, snapshotted and compacted at the leader
	cut = true
	for i := 0; i < 10; i++ {
		ms[1].rn.Propose([]byte("a" + strconv.Itoa(i)))
		readys()
		deliver()
	}
	settle()
	l := ms[1]
	l.r.dmu.Lock()
	if err := l.r.storage.CreateSnapshot(l.ai, boot, encodeApp(l.h, l.ai)); err != nil {
		t.Fatal(err)
	}
	if err := l.r.storage.Compact(l.ai); err != nil {
		t.Fatal(err)
	}
	l.r.dmu.Unlock()
	l.r.persist()
	// healed: replica 3 gets the snapshot
	cut = false
	settle()
	if !hit {
		t.Fatal("replica 3 had no Ready with the snapshot")
	}
	settle()
	// cut off again; entries committed without it, then received in one MsgApp
	stage, hit = 1, false
	cut = true
	for i := 0; i < 6; i++ {
		ms[1].rn.Propose([]byte("b" + strconv.Itoa(i)))
		readys()
		deliver()
	}
	settle()
	cut = false
	settle()
	if !hit {
		t.Fatal("replica 3 had no Ready with several entries")
	}
	stage = 2
	settle()
	if ms[3].ai != l.ai || ms[3].ai < 17 {
		t.Fatalf("replica 3 applied up to %d, the leader %d", ms[3].ai, l.ai)
	}
	return chunks
}
