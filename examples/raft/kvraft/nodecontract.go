package kvraft

import (
	"net"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/lib/durable"
	"go.etcd.io/raft/v3"
	pb "go.etcd.io/raft/v3/raftpb"
)

// This file is the contract mode of the replica (RunNodeContract; notes/kvraft-contract-design.md,
// section 4): the replica persists each Ready as raft's storage contract allows, not only as one
// atomic write of its whole storage. It keeps two files, both written only with durable.Write:
//
//   - the image (FileOf): a sequence number seq for its hard state (8 bytes), then the storage as
//     encode writes it, with that hard state (encodeWith);
//   - the hard-state file (HSFileOf): a hard state and its seq (putHardStateFile).
//
// The durable hard state is the one of the file with the greater seq (the hard-state file's on a
// tie: both then hold the same); the log and the snapshot are the image's (openStorageContract).
// Every function of RunNode's mode is unchanged: this file adds its contract-mode copies, as close
// to them as possible (runContract to run, snapshotContract to snapshot, startContract to start).

// HSFileOf is the hard-state file of the replica whose image is file (FileOf).
func HSFileOf(file string) string {
	return file + ".hs"
}

// durHS is the hard state the replica last made durable and its seq (the greatest seq written to
// either file, or read from them at start): the one a restart would read. Written and read under
// the replica's dmu.
type durHS struct {
	hs  *pb.HardState
	seq uint64
}

// encodeWith is encode with the hard state hs in place of the image's, after seq (8 bytes). The
// caller holds the replica's dmu.
func encodeWith(s *Storage, hs *pb.HardState, seq uint64) []byte {
	m := s.img
	buf := putUint64(nil, seq)
	buf = putUint64(buf, hs.GetTerm())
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

// putHardStateFile is the hard-state file's contents: hs's term, vote and commit, then seq (8
// bytes each).
func putHardStateFile(hs *pb.HardState, seq uint64) []byte {
	buf := putUint64(nil, hs.GetTerm())
	buf = putUint64(buf, hs.GetVote())
	buf = putUint64(buf, hs.GetCommit())
	return putUint64(buf, seq)
}

// getHardStateFile reads back what putHardStateFile wrote, which must be all of b.
func getHardStateFile(b []byte) (term, vote, commit, seq uint64, ok bool) {
	t, r1, ok1 := getUint64(b)
	v, r2, ok2 := getUint64(r1)
	c, r3, ok3 := getUint64(r2)
	s, r4, ok4 := getUint64(r3)
	if !ok1 || !ok2 || !ok3 || !ok4 || len(r4) != 0 {
		return 0, 0, 0, 0, false
	}
	return t, v, c, s, true
}

// openStorageContract is the storage of a replica of the cluster bootstrapped at boot whose image
// holds img (if imgOK) and whose hard-state file holds hsb (if hsOK), and the greatest seq they
// hold: the log and the snapshot are the image's, and the hard state the hard-state file's if its
// seq is at least the image's, the image's otherwise. The combined contents go through openStorage,
// with all its checks. No image is the empty storage's at seq 0 (encode of newStorage); neither
// file is the empty storage (newStorage), at seq 0. good is false for files this file's writers
// did not write (a hard-state file that does not decode included), or contents openStorage
// refuses.
func openStorageContract(boot *pb.ConfState, img []byte, imgOK bool, hsb []byte, hsOK bool) (s *Storage, seq uint64, good bool) {
	if !imgOK && !hsOK {
		return newStorage(boot), 0, true
	}
	imgSeq := uint64(0)
	body := newStorage(boot).encode()
	if imgOK {
		sq, rest, ok := getUint64(img)
		if !ok {
			return nil, 0, false
		}
		imgSeq, body = sq, rest
	}
	seq = imgSeq
	if hsOK {
		term, vote, commit, hsSeq, ok := getHardStateFile(hsb)
		if !ok || len(body) < 24 {
			return nil, 0, false
		}
		if hsSeq >= imgSeq {
			b := putUint64(nil, term)
			b = putUint64(b, vote)
			b = putUint64(b, commit)
			body = append(b, body[24:]...)
			seq = hsSeq
		}
	}
	st, ok := openStorage(boot, body)
	if !ok {
		return nil, 0, false
	}
	return st, seq, true
}

// splitAllowed is tier 1's condition for persisting a Ready as two writes (its entries, then its
// hard state): the Ready installs no snapshot (snap false), and the hard state after it (hs) has
// the term and the vote of the last durable one (dhs). A Ready that changes the term or the vote
// and is torn from its entries (the entries durable, the term lost) can make raft panic after a
// restart, so such a Ready is always written whole.
func splitAllowed(snap bool, hs *pb.HardState, dhs *pb.HardState) bool {
	return !snap && hs.GetTerm() == dhs.GetTerm() && hs.GetVote() == dhs.GetVote()
}

// persistImageContract writes the image with the storage's current hard state, at a new seq, and
// makes that the durable hard state.
func persistImageContract(r *Replica, d *durHS) {
	r.dmu.Lock()
	hs := r.storage.img.hs
	seq := d.seq + 1
	durable.Write(r.file, string(encodeWith(r.storage, hs, seq)))
	d.hs = hs
	d.seq = seq
	r.stats.add(StFileWrites)
	r.dmu.Unlock()
}

// persistEntries writes the image with the last durable hard state and its seq: the storage's log
// and snapshot, the durable hard state unchanged.
func persistEntries(r *Replica, d *durHS) {
	r.dmu.Lock()
	durable.Write(r.file, string(encodeWith(r.storage, d.hs, d.seq)))
	r.stats.add(StFileWrites)
	r.dmu.Unlock()
}

// persistHardState writes the hard-state file with the storage's current hard state, at a new
// seq, and makes that the durable hard state.
func persistHardState(r *Replica, d *durHS) {
	r.dmu.Lock()
	hs := r.storage.img.hs
	seq := d.seq + 1
	durable.Write(HSFileOf(r.file), string(putHardStateFile(hs, seq)))
	d.hs = hs
	d.seq = seq
	r.stats.add(StFileWrites)
	r.dmu.Unlock()
}

// newReplicaContract is newReplica with the contract-mode loop (runContract) and snapshot
// goroutine (snapshotterContract), over the durable hard state d (the files' at start).
func newReplicaContract(id uint64, file string, node raft.Node, storage *Storage, kv map[string]string, applied map[string]string,
	cs *pb.ConfState, index uint64, rafted uint64, tick time.Duration, stats *Stats,
	send func([]*pb.Message), d *durHS) *Replica {
	hs := storage.img.hs
	r := &Replica{id: id, file: file, node: node, storage: storage, stats: stats, tick: tick, stopc: make(chan struct{}),
		snapc:   make(chan snapReq, 1),
		runDone: make(chan struct{}, 1), tickDone: make(chan struct{}, 1), snapDone: make(chan struct{}, 1),
		cs: pb.CloneConfState(cs), index: index,
		kv: kv, applied: applied,
		waiters: make(map[string]chan string), reads: make(map[uint64]chan string)}
	go runContract(r, send, index, hs, rafted, d)
	go r.ticker()
	go snapshotterContract(r, index, d)
	return r
}

// runContract is Replica.run in contract mode (a function, not a method, so that Replica's method set
// and its translation stay as they are): the same, but for how a Ready that must be written is
// written. If splitAllowed (no snapshot, the term and the vote those of the last durable hard
// state), one time in two it is written as two durable writes: first its entries (persistEntries:
// the image, with the last durable hard state; skipped if the Ready has none), then its hard state
// (persistHardState). Otherwise it is the atomic image, with the new hard state (persistImageContract).
// The messages are sent after both writes (or before them, at a leader, as run does).
func runContract(r *Replica, send func([]*pb.Message), snapIndex uint64, hs *pb.HardState, rafted uint64, d *durHS) {
	var pending []raft.ReadState
	lead := false
	for {
		var rd raft.Ready
		select {
		case rd = <-r.node.Ready():
		case <-r.stopc:
			r.runDone <- struct{}{}
			return
		}
		if !fits(rd.Entries) {
			// a log of 2^61 entries: it does not happen
			r.runDone <- struct{}{}
			return
		}
		if rd.SoftState != nil {
			lead = rd.SoftState.RaftState == raft.StateLeader
		}
		snap := !raft.IsEmptySnap(rd.Snapshot)
		var kv, ops map[string]string
		if snap {
			k, o, ok := decodeState(rd.Snapshot.GetData())
			if !ok {
				panic("kvraft: a snapshot whose data does not decode")
			}
			kv, ops = k, o
		}
		changed := !raft.IsEmptyHardState(rd.HardState)
		sync := snap || len(rd.Entries) != 0 || (changed && raft.MustSync(rd.HardState, hs, 0))
		r.dmu.Lock()
		if snap {
			r.storage.ApplySnapshot(rd.Snapshot)
		}
		if changed {
			r.storage.SetHardState(rd.HardState)
			hs = rd.HardState
		}
		r.storage.Append(rd.Entries)
		split := splitAllowed(snap, hs, d.hs)
		r.dmu.Unlock()
		if snap {
			r.install(rd.Snapshot.GetMetadata(), kv, ops)
			snapIndex = rd.Snapshot.GetMetadata().GetIndex()
			rafted = snapIndex
		}
		write := sync
		if !sync && changed {
			if oneIn(2) {
				write = true
			} else {
				r.stats.add(StCommitUnwritten)
			}
		}
		first := lead && sync && oneIn(2)
		if first {
			r.stats.add(StLeaderSentFirst)
			send(rd.Messages)
		}
		if write {
			if !split || oneIn(2) {
				// The tier-1 fallback: the atomic image (entries, hard state and snapshot in one
				// write), always taken for a Ready that installs a snapshot or changes the term or
				// the vote from the durable ones, and one time in two otherwise. The second tier (a
				// term or vote change torn from its entries) would be added here.
				persistImageContract(r, d)
			} else {
				// the split: the entries first (the image, with the last durable hard state), then
				// the hard state, a separate durable write
				if len(rd.Entries) != 0 {
					persistEntries(r, d)
				}
				persistHardState(r, d)
			}
		}
		if !first {
			send(rd.Messages)
		}
		pending = append(pending, rd.ReadStates...)
		for _, e := range rd.CommittedEntries {
			r.applyEntry(e)
			rafted = e.GetIndex()
			if oneIn(8) {
				snapIndex = r.request(snapIndex, true, 0)
			}
		}
		pending = r.answer(pending)
		r.node.Advance()
		bound := uint64(0)
		if oneIn(4) {
			bound = rafted
		}
		snapIndex = r.request(snapIndex, oneIn(4), bound)
	}
}

// snapshotterContract is snapshotter in contract mode (snapshotContract).
func snapshotterContract(r *Replica, known uint64, d *durHS) {
	for {
		select {
		case req := <-r.snapc:
			known = snapshotContract(r, req, known, d)
		case <-r.stopc:
			r.snapDone <- struct{}{}
			return
		}
	}
}

// snapshotContract is snapshot in contract mode: its write is the image with the current hard
// state at a new seq (persistImageContract).
func snapshotContract(r *Replica, req snapReq, known uint64, d *durHS) uint64 {
	changed := false
	if req.data != nil {
		r.dmu.Lock()
		err := r.storage.CreateSnapshot(req.index, req.cs, req.data)
		r.dmu.Unlock()
		if err == nil {
			changed = true
			r.stats.add(StSnapshotsTaken)
			if len(req.cs.GetVotersOutgoing()) != 0 {
				r.stats.add(StSnapshotsTakenJoint)
			}
		} else if err != raft.ErrSnapOutOfDate {
			panic("kvraft: CreateSnapshot: " + err.Error())
		}
		if known < req.index {
			known = req.index
		}
	}
	if req.compact != 0 {
		first, _ := r.storage.FirstIndex()
		hi := req.compact
		if known < hi {
			hi = known
		}
		if hi >= first {
			r.dmu.Lock()
			err := r.storage.Compact(first + below(hi-first+1))
			r.dmu.Unlock()
			if err == nil {
				changed = true
				r.stats.add(StCompactions)
			}
		}
	}
	if changed && oneIn(2) {
		persistImageContract(r, d)
	}
	return known
}

// readContract reads replica file's two files (FileOf and HSFileOf) and opens its storage
// (openStorageContract), with the greatest seq they hold; it panics on files this package did not
// write.
func readContract(boot *pb.ConfState, file string) (*Storage, uint64) {
	img, imgOK := durable.Read(file)
	hsb, hsOK := durable.Read(HSFileOf(file))
	s, seq, good := openStorageContract(boot, []byte(img), imgOK, []byte(hsb), hsOK)
	if !good {
		panic("kvraft: a file this package did not write")
	}
	return s, seq
}

// startContract is start in contract mode: the storage from the two files (readContract), the
// replica's durable hard state theirs, and the replica in contract mode (newReplicaContract).
func startContract(cfg NodeConfig, stats *Stats, newT newPeerTransport) (*Replica, peerTransport) {
	boot := &pb.ConfState{}
	for id := uint64(1); id <= cfg.Opts.Voters; id++ {
		boot.Voters = append(boot.Voters, id)
	}
	file := FileOf(cfg.Dir, cfg.ID)
	st, seq := readContract(boot, file)
	d := &durHS{hs: st.img.hs, seq: seq}
	snap, _ := st.MemoryStorage.Snapshot()
	index := snap.GetMetadata().GetIndex()
	kv, ops, cs := make(map[string]string), make(map[string]string), boot
	if index != 0 {
		k, o, ok := decodeState(snap.GetData())
		if !ok {
			panic("kvraft: a snapshot whose data does not decode")
		}
		kv, ops, cs = k, o, snap.GetMetadata().GetConfState()
		stats.add(StRestartsFromSnapshot)
	}
	first, _ := st.FirstIndex()
	applied := uint64(0)
	rafted := first - 1
	if !oneIn(3) {
		applied = first - 1 + below(index-(first-1)+1)
		rafted = applied
	}
	if rafted < index {
		stats.add(StRestartsAppliedBelow)
	}
	t := newT(cfg.ID, cfg.Addrs, stats)
	node := raft.RestartNode(&raft.Config{
		ID:                       cfg.ID,
		ElectionTick:             10,
		HeartbeatTick:            1,
		Storage:                  st,
		Applied:                  applied,
		MaxSizePerMsg:            cfg.Opts.MaxSizePerMsg,
		MaxCommittedSizePerReady: cfg.Opts.MaxCommittedSizePerReady,
		MaxInflightMsgs:          cfg.Opts.MaxInflightMsgs,
		Logger:                   quietLogger{},
		PreVote:                  cfg.Opts.PreVote,
		CheckQuorum:              cfg.Opts.CheckQuorum,
		StepDownOnRemoval:        cfg.Opts.StepDownOnRemoval,
	})
	t.start(node)
	tick := time.Duration(1+below(4)) * time.Millisecond
	r := newReplicaContract(cfg.ID, file, node, st, kv, ops, cs, index, rafted, tick, stats, t.Send, d)
	return r, t
}

// ContractNode is a running replica in contract mode: a Node whose incarnations are started in
// contract mode (startContract), its restarts included (restart).
type ContractNode struct {
	n *Node
}

// RunNodeContract is RunNode with the replica in contract mode: the same checks, then
// RunContract. It returns at once, doing nothing, on a configuration it cannot run; otherwise it
// never returns.
func RunNodeContract(id uint64, addrs string, dir string, voters uint64, preVote, checkQuorum, stepDownOnRemoval bool,
	maxSizePerMsg, maxCommittedSizePerReady, maxInflightMsgs uint64) {
	as := SplitAddrs(addrs)
	if !ValidCluster(as, voters, maxSizePerMsg, maxCommittedSizePerReady, maxInflightMsgs) ||
		id < 1 || id > uint64(len(as)) || uint64(len(dir)) >= MaxDirLen {
		return
	}
	m := make(map[uint64]string)
	for i, a := range as {
		m[uint64(i)+1] = a
	}
	RunContract(NodeConfig{ID: id, Dir: dir, Addrs: m, Opts: Options{
		Voters: voters, PreVote: preVote, CheckQuorum: checkQuorum, StepDownOnRemoval: stepDownOnRemoval,
		MaxSizePerMsg: maxSizePerMsg, MaxCommittedSizePerReady: maxCommittedSizePerReady,
		MaxInflightMsgs: int(maxInflightMsgs)}})
}

// RunContract is Run in contract mode (StartNodeContract). It never returns.
func RunContract(cfg NodeConfig) {
	l := listen(cfg.Addrs[cfg.ID])
	StartNodeContract(cfg).accept(l)
}

// StartNodeContract is StartNode in contract mode (startContract).
func StartNodeContract(cfg NodeConfig) *ContractNode {
	return startNodeContract(cfg, newTCPTransport)
}

// startNodeContract is startNode in contract mode.
func startNodeContract(cfg NodeConfig, newT newPeerTransport) *ContractNode {
	stats := &Stats{}
	r, t := startContract(cfg, stats, newT)
	return &ContractNode{n: &Node{cfg: cfg, stats: stats, newT: newT, r: r, t: t}}
}

// restart is Node.restart in contract mode: the next incarnation is started by startContract.
func (c *ContractNode) restart() {
	n := c.n
	n.mu.Lock()
	stopIncarnation(n.r, n.t)
	n.stats.add(StRestartsInProcess)
	n.r, n.t = startContract(n.cfg, n.stats, n.newT)
	n.mu.Unlock()
}

// accept is Node.accept, serving with serve.
func (c *ContractNode) accept(l net.Listener) {
	for {
		conn, err := l.Accept()
		if err != nil {
			// out of file descriptors, say: wait instead of spinning
			time.Sleep(10 * time.Millisecond)
			continue
		}
		go c.serve(conn)
	}
}

// serve is Node.serve, a client's connection served by serveClient.
func (c *ContractNode) serve(conn net.Conn) {
	var hello [1]byte
	disarm := closeAfter(conn, helloTimeout)
	read := readFull(conn, hello[:])
	if !disarm() || !read {
		conn.Close()
		return
	}
	switch hello[0] {
	case helloPeer:
		c.n.servePeer(conn)
	case helloClient:
		c.serveClient(conn)
	default:
		conn.Close()
	}
}

// serveClient is Node.serveClient, the request run by handle.
func (c *ContractNode) serveClient(conn net.Conn) {
	defer conn.Close()
	disarm := closeAfter(conn, helloTimeout)
	b, ok := readFrame(conn)
	if !disarm() || !ok || len(b) < 9 {
		return
	}
	ms, payload, _ := getUint64(b[1:])
	timeout := time.Duration(ms) * time.Millisecond
	if timeout > maxReqTimeout {
		timeout = maxReqTimeout
	}
	ans, good := c.handle(b[0], payload, timeout)
	resp := []byte{0}
	if good {
		resp = append([]byte{1}, ans...)
	}
	disarmW := closeAfter(conn, writeTimeout)
	writeFrame(conn, resp)
	disarmW()
}

// handle is Node.handle, but for the restart (ReqDisrupt 3), which is restart's.
func (c *ContractNode) handle(kind byte, p []byte, timeout time.Duration) ([]byte, bool) {
	if kind == ReqDisrupt {
		what, r1, ok1 := getUint64(p)
		_, _, ok2 := getUint64(r1)
		if ok1 && ok2 && what == 3 {
			c.restart()
			return nil, true
		}
	}
	return c.n.handle(kind, p, timeout)
}
