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
// atomic write of its whole storage. It keeps the one file of RunNode's mode, in the same format
// (encode), read back the same way at restart (openStorage), and written with durable.Write; what
// changes is that a Ready may be written to it twice, its entries first and then its hard state
// (runContract). Every function of RunNode's mode is unchanged and reused (persist, snapshotter,
// openStorage); this file adds the contract-mode copies of the ones that start the loop, as close
// to them as possible (runContract to run, startContract to start), as functions rather than
// methods, so that the translation of the existing types and functions stays as it is.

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

// newReplicaContract is newReplica with the contract-mode loop (runContract).
func newReplicaContract(id uint64, file string, node raft.Node, storage *Storage, kv map[string]string, applied map[string]string,
	cs *pb.ConfState, index uint64, rafted uint64, tick time.Duration, stats *Stats,
	send func([]*pb.Message)) *Replica {
	hs := storage.img.hs
	r := &Replica{id: id, file: file, node: node, storage: storage, stats: stats, tick: tick, stopc: make(chan struct{}),
		snapc:   make(chan snapReq, 1),
		runDone: make(chan struct{}, 1), tickDone: make(chan struct{}, 1), snapDone: make(chan struct{}, 1),
		cs: pb.CloneConfState(cs), index: index,
		kv: kv, applied: applied,
		waiters: make(map[string]chan string), reads: make(map[uint64]chan string)}
	go runContract(r, send, index, hs, rafted)
	go r.ticker()
	go r.snapshotter(index)
	return r
}

// runContract is Replica.run in contract mode (a function, not a method, so that Replica's method
// set and its translation stay as they are): the same, but for how a Ready that must be written is
// written. If splitAllowed (no snapshot, the term and the vote unchanged), one time in two it is
// written as two durable writes of the file: first its entries (persistEntries: the image with the
// commit before the Ready, raised as the image needs and capped at its own, entriesHardState;
// skipped if the Ready has none), then the image with its hard state (persist). Otherwise it is
// the atomic image (persist). The messages are sent after both writes (or before them, at a
// leader, as run does).
func runContract(r *Replica, send func([]*pb.Message), snapIndex uint64, hs *pb.HardState, rafted uint64) {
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
		prev := hs
		r.dmu.Lock()
		if snap {
			r.storage.ApplySnapshot(rd.Snapshot)
		}
		if changed {
			r.storage.SetHardState(rd.HardState)
			hs = rd.HardState
		}
		r.storage.Append(rd.Entries)
		split := splitAllowed(snap, hs, prev)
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
				// the vote, and one time in two otherwise. The second tier (a term or vote change
				// torn from its entries) would be added here.
				r.persist()
			} else {
				// the split: the entries first (the image, with the commit before the Ready),
				// then the image with the Ready's hard state, a second durable write
				if len(rd.Entries) != 0 {
					persistEntries(r, prev.GetCommit())
				}
				r.persist()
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

// startContract is start with the replica in contract mode (newReplicaContract).
func startContract(cfg NodeConfig, stats *Stats, newT newPeerTransport) (*Replica, peerTransport) {
	boot := &pb.ConfState{}
	for id := uint64(1); id <= cfg.Opts.Voters; id++ {
		boot.Voters = append(boot.Voters, id)
	}
	file := FileOf(cfg.Dir, cfg.ID)
	st := newStorage(boot)
	if data, ok := durable.Read(file); ok {
		s, good := openStorage(boot, []byte(data))
		if !good {
			panic("kvraft: a file this package did not write")
		}
		st = s
	}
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
	r := newReplicaContract(cfg.ID, file, node, st, kv, ops, cs, index, rafted, tick, stats, t.Send)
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
