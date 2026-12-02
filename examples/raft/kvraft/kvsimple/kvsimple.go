// Package kvsimple is a small self-checking workload (scw, notes/scw.md) for raft: kvraft's
// replicas (the real raft, over TCP, their state in files), reconfigured at random by some
// clients while one more client writes a few keys and reads them back, panicking if a read
// does not return the value it last wrote. Its top-level theorem (notes/scw-raft-simple.md)
// says no machine of the deployment ever panics, so in particular every read returns the
// latest write.
//
// The deployment has three kinds of machine, each running one function of this package on the
// same Deployment value:
//
//   - Replica(d, i): kvraft's replica i+1 (kvraft.RunNode); its machine may crash and restart.
//   - Reconfigure(d): proposes random membership changes forever.
//   - Check(d): the checker, a short fixed sequence of Puts, Gets and Reads.
//
// It reuses kvraft's replica program and client requests (kvraft.Request) unchanged; what it
// leaves out of kvraft's own workload (kvcheck) is porcupine, the history, the model and
// concurrent writers.
package kvsimple

import (
	"time"

	"github.com/goose-lang/primitive"
	"github.com/mit-pdos/etcd-grove/examples/raft/kvraft"
	pb "go.etcd.io/raft/v3/raftpb"
)

// Deployment is what every machine's program is given.
type Deployment struct {
	// Replicas are the replicas' addresses: replica i+1 listens at Replicas[i].
	Replicas []string
	// Voters is the size of the initial configuration: replicas 1..Voters are its voters, the
	// others start outside it (the reconfiguration clients may add them).
	Voters uint64
	// Dir is the directory each replica keeps its file in, on its own machine.
	Dir string
	// Reconfigurers is how many machines run Reconfigure.
	Reconfigurers uint64
}

// WellFormed says whether every program can run on d: the addresses are valid and distinct,
// fewer than 2^32, and the initial voters 1..Voters among them (kvraft.ValidAddrs, which
// RunNode also checks); Dir is short enough for kvraft's file names (kvraft.MaxDirLen). Any
// number of reconfiguration clients is fine. Every program returns at once on a d that is not
// well formed.
func WellFormed(d Deployment) bool {
	return kvraft.ValidAddrs(d.Replicas, d.Voters) && uint64(len(d.Dir)) < kvraft.MaxDirLen
}

// Raft's options, the same for every replica.
const (
	preVote                  = true
	checkQuorum              = true
	stepDownOnRemoval        = true
	maxSizePerMsg            = 1 << 20
	maxCommittedSizePerReady = 1 << 20
	maxInflightMsgs          = 256
)

// Replica is replica i+1's machine: kvraft's replica process, which never returns. After a
// crash the machine runs Replica again, which restarts from the replica's file.
func Replica(d Deployment, i uint64) {
	if !WellFormed(d) || i >= uint64(len(d.Replicas)) {
		return
	}
	kvraft.RunNode(i+1, kvraft.JoinAddrs(d.Replicas), d.Dir, d.Voters, preVote, checkQuorum,
		stepDownOnRemoval, maxSizePerMsg, maxCommittedSizePerReady, maxInflightMsgs)
}

// opTimeout is how long a client waits at one replica before it tries another.
const opTimeout = 300 * time.Millisecond

// below is a random number in [0, n) (0 if n is 0).
func below(n uint64) uint64 {
	if n == 0 {
		return 0
	}
	return primitive.RandomUint64() % n
}

// randomReplica is the address of a random replica of d.
func randomReplica(d Deployment) string {
	return d.Replicas[below(uint64(len(d.Replicas)))]
}

// randomChange is a random configuration change: a ConfChangeV2 of one to three changes, each
// adding a voter, adding a learner or removing a replica (a random one of d's), with a random
// transition (automatic, or into a joint configuration left automatically or explicitly); or,
// one time in eight, the explicit leaving of a joint configuration (an empty ConfChangeV2).
// Raft refuses the ones it cannot apply.
func randomChange(d Deployment) *pb.ConfChangeV2 {
	if below(8) == 0 {
		return &pb.ConfChangeV2{}
	}
	types := []pb.ConfChangeType{pb.ConfChangeAddNode, pb.ConfChangeAddLearnerNode, pb.ConfChangeRemoveNode}
	transitions := []pb.ConfChangeTransition{pb.ConfChangeTransitionAuto,
		pb.ConfChangeTransitionJointImplicit, pb.ConfChangeTransitionJointExplicit}
	cc := &pb.ConfChangeV2{Transition: transitions[below(3)].Enum()}
	for n := 1 + below(3); n > 0; n-- {
		id := 1 + below(uint64(len(d.Replicas)))
		cc.Changes = append(cc.Changes, &pb.ConfChangeSingle{Type: types[below(3)].Enum(), NodeId: new(id)})
	}
	return cc
}

// Reconfigure is a reconfiguration client's machine: forever, after a random pause below 40ms,
// it proposes a random configuration change at a random replica, never waiting for it to be
// committed (a replica that is not the leader forwards it; one that is down drops it).
func Reconfigure(d Deployment) {
	if !WellFormed(d) {
		return
	}
	for {
		time.Sleep(time.Duration(below(uint64(40 * time.Millisecond))))
		kvraft.Request(randomReplica(d), kvraft.ReqConf, opTimeout, kvraft.PutConfChange(nil, randomChange(d)))
	}
}

// client is the checker's connection to the store: the deployment, and the next operation id
// and read sequence number. The checker is the only client that proposes operations and reads,
// so these never repeat.
type client struct {
	d        Deployment
	nextOp   uint64
	nextRead uint64
}

// op runs one operation through raft's log (kind kvraft.OpPut or kvraft.OpGet) and returns its
// answer (for a Get, the key's value; "" if it has none). It is retried at random replicas until
// one answers, the same encoding each time, so it takes effect once.
func (c *client) op(kind byte, key, val string) string {
	c.nextOp++
	req := kvraft.EncodeOp(c.nextOp, kind, key, val)
	for {
		if v, ok := kvraft.Request(randomReplica(c.d), kvraft.ReqPropose, opTimeout, req); ok {
			return string(v)
		}
	}
}

// read returns key's value by a read index (raft's ReadIndex, not through the log), retried at
// random replicas, a fresh read each time, until one answers.
func (c *client) read(key string) string {
	for {
		c.nextRead++
		req := kvraft.EncodeRead(c.nextRead, key)
		if v, ok := kvraft.Request(randomReplica(c.d), kvraft.ReqRead, opTimeout, req); ok {
			return string(v)
		}
	}
}

// write is one Put of the checker's sequence.
type write struct {
	key, val string
}

// Check is the checker's machine. It runs a fixed sequence of Puts, each value distinct, and
// after each one reads every key, by a Get through the log and by a Read through a read index,
// and panics unless both return the value of the latest Put to that key ("" before the first).
//
// That check is linearizability for these operations: the checker is the only client that
// writes these keys and it runs one operation at a time, so in any linearizable store each read
// returns the latest Put before it, which is the checker's own latest.
func Check(d Deployment) {
	if !WellFormed(d) {
		return
	}
	c := &client{d: d}
	keys := []string{"x", "y"}
	writes := []write{{"x", "1"}, {"y", "2"}, {"x", "3"}, {"y", "4"}}
	latest := make(map[string]string) // each key's latest Put's value
	for _, w := range writes {
		c.op(kvraft.OpPut, w.key, w.val)
		latest[w.key] = w.val
		for _, k := range keys {
			if c.op(kvraft.OpGet, k, "") != latest[k] {
				panic("kvsimple: a Get did not return the latest Put's value")
			}
			if c.read(k) != latest[k] {
				panic("kvsimple: a Read did not return the latest Put's value")
			}
		}
	}
}
