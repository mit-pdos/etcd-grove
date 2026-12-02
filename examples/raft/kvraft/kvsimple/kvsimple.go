// Package kvsimple is a small self-checking workload (scw, notes/scw.md) for raft: kvraft's
// replicas (the real raft, over TCP, their state in files), and a checker that writes a key and
// reads it back, panicking if the read does not return the write, while a goroutine of its own
// reconfigures the cluster at random. Its top-level theorem (notes/scw-raft-simple.md) says no
// machine of the deployment ever panics, so in particular the read returns the write.
//
// The deployment has two kinds of machine, each running one function of this package on the
// same Deployment value:
//
//   - Replica(d, i): kvraft's replica i+1 (kvraft.RunNode); its machine may crash and restart.
//   - Check(d): the checker.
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
	// others start outside it (the checker's reconfigurations may add them).
	Voters uint64
	// Dir is the directory each replica keeps its file in, on its own machine.
	Dir string
}

// WellFormed says whether every program can run on d: the addresses are valid and distinct,
// fewer than 2^32, and the initial voters 1..Voters among them (kvraft.ValidAddrs, which
// RunNode also checks); Dir is short enough for kvraft's file names (kvraft.MaxDirLen). Every
// program returns at once on a d that is not well formed.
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

// opTimeout is how long a request (propose, reconfigure) waits at one replica for an answer:
// kvraft.Request needs one, since a replica that is down or partitioned never answers.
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

// randomConfChange is a random configuration change: a ConfChangeV2 of one to three changes, each
// adding a voter, adding a learner or removing a replica (a random one of d's), with a random
// transition (automatic, or into a joint configuration left automatically or explicitly); or,
// one time in eight, the explicit leaving of a joint configuration (an empty ConfChangeV2).
// Raft refuses the ones it cannot apply.
func randomConfChange(d Deployment) *pb.ConfChangeV2 {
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

// propose runs the operation op (kvraft.EncodeOp) through raft's log and returns its answer,
// retrying at random replicas until one answers; op is the same at every retry, so it takes
// effect once (kvraft applies an operation's encoding once).
func propose(d Deployment, op []byte) string {
	for {
		if v, ok := kvraft.Request(randomReplica(d), kvraft.ReqPropose, opTimeout, op); ok {
			return string(v)
		}
	}
}

// reconfigure proposes one random membership change at a random replica, ignoring the answer.
func reconfigure(d Deployment) {
	kvraft.Request(randomReplica(d), kvraft.ReqConf, opTimeout, kvraft.PutConfChange(nil, randomConfChange(d)))
}

// put writes v at k (operation id 1: the checker's only Put).
func put(d Deployment, k, v string) {
	propose(d, kvraft.EncodeOp(1, kvraft.OpPut, k, v))
}

// get reads k through raft's log (operation id 2: the checker's only Get).
func get(d Deployment, k string) string {
	return propose(d, kvraft.EncodeOp(2, kvraft.OpGet, k, ""))
}

// Check is the checker's machine: while a goroutine of its own reconfigures the cluster forever,
// it writes "x" := "1", reads "x" back, and panics unless the read returns "1".
//
// That one comparison is a linearizability check: the checker is the only client that writes,
// and its Get starts after its Put has been answered, so a linearizable store returns "1".
func Check(d Deployment) {
	if !WellFormed(d) {
		return
	}
	go func() {
		for {
			reconfigure(d) // one random membership change, at a random replica
		}
	}()
	put(d, "x", "1")
	if get(d, "x") != "1" {
		panic("kvsimple: a Get did not return the value of the Put before it")
	}
}
