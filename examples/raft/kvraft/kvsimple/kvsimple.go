// Package kvsimple is a small self-checking workload (scw, notes/scw.md) for raft: kvraft's
// replicas (the real raft, over TCP, their state in files), and a checker that writes a key and
// reads it back, panicking if the read does not return the write, while a goroutine of its own
// forks, forever, a thread per random reconfiguration of the cluster. Its top-level theorem (notes/scw-raft-simple.md) says no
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
	"math/rand"
	"time"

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

// opTimeout is how long a request waits at one replica for an answer: kvraft.Request needs one,
// since a replica that is down or partitioned never answers.
const opTimeout = 300 * time.Millisecond

// addVoter, addLearner and remove are the steps of a configuration change: replica id made a
// voter, made a learner, or removed.
func addVoter(id uint64) *pb.ConfChangeSingle {
	return &pb.ConfChangeSingle{Type: pb.ConfChangeAddNode.Enum(), NodeId: new(id)}
}

func addLearner(id uint64) *pb.ConfChangeSingle {
	return &pb.ConfChangeSingle{Type: pb.ConfChangeAddLearnerNode.Enum(), NodeId: new(id)}
}

func remove(id uint64) *pb.ConfChangeSingle {
	return &pb.ConfChangeSingle{Type: pb.ConfChangeRemoveNode.Enum(), NodeId: new(id)}
}

// A configuration is one configuration change, and the replica to propose it at.
type configuration struct {
	to         string                  // the replica's address
	steps      []*pb.ConfChangeSingle  // the change's steps
	transition pb.ConfChangeTransition // automatic, joint left automatically, or joint left explicitly
}

// randomConfiguration is a random configuration change at a random replica: zero to three
// steps, each adding a voter or a learner or removing a replica (any replica id), at any replica,
// with any transition (no steps with the automatic transition leaves a joint configuration).
func randomConfiguration(d Deployment) configuration {
	n := len(d.Replicas)
	var c configuration
	c.to = d.Replicas[rand.Intn(n)]     // any replica
	for k := rand.Intn(4); k > 0; k-- { // zero to three steps
		id := uint64(rand.Intn(n)) + 1 // any replica's id
		switch rand.Intn(3) {          // any kind of step
		case 0:
			c.steps = append(c.steps, addVoter(id))
		case 1:
			c.steps = append(c.steps, addLearner(id))
		default:
			c.steps = append(c.steps, remove(id))
		}
	}
	// any transition; no steps with the automatic one leaves a joint configuration
	c.transition = pb.ConfChangeTransition(rand.Intn(3))
	return c
}

// reconfigure proposes c's change at c's replica, ignoring the answer.
func reconfigure(c configuration) {
	cc := &pb.ConfChangeV2{Transition: c.transition.Enum(), Changes: c.steps}
	kvraft.Request(c.to, kvraft.ReqConf, opTimeout, kvraft.PutConfChange(nil, cc))
}

// propose runs the operation op (kvraft.EncodeOp) through raft's log and returns its answer,
// retrying at random replicas until one answers; op is the same at every retry, so it takes
// effect once (kvraft applies an operation's encoding once).
func propose(d Deployment, op []byte) string {
	for {
		addr := d.Replicas[rand.Intn(len(d.Replicas))]
		if v, ok := kvraft.Request(addr, kvraft.ReqPropose, opTimeout, op); ok {
			return string(v)
		}
	}
}

// put writes v at k, at random replicas until one answers (operation id 1: the checker's only Put).
func put(d Deployment, k, v string) {
	propose(d, kvraft.EncodeOp(1, kvraft.OpPut, k, v))
}

// get reads k through raft's log, at random replicas until one answers (operation id 2: the
// checker's only Get).
func get(d Deployment, k string) string {
	return propose(d, kvraft.EncodeOp(2, kvraft.OpGet, k, ""))
}

// Check is the checker's machine: while a goroutine of its own forks, forever, a thread per
// random configuration change (so the changes run concurrently with each other), it writes
// "x" := "1", reads "x" back, and panics unless the read returns "1".
//
// That one comparison is a linearizability check: the checker is the only client that writes,
// and its Get starts after its Put has been answered, so a linearizable store returns "1".
func Check(d Deployment) {
	if !WellFormed(d) {
		return
	}
	go func() {
		for {
			go reconfigure(randomConfiguration(d))
		}
	}()
	put(d, "x", "1")
	if get(d, "x") != "1" {
		panic("kvsimple: a Get did not return the value of the Put before it")
	}
}
