// Copyright 2026 The etcd Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

package raft

import (
	"fmt"
	"testing"

	pb "go.etcd.io/raft/v3/raftpb"
)

// readmeOrderCluster runs three RawNodes on MemoryStorages, each storage
// being its node's durable state. Every Ready is handled as the README's
// "Usage" section describes: step 1 writes the Entries first, then the
// HardState, then the Snapshot; step 2 sends the Messages once that is done;
// step 3 applies the CommittedEntries (recorded per node and index) and
// advances. When crashOnSnap is set, node 3 crashes on its next Ready that
// carries a snapshot, after writing its Entries and HardState and before
// writing the Snapshot (nothing of that Ready is sent or applied), and
// restarts with NewRawNode from its storage.
type readmeOrderCluster struct {
	t           *testing.T
	rn          map[uint64]*RawNode
	s           map[uint64]*MemoryStorage
	cut         map[uint64]bool
	applied     map[uint64]map[uint64]string
	crashOnSnap bool
	crashed     bool
	restartErr  any
}

func newReadmeOrderCluster(t *testing.T) *readmeOrderCluster {
	c := &readmeOrderCluster{
		t:       t,
		rn:      map[uint64]*RawNode{},
		s:       map[uint64]*MemoryStorage{},
		cut:     map[uint64]bool{},
		applied: map[uint64]map[uint64]string{},
	}
	for id := uint64(1); id <= 3; id++ {
		s := newTestMemoryStorage(withPeers(1, 2, 3))
		rn, err := NewRawNode(newTestConfig(id, 10, 1, s))
		if err != nil {
			t.Fatal(err)
		}
		c.rn[id], c.s[id], c.applied[id] = rn, s, map[uint64]string{}
	}
	return c
}

func (c *readmeOrderCluster) restart3() {
	defer func() {
		if p := recover(); p != nil {
			c.restartErr = p
			c.cut[3] = true
			delete(c.rn, 3)
		}
	}()
	rn, err := NewRawNode(newTestConfig(3, 10, 1, c.s[3]))
	if err != nil {
		c.t.Fatal(err)
	}
	c.rn[3] = rn
}

func (c *readmeOrderCluster) stabilize() {
	for busy := true; busy; {
		busy = false
		var msgs []*pb.Message
		for id := uint64(1); id <= 3; id++ {
			rn, ok := c.rn[id]
			if !ok || !rn.HasReady() {
				continue
			}
			busy = true
			rd := rn.Ready()
			s := c.s[id]
			// Step 1, in the README's order: Entries, HardState, Snapshot.
			if err := s.Append(rd.Entries); err != nil {
				c.t.Fatal(err)
			}
			if !IsEmptyHardState(rd.HardState) {
				if err := s.SetHardState(rd.HardState); err != nil {
					c.t.Fatal(err)
				}
			}
			if !IsEmptySnap(rd.Snapshot) {
				if id == 3 && c.crashOnSnap {
					c.crashOnSnap, c.crashed = false, true
					c.restart3()
					continue
				}
				if err := s.ApplySnapshot(rd.Snapshot); err != nil {
					c.t.Fatal(err)
				}
			}
			// Step 2.
			msgs = append(msgs, rd.Messages...)
			// Step 3.
			for _, e := range rd.CommittedEntries {
				c.applied[id][e.GetIndex()] = fmt.Sprintf("%d/%q", e.GetTerm(), e.GetData())
			}
			rn.Advance(rd)
		}
		for _, m := range msgs {
			if rn, ok := c.rn[m.GetTo()]; ok && !c.cut[m.GetFrom()] && !c.cut[m.GetTo()] {
				_ = rn.Step(m)
			}
		}
	}
}

// snapshotAndCatchUp3 makes node 1 (the leader) snapshot and compact its log
// at its applied index, reconnects node 3 and sets it to crash on the
// snapshot node 1 sends it.
func (c *readmeOrderCluster) snapshotAndCatchUp3() uint64 {
	ld := c.rn[1]
	ai := ld.raft.raftLog.applied
	if _, err := c.s[1].CreateSnapshot(ai, &pb.ConfState{Voters: []uint64{1, 2, 3}}, []byte("state")); err != nil {
		c.t.Fatal(err)
	}
	if err := c.s[1].Compact(ai); err != nil {
		c.t.Fatal(err)
	}
	c.cut[3] = false
	c.crashOnSnap = true
	for i := 0; i < 5 && !c.crashed; i++ {
		ld.Tick()
		c.stabilize()
	}
	if !c.crashed {
		c.t.Fatal("node 3 got no snapshot")
	}
	return ai
}

// TestReadmeOrderSnapshotCrashAppliesUncommittedEntries: node 3 leads term 1,
// is cut off and appends entries no other node has (indexes 2 to 9, never
// committed). Node 1 leads term 2, commits its empty entry and four proposals
// at indexes 2 to 6, snapshots at 6 and sends node 3 the snapshot. Node 3
// writes the Ready's HardState (commit 6) and crashes before writing the
// snapshot; at restart its log still holds its own term-1 entries up to 9,
// and node 3 must not apply any of them.
func TestReadmeOrderSnapshotCrashAppliesUncommittedEntries(t *testing.T) {
	c := newReadmeOrderCluster(t)
	if err := c.rn[3].Campaign(); err != nil {
		t.Fatal(err)
	}
	c.stabilize()
	c.cut[3] = true
	for i := 0; i < 8; i++ {
		_ = c.rn[3].Propose([]byte(fmt.Sprintf("uncommitted%d", i)))
		c.stabilize()
	}
	if err := c.rn[1].Campaign(); err != nil {
		t.Fatal(err)
	}
	c.stabilize()
	for i := 0; i < 4; i++ {
		_ = c.rn[1].Propose([]byte(fmt.Sprintf("committed%d", i)))
		c.stabilize()
	}
	ai := c.snapshotAndCatchUp3()
	if c.restartErr != nil {
		t.Fatalf("node 3's restart panicked: %v", c.restartErr)
	}
	c.stabilize()
	for i := uint64(1); i <= ai; i++ {
		if a, b := c.applied[1][i], c.applied[3][i]; b != "" && a != b {
			t.Errorf("index %d: node 1 applied %s, node 3 applied %s", i, a, b)
		}
	}
}

// TestReadmeOrderSnapshotCrashRestartPanics: node 3 is cut off while node 1
// commits five proposals at indexes 2 to 6, snapshots at 6 and sends node 3 the
// snapshot. Node 3 writes the Ready's HardState (commit 6) and crashes before
// writing the snapshot; at restart its log ends at index 1.
func TestReadmeOrderSnapshotCrashRestartPanics(t *testing.T) {
	c := newReadmeOrderCluster(t)
	if err := c.rn[1].Campaign(); err != nil {
		t.Fatal(err)
	}
	c.stabilize()
	c.cut[3] = true
	for i := 0; i < 5; i++ {
		_ = c.rn[1].Propose([]byte(fmt.Sprintf("committed%d", i)))
		c.stabilize()
	}
	c.snapshotAndCatchUp3()
	if c.restartErr != nil {
		t.Fatalf("node 3's restart panicked: %v", c.restartErr)
	}
}
