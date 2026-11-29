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
	"testing"

	pb "go.etcd.io/raft/v3/raftpb"
)

// TestPreVoteRejectAfterCrashBetweenEntriesAndHardState runs three RawNodes
// with PreVote, each starting at term 0 with voters {1, 2, 3} in its storage.
// Each application handles a Ready as the README describes: step 1 writes the
// Entries first, then the HardState; step 2 sends the Messages only once the
// HardState is durable. A node's MemoryStorage is its durable state.
//
// Node 3's first Ready raises its term from 0 to 1 and carries the leader's
// entry 1@1. Node 3 crashes after writing the entry and before writing the
// HardState (nothing of that Ready was sent), and restarts from its storage:
// term 0, last entry 1@1. A pre-candidate whose log is behind then sends it a
// MsgPreVote, which node 3 must reject without crashing.
func TestPreVoteRejectAfterCrashBetweenEntriesAndHardState(t *testing.T) {
	cfg := func(id uint64, s *MemoryStorage) *Config {
		c := newTestConfig(id, 10, 1, s)
		c.PreVote = true
		return c
	}
	type member struct {
		rn *RawNode
		s  *MemoryStorage
	}
	ms := map[uint64]*member{}
	for id := uint64(1); id <= 3; id++ {
		s := newTestMemoryStorage(withPeers(1, 2, 3))
		rn, err := NewRawNode(cfg(id, s))
		if err != nil {
			t.Fatal(err)
		}
		ms[id] = &member{rn: rn, s: s}
	}
	var net []*pb.Message
	// handle one Ready of node id as the README describes
	ready := func(id uint64) {
		m := ms[id]
		rd := m.rn.Ready()
		if err := m.s.Append(rd.Entries); err != nil {
			t.Fatal(err)
		}
		if !IsEmptyHardState(rd.HardState) {
			if err := m.s.SetHardState(rd.HardState); err != nil {
				t.Fatal(err)
			}
		}
		net = append(net, rd.Messages...)
		m.rn.Advance(rd)
	}
	// deliver the queued messages addressed to `to`, drop the others
	deliverTo := func(to uint64) {
		msgs := net
		net = nil
		for _, m := range msgs {
			if m.GetTo() == to {
				_ = ms[to].rn.Step(m)
			}
		}
	}

	// 1. Node 1 wins term 1 with node 2's votes; node 3 hears nothing.
	if err := ms[1].rn.Campaign(); err != nil {
		t.Fatal(err)
	}
	ready(1) // MsgPreVote
	deliverTo(2)
	ready(2) // MsgPreVoteResp
	deliverTo(1)
	ready(1) // term 1, MsgVote
	deliverTo(2)
	ready(2) // MsgVoteResp
	deliverTo(1)
	ready(1) // leader: entry 1@1, MsgApp
	if st := ms[1].rn.Status(); st.RaftState != StateLeader {
		t.Fatalf("node 1 is %v, want leader", st.RaftState)
	}

	// 2. Node 3 gets the MsgApp: its Ready raises the term 0 -> 1 and carries
	// entry 1@1. It crashes after writing the entry, before the HardState.
	deliverTo(3)
	rd := ms[3].rn.Ready()
	if rd.HardState.GetTerm() != 1 || len(rd.Entries) != 1 {
		t.Fatalf("node 3's Ready: HardState %v, %d entries", rd.HardState, len(rd.Entries))
	}
	if err := ms[3].s.Append(rd.Entries); err != nil {
		t.Fatal(err)
	}
	// crash: the HardState is not written, no message is sent
	rn3, err := NewRawNode(cfg(3, ms[3].s))
	if err != nil {
		t.Fatal(err)
	}
	ms[3].rn = rn3
	net = nil

	// 3. Node 2 (term 1, empty log) pre-campaigns. Node 3's log is ahead, so
	// it rejects the MsgPreVote.
	if err := ms[2].rn.Campaign(); err != nil {
		t.Fatal(err)
	}
	ready(2)
	func() {
		defer func() {
			if r := recover(); r != nil {
				t.Fatalf("node 3 panicked rejecting a MsgPreVote: %v", r)
			}
		}()
		deliverTo(3)
	}()
	ready(3)
	for _, m := range net {
		if m.GetType() == pb.MsgPreVoteResp && !m.GetReject() {
			t.Errorf("node 3 granted a pre-vote to a candidate whose log is behind")
		}
	}
}
