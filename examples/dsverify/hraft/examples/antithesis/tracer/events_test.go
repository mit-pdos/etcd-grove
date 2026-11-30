package tracer

import (
	"encoding/hex"
	"reflect"
	"testing"

	"github.com/hashicorp/raft"
	"github.com/hashicorp/raft/examples/antithesis/check"
	"github.com/hashicorp/raft/examples/antithesis/check/ndjson"
)

func hexed(es []check.Entry) []check.Entry {
	if es == nil {
		return nil
	}
	out := make([]check.Entry, len(es))
	for i, e := range es {
		if e.Type == "command" {
			e.Value = hex.EncodeToString([]byte(e.Value))
		}
		out[i] = e
	}
	return out
}

// TestEventsAsW: every event the tracer builds is what check/ndjson.Parse reads from its line (a
// command's value in hex, as the runner's dump writes it, and W): so the collector's checker on
// the typed events and TLC on the stream file see the same reports.
func TestEventsAsW(t *testing.T) {
	logs := []*raft.Log{
		{Index: 3, Term: 2, Type: raft.LogCommand, Data: []byte{0, 1, 0xff, 'a'}},
		{Index: 4, Term: 2, Type: raft.LogNoop},
		{Index: 5, Term: 3, Type: raft.LogConfiguration, Data: []byte{1}},
		{Index: 6, Term: 3, Type: raft.LogBarrier},
	}
	ae := &raft.AppendEntriesRequest{RPCHeader: raft.RPCHeader{ID: []byte("2")}, Term: 3, PrevLogEntry: 2,
		PrevLogTerm: 1, Entries: logs, LeaderCommitIndex: 2}
	hb := &raft.AppendEntriesRequest{Term: 3}
	rv := &raft.RequestVoteRequest{Term: 4, LastLogIndex: 6, LastLogTerm: 3, LeadershipTransfer: true}
	pv := &raft.RequestPreVoteRequest{Term: 5, LastLogIndex: 6, LastLogTerm: 3}
	evs := []*check.Event{
		evBoot(1, 0, "", 1, 1, 1),
		evBoot(7, 6, "raft2", 1, 9, 6),
		evStableSetU("CurrentTerm", 2),
		evStableSetU("LastVoteTerm", 2),
		evStableSetS("LastVoteCand", "raft1"),
		evLogStore(3, entriesOf(logs)),
		evLogDelete(4, 9, 1),
		evRole("leader"),
		evSend("append", "raft2", appendReq(ae)),
		evSend("heartbeat", "raft2", appendReq(hb)),
		evSend("vote", "raft3", voteReq(rv)),
		evSend("prevote", "raft3", preVoteReq(pv)),
		evSend("timeoutnow", "raft3", check.Req{}),
		evFail("append", "raft2", appendReq(ae)),
		evReturn("append", "raft2", appendReq(ae), appendResp(&raft.AppendEntriesResponse{Term: 3, Success: true, LastLog: 6})),
		evReturn("vote", "raft3", voteReq(rv), voteResp(4, true)),
		evReturn("timeoutnow", "raft3", check.Req{}, check.Resp{}),
		evRecv("append", "raft1", appendReq(ae)),
		evRecv("timeoutnow", "raft1", check.Req{}),
		evReply("append", "raft1", appendReq(ae), appendResp(&raft.AppendEntriesResponse{Term: 3, Success: false}), 2),
		evReply("prevote", "raft1", preVoteReq(pv), voteResp(5, false), 2),
		evReplyTN("raft1"),
		evApply(3, entryOf(logs[0]), 4),
	}
	del := evLogDelete(4, 9, 1)
	del.Has |= check.FCommit
	del.Commit = 3
	evs = append(evs, del)
	for i, ev := range evs {
		ev.Has |= check.FNode
		ev.Node = "raft1"
		h := *ev
		h.Entries = hexed(ev.Entries)
		h.Req.Entries = hexed(ev.Req.Entries)
		if e := hexed([]check.Entry{ev.Entry}); len(e) == 1 {
			h.Entry = e[0]
		}
		line := ndjson.Marshal(&h, 0, 0)
		got, err := ndjson.Parse(line)
		if err != nil {
			t.Fatalf("event %d: %s: %v", i, line, err)
		}
		if len(got.Entries) == 0 && len(h.Entries) == 0 {
			got.Entries, h.Entries = nil, nil
		}
		if len(got.Req.Entries) == 0 && len(h.Req.Entries) == 0 {
			got.Req.Entries, h.Req.Entries = nil, nil
		}
		if !reflect.DeepEqual(*got, h) {
			t.Errorf("event %d: %s\n got  %+v\n want %+v", i, line, *got, h)
		}
	}
}
