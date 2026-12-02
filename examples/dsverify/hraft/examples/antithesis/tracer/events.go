package tracer

// The reports as typed events (check.Event, the checker's input; #68 H2: the collector checks
// them as they arrive, no text format on the verified path). Each builder sets the fields W's
// report has, with their bits in Has (Bad is always 0: every field is of the kind the binding
// reads), as check/ndjson.Parse would read W's JSON line (TestEventsAsW checks this).
//
//	boot         term, voteTerm, voteFor, firstIndex, lastIndex, lastTerm, snapIndex, snapTerm
//	stable.set   key, value                                     (before the write)
//	log.store    first, entries                                 (before the write)
//	log.delete   from, to, first[, commit]                      (before the write; W's applied is
//	                                                            dropped: the binding never reads it)
//	role         role
//	rpc.send     kind, peer, req
//	rpc.recv     kind, src, req                                 (append and timeoutnow requests; a
//	                                                            timeoutnow's just before its reply)
//	rpc.reply    kind, src, req, resp, commit                   (timeoutnow: no resp, no commit)
//	rpc.return   kind, peer, req, resp                          (before raft acts on the reply)
//	rpc.fail     kind, peer, req
//	fsm.apply    index, entry, commit                           (before the state machine applies it)
//
// (snap.store and the snapshot requests come with ScopeSnapshots: H4.) The node field is the
// Sink's. A number is a uint64 of raft's, as a Go int (int(x)): the collector checks every number
// is within the checker's bound before it takes a report.

import (
	"github.com/hashicorp/raft"
	"github.com/hashicorp/raft/examples/antithesis/check"
)

// ScopeSnapshots: stage H2 takes no snapshot (notes/hraft-antithesis-plan.md): the snapshot store
// is NoSnapshots (Create refuses), the transport neither sends nor accepts a snapshot request,
// and the orchestrator asks for none. H4 turns it on.
const ScopeSnapshots = false

// Name is the checker's name of driver server ID id ("k" is "raftk"), "" for "" (the model's Nil).
func Name(id string) string {
	if id == "" {
		return ""
	}
	return "raft" + id
}

// typeName is the report's name of an entry type (W's: the type's name without "Log", in lower
// case, "config" for a configuration).
func typeName(t raft.LogType) string {
	if t == raft.LogCommand {
		return "command"
	}
	if t == raft.LogNoop {
		return "noop"
	}
	if t == raft.LogBarrier {
		return "barrier"
	}
	if t == raft.LogConfiguration {
		return "config"
	}
	if t == raft.LogAddPeerDeprecated {
		return "addpeerdeprecated"
	}
	if t == raft.LogRemovePeerDeprecated {
		return "removepeerdeprecated"
	}
	return "unknown"
}

// entryOf is a log entry as reported: its term, its type, and its data if it is a command (W's
// value is the data in hex; here the data's bytes, which the stream's text form writes in hex:
// collector's dump).
func entryOf(l *raft.Log) check.Entry {
	v := ""
	if l.Type == raft.LogCommand {
		v = string(l.Data)
	}
	return check.Entry{Term: int(l.Term), Type: typeName(l.Type), Value: v}
}

// entriesOf is entryOf of each.
func entriesOf(logs []*raft.Log) []check.Entry {
	out := make([]check.Entry, 0, len(logs))
	for _, l := range logs {
		out = append(out, entryOf(l))
	}
	return out
}

func appendReq(a *raft.AppendEntriesRequest) check.Req {
	return check.Req{
		Has:  check.QTerm | check.QPrevLogIndex | check.QPrevLogTerm | check.QEntries | check.QCommit,
		Term: int(a.Term), PrevLogIndex: int(a.PrevLogEntry), PrevLogTerm: int(a.PrevLogTerm),
		Entries: entriesOf(a.Entries), Commit: int(a.LeaderCommitIndex),
	}
}

func voteReq(v *raft.RequestVoteRequest) check.Req {
	return check.Req{Has: check.QTerm | check.QLastLogIndex | check.QLastLogTerm,
		Term: int(v.Term), LastLogIndex: int(v.LastLogIndex), LastLogTerm: int(v.LastLogTerm)}
}

func preVoteReq(v *raft.RequestPreVoteRequest) check.Req {
	return check.Req{Has: check.QTerm | check.QLastLogIndex | check.QLastLogTerm,
		Term: int(v.Term), LastLogIndex: int(v.LastLogIndex), LastLogTerm: int(v.LastLogTerm)}
}

func appendResp(r *raft.AppendEntriesResponse) check.Resp {
	return check.Resp{Has: check.RTerm | check.RSuccess, Term: int(r.Term), Success: r.Success}
}

func voteResp(term uint64, granted bool) check.Resp {
	return check.Resp{Has: check.RTerm | check.RGranted, Term: int(term), Granted: granted}
}

// isHeartbeat is the sender's test for a heartbeat (W's, and the transport's on the receiving
// side; the kind matters only to the report).
func isHeartbeat(a *raft.AppendEntriesRequest) bool {
	return a.Term != 0 && a.PrevLogEntry == 0 && a.PrevLogTerm == 0 && len(a.Entries) == 0 && a.LeaderCommitIndex == 0
}

// ---- the events.

func evBoot(term, voteTerm uint64, voteFor string, first, last, lastTerm uint64) *check.Event {
	return &check.Event{
		Has: check.FE | check.FTerm | check.FVoteTerm | check.FVoteFor | check.FFirstIndex | check.FLastIndex |
			check.FLastTerm | check.FSnapIndex | check.FSnapTerm,
		E: "boot", Term: int(term), VoteTerm: int(voteTerm), VoteFor: voteFor,
		FirstIndex: int(first), LastIndex: int(last), LastTerm: int(lastTerm), SnapIndex: 0, SnapTerm: 0,
	}
}

func evStableSetU(key string, v uint64) *check.Event {
	return &check.Event{Has: check.FE | check.FKey | check.FValue, E: "stable.set", Key: key,
		Value: check.Scalar{IsStr: false, Str: "", Int: int(v)}}
}

func evStableSetS(key string, v string) *check.Event {
	return &check.Event{Has: check.FE | check.FKey | check.FValue, E: "stable.set", Key: key,
		Value: check.Scalar{IsStr: true, Str: v, Int: 0}}
}

func evLogStore(first uint64, es []check.Entry) *check.Event {
	return &check.Event{Has: check.FE | check.FFirst | check.FEntries, E: "log.store", First: int(first), Entries: es}
}

func evLogDelete(from, to, first uint64) *check.Event {
	return &check.Event{Has: check.FE | check.FFrom | check.FTo | check.FFirst, E: "log.delete",
		From: int(from), To: int(to), First: int(first)}
}

func evRole(role string) *check.Event {
	return &check.Event{Has: check.FE | check.FRole, E: "role", Role: role}
}

func evSend(kind, peer string, req check.Req) *check.Event {
	return &check.Event{Has: check.FE | check.FKind | check.FPeer | check.FReq, E: "rpc.send", Kind: kind, Peer: peer, Req: req}
}

func evFail(kind, peer string, req check.Req) *check.Event {
	return &check.Event{Has: check.FE | check.FKind | check.FPeer | check.FReq, E: "rpc.fail", Kind: kind, Peer: peer, Req: req}
}

func evReturn(kind, peer string, req check.Req, resp check.Resp) *check.Event {
	return &check.Event{Has: check.FE | check.FKind | check.FPeer | check.FReq | check.FResp, E: "rpc.return",
		Kind: kind, Peer: peer, Req: req, Resp: resp}
}

func evRecv(kind, src string, req check.Req) *check.Event {
	return &check.Event{Has: check.FE | check.FKind | check.FSrc | check.FReq, E: "rpc.recv", Kind: kind, Src: src, Req: req}
}

func evReply(kind, src string, req check.Req, resp check.Resp, commit uint64) *check.Event {
	return &check.Event{Has: check.FE | check.FKind | check.FSrc | check.FReq | check.FResp | check.FCommit,
		E: "rpc.reply", Kind: kind, Src: src, Req: req, Resp: resp, Commit: int(commit)}
}

// evReplyTN is a timeout-now's reply: no resp, no commit (W's).
func evReplyTN(src string) *check.Event {
	return &check.Event{Has: check.FE | check.FKind | check.FSrc | check.FReq, E: "rpc.reply", Kind: "timeoutnow",
		Src: src, Req: check.Req{}}
}

func evApply(index uint64, e check.Entry, commit uint64) *check.Event {
	return &check.Event{Has: check.FE | check.FIndex | check.FEntry | check.FCommit, E: "fsm.apply",
		Index: int(index), Entry: e, Commit: int(commit)}
}
