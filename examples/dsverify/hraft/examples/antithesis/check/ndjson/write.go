package ndjson

import (
	"encoding/json"

	"github.com/hashicorp/raft/examples/antithesis/check"
)

// Marshal is one report line (without its newline) in the format Parse reads: the event's present
// fields (Event.Has), plus `seq`/`k` if nonzero (fields the binding never reads).
func Marshal(ev *check.Event, seq, k int) []byte {
	o := map[string]any{}
	has := func(f uint32) bool { return ev.Has&f != 0 }
	str := func(f uint32, name, v string) {
		if has(f) {
			o[name] = v
		}
	}
	num := func(f uint32, name string, v int) {
		if has(f) {
			o[name] = v
		}
	}
	str(check.FE, "e", ev.E)
	str(check.FNode, "node", ev.Node)
	num(check.FTerm, "term", ev.Term)
	num(check.FVoteTerm, "voteTerm", ev.VoteTerm)
	str(check.FVoteFor, "voteFor", ev.VoteFor)
	num(check.FLastIndex, "lastIndex", ev.LastIndex)
	num(check.FLastTerm, "lastTerm", ev.LastTerm)
	num(check.FSnapIndex, "snapIndex", ev.SnapIndex)
	num(check.FSnapTerm, "snapTerm", ev.SnapTerm)
	num(check.FFirstIndex, "firstIndex", ev.FirstIndex)
	str(check.FKey, "key", ev.Key)
	if has(check.FValue) {
		if ev.Value.IsStr {
			o["value"] = ev.Value.Str
		} else {
			o["value"] = ev.Value.Int
		}
	}
	num(check.FFirst, "first", ev.First)
	if has(check.FEntries) {
		o["entries"] = entries(ev.Entries)
	}
	num(check.FFrom, "from", ev.From)
	num(check.FTo, "to", ev.To)
	str(check.FRole, "role", ev.Role)
	str(check.FKind, "kind", ev.Kind)
	str(check.FPeer, "peer", ev.Peer)
	str(check.FSrc, "src", ev.Src)
	if has(check.FReq) {
		r := map[string]any{}
		q := ev.Req
		qn := func(f uint32, name string, v int) {
			if q.Has&f != 0 {
				r[name] = v
			}
		}
		qn(check.QTerm, "term", q.Term)
		qn(check.QLastLogIndex, "lastLogIndex", q.LastLogIndex)
		qn(check.QLastLogTerm, "lastLogTerm", q.LastLogTerm)
		qn(check.QPrevLogIndex, "prevLogIndex", q.PrevLogIndex)
		qn(check.QPrevLogTerm, "prevLogTerm", q.PrevLogTerm)
		if q.Has&check.QEntries != 0 {
			r["entries"] = entries(q.Entries)
		}
		qn(check.QCommit, "commit", q.Commit)
		qn(check.QIndex, "index", q.Index)
		qn(check.QLastTerm, "lastTerm", q.LastTerm)
		o["req"] = r
	}
	if has(check.FResp) {
		r := map[string]any{}
		if ev.Resp.Has&check.RGranted != 0 {
			r["granted"] = ev.Resp.Granted
		}
		if ev.Resp.Has&check.RSuccess != 0 {
			r["success"] = ev.Resp.Success
		}
		if ev.Resp.Has&check.RTerm != 0 {
			r["term"] = ev.Resp.Term
		}
		o["resp"] = r
	}
	num(check.FCommit, "commit", ev.Commit)
	num(check.FIndex, "index", ev.Index)
	if has(check.FEntry) {
		o["entry"] = entry(ev.Entry)
	}
	if seq != 0 {
		o["seq"] = seq
	}
	if k != 0 {
		o["k"] = k
	}
	b, err := json.Marshal(o) // keys sorted, as their recorded streams
	if err != nil {
		panic(err)
	}
	return b
}

func entry(e check.Entry) map[string]any {
	return map[string]any{"term": e.Term, "type": e.Type, "value": e.Value}
}

func entries(es []check.Entry) []any {
	out := []any{}
	for _, e := range es {
		out = append(out, entry(e))
	}
	return out
}
