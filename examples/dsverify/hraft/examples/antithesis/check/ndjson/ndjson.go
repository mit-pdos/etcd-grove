// Package ndjson reads a stream of hashicorp/raft reports (one JSON object per line, as
// antithesis-fm/tracekit/go/sink.go writes them: `{"e":"stable.set","node":"raft1","seq":..,
// "k":..,...}`) into check.Events, as TraceKit's stream operator (antithesis-fm/tracekit/stream/
// TraceKit.java) turns each line into a TLA+ record: objects are records, arrays sequences, numbers
// integers (Gson's getAsInt: truncated to 32 bits), strings strings, null "".
//
// Not part of what a closed theorem's program runs (its harness builds the events in memory).
package ndjson

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"math/big"
	"os"
	"strings"

	"github.com/hashicorp/raft/examples/antithesis/check"
)

// ReadFile reads a stream file.
func ReadFile(path string) ([]*check.Event, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	return Read(f)
}

// ReadAll is Read.
func ReadAll(r io.Reader) ([]*check.Event, error) { return Read(r) }

// Read reads a stream: one event per non-blank line.
func Read(r io.Reader) ([]*check.Event, error) {
	var out []*check.Event
	sc := bufio.NewScanner(r)
	sc.Buffer(make([]byte, 1<<20), 1<<28)
	for sc.Scan() {
		line := sc.Bytes()
		if len(bytes.TrimSpace(line)) == 0 {
			continue
		}
		ev, err := Parse(line)
		if err != nil {
			return nil, fmt.Errorf("line %d: %w", len(out)+1, err)
		}
		out = append(out, ev)
	}
	return out, sc.Err()
}

// kind is a JSON value's kind as TraceKit.java maps it.
type kind int

const (
	kStr kind = iota // a string, or null ("")
	kInt
	kBool
	kRec
	kSeq
)

func kindOf(raw json.RawMessage) kind {
	t := strings.TrimSpace(string(raw))
	if t == "" {
		return kStr
	}
	switch t[0] {
	case '{':
		return kRec
	case '[':
		return kSeq
	case 't', 'f':
		return kBool
	case 'n', '"':
		return kStr
	}
	return kInt
}

// gsonInt is Gson's JsonPrimitive.getAsInt on a number: Integer.parseInt, else
// (int) Long.parseLong, else new BigDecimal(s).intValue() (truncated toward zero, low 32 bits).
func gsonInt(text string) int {
	r, ok := new(big.Rat).SetString(text)
	if !ok {
		return 0
	}
	q := new(big.Int).Quo(r.Num(), r.Denom())
	low := new(big.Int).Mod(q, new(big.Int).Lsh(big.NewInt(1), 32))
	return int(int32(uint32(low.Uint64())))
}

type parser struct{}

func (parser) str(raw json.RawMessage) (string, bool) {
	if kindOf(raw) != kStr {
		return "", false
	}
	if strings.TrimSpace(string(raw)) == "null" {
		return "", true
	}
	var s string
	if err := json.Unmarshal(raw, &s); err != nil {
		return "", false
	}
	return s, true
}

func (parser) int(raw json.RawMessage) (int, bool) {
	if kindOf(raw) != kInt {
		return 0, false
	}
	return gsonInt(strings.TrimSpace(string(raw))), true
}

func (parser) bool(raw json.RawMessage) (bool, bool) {
	if kindOf(raw) != kBool {
		return false, false
	}
	var b bool
	if err := json.Unmarshal(raw, &b); err != nil {
		return false, false
	}
	return b, true
}

func (p parser) obj(raw json.RawMessage) (map[string]json.RawMessage, bool) {
	if kindOf(raw) != kRec {
		return nil, false
	}
	var o map[string]json.RawMessage
	if err := json.Unmarshal(raw, &o); err != nil || o == nil {
		return nil, false
	}
	return o, true
}

// entry is an entry record `{term, type, value}` (exactly these fields, of these kinds).
func (p parser) entry(raw json.RawMessage) (check.Entry, bool) {
	o, ok := p.obj(raw)
	if !ok || len(o) != 3 {
		return check.Entry{}, false
	}
	var e check.Entry
	var ok1, ok2, ok3 bool
	if r, has := o["term"]; has {
		e.Term, ok1 = p.int(r)
	}
	if r, has := o["type"]; has {
		e.Type, ok2 = p.str(r)
	}
	if r, has := o["value"]; has {
		e.Value, ok3 = p.str(r)
	}
	return e, ok1 && ok2 && ok3
}

func (p parser) entries(raw json.RawMessage) ([]check.Entry, bool) {
	if kindOf(raw) != kSeq {
		return nil, false
	}
	var arr []json.RawMessage
	if err := json.Unmarshal(raw, &arr); err != nil {
		return nil, false
	}
	out := []check.Entry{}
	for _, r := range arr {
		e, ok := p.entry(r)
		if !ok {
			return nil, false
		}
		out = append(out, e)
	}
	return out, true
}

// Parse reads one line. A line that is not a JSON object is an error; a field of a kind the
// binding cannot read where it reads it is marked bad (Event.Bad), an evaluation error when the
// checker reads it.
func Parse(line []byte) (*check.Event, error) {
	var obj map[string]json.RawMessage
	d := json.NewDecoder(bytes.NewReader(line))
	if err := d.Decode(&obj); err != nil {
		return nil, err
	}
	if obj == nil {
		return nil, fmt.Errorf("not a JSON object")
	}
	ev := &check.Event{}
	var p parser
	for name, raw := range obj {
		var bit uint32
		ok := true
		switch name {
		case "e":
			bit = check.FE
			ev.E, ok = p.str(raw)
		case "node":
			bit = check.FNode
			ev.Node, ok = p.str(raw)
		case "term":
			bit = check.FTerm
			ev.Term, ok = p.int(raw)
		case "voteTerm":
			bit = check.FVoteTerm
			ev.VoteTerm, ok = p.int(raw)
		case "voteFor":
			bit = check.FVoteFor
			ev.VoteFor, ok = p.str(raw)
		case "lastIndex":
			bit = check.FLastIndex
			ev.LastIndex, ok = p.int(raw)
		case "lastTerm":
			bit = check.FLastTerm
			ev.LastTerm, ok = p.int(raw)
		case "snapIndex":
			bit = check.FSnapIndex
			ev.SnapIndex, ok = p.int(raw)
		case "snapTerm":
			bit = check.FSnapTerm
			ev.SnapTerm, ok = p.int(raw)
		case "firstIndex":
			bit = check.FFirstIndex
			ev.FirstIndex, ok = p.int(raw)
		case "key":
			bit = check.FKey
			ev.Key, ok = p.str(raw)
		case "value":
			bit = check.FValue
			switch kindOf(raw) {
			case kInt:
				ev.Value.Int, ok = p.int(raw)
			case kStr:
				ev.Value.IsStr = true
				ev.Value.Str, ok = p.str(raw)
			default:
				ok = false
			}
		case "first":
			bit = check.FFirst
			ev.First, ok = p.int(raw)
		case "entries":
			bit = check.FEntries
			ev.Entries, ok = p.entries(raw)
		case "from":
			bit = check.FFrom
			ev.From, ok = p.int(raw)
		case "to":
			bit = check.FTo
			ev.To, ok = p.int(raw)
		case "role":
			bit = check.FRole
			ev.Role, ok = p.str(raw)
		case "kind":
			bit = check.FKind
			ev.Kind, ok = p.str(raw)
		case "peer":
			bit = check.FPeer
			ev.Peer, ok = p.str(raw)
		case "src":
			bit = check.FSrc
			ev.Src, ok = p.str(raw)
		case "req":
			bit = check.FReq
			ev.Req, ok = p.req(raw)
		case "resp":
			bit = check.FResp
			ev.Resp, ok = p.resp(raw)
		case "commit":
			bit = check.FCommit
			ev.Commit, ok = p.int(raw)
		case "index":
			bit = check.FIndex
			ev.Index, ok = p.int(raw)
		case "entry":
			bit = check.FEntry
			ev.Entry, ok = p.entry(raw)
		default:
			continue
		}
		ev.Has |= bit
		if !ok {
			ev.Bad |= bit
		}
	}
	return ev, nil
}

func (p parser) req(raw json.RawMessage) (check.Req, bool) {
	var r check.Req
	o, ok := p.obj(raw)
	if !ok {
		return r, false
	}
	for name, v := range o {
		var bit uint32
		ok := true
		switch name {
		case "term":
			bit = check.QTerm
			r.Term, ok = p.int(v)
		case "lastLogIndex":
			bit = check.QLastLogIndex
			r.LastLogIndex, ok = p.int(v)
		case "lastLogTerm":
			bit = check.QLastLogTerm
			r.LastLogTerm, ok = p.int(v)
		case "prevLogIndex":
			bit = check.QPrevLogIndex
			r.PrevLogIndex, ok = p.int(v)
		case "prevLogTerm":
			bit = check.QPrevLogTerm
			r.PrevLogTerm, ok = p.int(v)
		case "entries":
			bit = check.QEntries
			r.Entries, ok = p.entries(v)
		case "commit":
			bit = check.QCommit
			r.Commit, ok = p.int(v)
		case "index":
			bit = check.QIndex
			r.Index, ok = p.int(v)
		case "lastTerm":
			bit = check.QLastTerm
			r.LastTerm, ok = p.int(v)
		default:
			continue
		}
		r.Has |= bit
		if !ok {
			r.Bad |= bit
		}
	}
	return r, true
}

func (p parser) resp(raw json.RawMessage) (check.Resp, bool) {
	var r check.Resp
	o, ok := p.obj(raw)
	if !ok {
		return r, false
	}
	for name, v := range o {
		var bit uint32
		ok := true
		switch name {
		case "granted":
			bit = check.RGranted
			r.Granted, ok = p.bool(v)
		case "success":
			bit = check.RSuccess
			r.Success, ok = p.bool(v)
		case "term":
			bit = check.RTerm
			r.Term, ok = p.int(v)
		default:
			continue
		}
		r.Has |= bit
		if !ok {
			r.Bad |= bit
		}
	}
	return r, true
}
