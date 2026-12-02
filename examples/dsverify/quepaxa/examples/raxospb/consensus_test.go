package raxospb

// Checks the Lean wire models of the six messages of QuePaxa's Consensus gRPC service
// (Dsverify/Proof/raxos/replica/src/PerTypeConsensus.lean: ProposerMessage, DecideRequest and Decisions
// as requests, RecorderResponse, DecideResponse and Empty as replies) against protobuf-go and grpc-go's
// proto codec. The values (PM, Prop', DSlot, Batch, RR, RRProp) and their encodings (encPM, encRR,
// encDReq, encDResp, encDecs, encEmpty) transcribe Dsverify/Proof/raxos/Msg.lean one for one; each
// instance's wireLen is the length of its encoding. For random values (every int64 field zero, small,
// negative or extreme; every repeated field empty or not, strings empty or not; the optional
// sub-messages P, F, M absent or present) the tests compare:
//
//   - proto.Size and proto.Marshal of the Go message holding the value (no unknown fields at any
//     level: what every instance's send holds) with enc*'s length and bytes (wireLen);
//   - the round trip through grpc's proto codec (encoding.GetCodecV2("proto"), what grpc's Invoke and
//     the server's handlers use) with the value: the decoded message holds the value, with no unknown
//     fields at any level, an absent sub-message nil, and a repeated field with no element nil (what
//     each instance's store tree builds and its recv describes).
//
// And proto.Marshal fails on a string that is not valid UTF-8 (grpc's Invoke then fails with an
// error: such a message is never delivered).

import (
	"bytes"
	"math"
	"math/rand"
	"slices"
	"testing"

	"google.golang.org/grpc/encoding"
	_ "google.golang.org/grpc/encoding/proto"
	"google.golang.org/grpc/mem"
	"google.golang.org/protobuf/proto"
	raxos "raxos/replica/src"
)

// The Lean values.
type batchV struct {
	id     string
	sender int64
	cmds   []string
}
type dslotV struct {
	index    int64
	ids      []string
	proposer int64
}
type propV struct {
	prio, pid, tid int64
	ids            []string
	batches        []batchV
}
type pmV struct {
	sender, index int64
	p             *propV
	s             int64
	slots         []dslotV
}
type rrPropV struct {
	prio, pid, tid int64
	ids            []string
}
type rrV struct {
	s        int64
	f, m     *rrPropV
	notFound bool
}

// The Lean encodings.
func encSingle(m string) []byte { return fStr(1, m) }

func encBatch(b batchV) []byte {
	out := fVarint(1, b.sender)
	for _, m := range b.cmds {
		out = append(out, fBytes(2, encSingle(m))...)
	}
	return append(out, fStr(3, b.id)...)
}

func encDSlot(d dslotV) []byte {
	out := fVarint(1, d.index)
	out = append(out, fStrs(2, d.ids)...)
	return append(out, fVarint(3, d.proposer)...)
}

func encProp(p propV) []byte {
	out := fVarint(1, p.prio)
	out = append(out, fVarint(2, p.pid)...)
	out = append(out, fVarint(3, p.tid)...)
	out = append(out, fStrs(4, p.ids)...)
	for _, b := range p.batches {
		out = append(out, fBytes(5, encBatch(b))...)
	}
	return out
}

func encPM(m pmV) []byte {
	out := fVarint(1, m.sender)
	out = append(out, fVarint(2, m.index)...)
	if m.p != nil {
		out = append(out, fBytes(3, encProp(*m.p))...)
	}
	out = append(out, fVarint(4, m.s)...)
	for _, d := range m.slots {
		out = append(out, fBytes(5, encDSlot(d))...)
	}
	return out
}

func encRRProp(p rrPropV) []byte {
	out := fVarint(1, p.prio)
	out = append(out, fVarint(2, p.pid)...)
	out = append(out, fVarint(3, p.tid)...)
	return append(out, fStrs(4, p.ids)...)
}

func encRR(r rrV) []byte {
	out := fVarint(1, r.s)
	if r.f != nil {
		out = append(out, fBytes(2, encRRProp(*r.f))...)
	}
	if r.m != nil {
		out = append(out, fBytes(3, encRRProp(*r.m))...)
	}
	return append(out, fBool(4, r.notFound)...)
}

func encDReq(ids []string) []byte { return fStrs(1, ids) }

func encDResp(bs []batchV) []byte {
	var out []byte
	for _, b := range bs {
		out = append(out, fBytes(1, encBatch(b))...)
	}
	return out
}

func encDecs(ds []dslotV) []byte {
	var out []byte
	for _, d := range ds {
		out = append(out, fBytes(5, encDSlot(d))...)
	}
	return out
}

// ---- random values ----

func ri(r *rand.Rand) int64 {
	switch r.Intn(6) {
	case 0:
		return math.MinInt64
	case 1:
		return math.MaxInt64
	case 2:
		return -1 - int64(r.Intn(1000))
	}
	return int64(rval(r))
}

func rstrs(r *rand.Rand) []string {
	var ss []string
	for k := r.Intn(4); k > 0; k-- {
		ss = append(ss, rstr(r))
	}
	return ss
}

func rbatch(r *rand.Rand) batchV { return batchV{id: rstr(r), sender: ri(r), cmds: rstrs(r)} }

func rbatches(r *rand.Rand) []batchV {
	var bs []batchV
	for k := r.Intn(4); k > 0; k-- {
		bs = append(bs, rbatch(r))
	}
	return bs
}

func rslots(r *rand.Rand) []dslotV {
	var ds []dslotV
	for k := r.Intn(4); k > 0; k-- {
		ds = append(ds, dslotV{index: ri(r), ids: rstrs(r), proposer: ri(r)})
	}
	return ds
}

func rpm(r *rand.Rand) pmV {
	m := pmV{sender: ri(r), index: ri(r), s: ri(r), slots: rslots(r)}
	if r.Intn(3) != 0 {
		m.p = &propV{prio: ri(r), pid: ri(r), tid: ri(r), ids: rstrs(r), batches: rbatches(r)}
	}
	return m
}

func rrprop(r *rand.Rand) *rrPropV {
	if r.Intn(3) == 0 {
		return nil
	}
	return &rrPropV{prio: ri(r), pid: ri(r), tid: ri(r), ids: rstrs(r)}
}

func rrr(r *rand.Rand) rrV {
	return rrV{s: ri(r), f: rrprop(r), m: rrprop(r), notFound: r.Intn(2) == 0}
}

// ---- values as Go messages, and back ----

func pmToGo(m pmV) *raxos.ProposerMessage {
	g := &raxos.ProposerMessage{Sender: m.sender, Index: m.index, S: m.s}
	if p := m.p; p != nil {
		gp := &raxos.ProposerMessage_Proposal{Priority: p.prio, ProposerId: p.pid, ThreadId: p.tid, Ids: p.ids}
		for _, b := range p.batches {
			gb := &raxos.ProposerMessage_ClientBatch{Sender: b.sender, Id: b.id}
			for _, c := range b.cmds {
				gb.Messages = append(gb.Messages, &raxos.ProposerMessage_ClientBatch_SingleMessage{Message: c})
			}
			gp.ClientBatches = append(gp.ClientBatches, gb)
		}
		g.P = gp
	}
	for _, d := range m.slots {
		g.DecidedSlots = append(g.DecidedSlots, &raxos.ProposerMessage_DecidedSlot{Index: d.index, Ids: d.ids, Proposer: d.proposer})
	}
	return g
}

func rrPropToGo(p *rrPropV) *raxos.RecorderResponse_Proposal {
	if p == nil {
		return nil
	}
	return &raxos.RecorderResponse_Proposal{Priority: p.prio, ProposerId: p.pid, ThreadId: p.tid, Ids: p.ids}
}

func rrToGo(r rrV) *raxos.RecorderResponse {
	return &raxos.RecorderResponse{S: r.s, F: rrPropToGo(r.f), M: rrPropToGo(r.m), ClientBatchesNotFound: r.notFound}
}

func dRespToGo(bs []batchV) *raxos.DecideResponse {
	g := &raxos.DecideResponse{}
	for _, b := range bs {
		gb := &raxos.DecideResponse_ClientBatch{Sender: b.sender, Id: b.id}
		for _, c := range b.cmds {
			gb.Messages = append(gb.Messages, &raxos.DecideResponse_ClientBatch_SingleMessage{Message: c})
		}
		g.ClientBatches = append(g.ClientBatches, gb)
	}
	return g
}

func decsToGo(ds []dslotV) *raxos.Decisions {
	g := &raxos.Decisions{}
	for _, d := range ds {
		g.DecidedSlots = append(g.DecidedSlots, &raxos.Decisions_DecidedSlot{Index: d.index, Ids: d.ids, Proposer: d.proposer})
	}
	return g
}

// noUF: the message and every message inside it has no unknown fields.
func noUF(m proto.Message) bool {
	if len(m.ProtoReflect().GetUnknown()) != 0 {
		return false
	}
	switch g := m.(type) {
	case *raxos.ProposerMessage:
		if g.P != nil && !noUF(g.P) {
			return false
		}
		for _, d := range g.DecidedSlots {
			if !noUF(d) {
				return false
			}
		}
	case *raxos.ProposerMessage_Proposal:
		for _, b := range g.ClientBatches {
			if !noUF(b) {
				return false
			}
		}
	case *raxos.ProposerMessage_ClientBatch:
		for _, s := range g.Messages {
			if !noUF(s) {
				return false
			}
		}
	case *raxos.RecorderResponse:
		if (g.F != nil && !noUF(g.F)) || (g.M != nil && !noUF(g.M)) {
			return false
		}
	case *raxos.DecideResponse:
		for _, b := range g.ClientBatches {
			if !noUF(b) {
				return false
			}
		}
	case *raxos.DecideResponse_ClientBatch:
		for _, s := range g.Messages {
			if !noUF(s) {
				return false
			}
		}
	case *raxos.Decisions:
		for _, d := range g.DecidedSlots {
			if !noUF(d) {
				return false
			}
		}
	}
	return true
}

// norm is a []string as the decoder leaves it: nil if empty.
func norm(ss []string) []string {
	if len(ss) == 0 {
		return nil
	}
	return ss
}

// sameStrs compares a decoded repeated string field (nil if no element) with the value's.
func sameStrs(got, want []string) bool {
	return slices.Equal(got, want) && (len(want) != 0 || got == nil)
}

func sameBatchPM(g *raxos.ProposerMessage_ClientBatch, b batchV) bool {
	if g == nil || g.Sender != b.sender || g.Id != b.id || len(g.Messages) != len(b.cmds) ||
		(len(b.cmds) == 0 && g.Messages != nil) {
		return false
	}
	for i, c := range b.cmds {
		if g.Messages[i] == nil || g.Messages[i].Message != c {
			return false
		}
	}
	return true
}

func sameBatchDR(g *raxos.DecideResponse_ClientBatch, b batchV) bool {
	if g == nil || g.Sender != b.sender || g.Id != b.id || len(g.Messages) != len(b.cmds) ||
		(len(b.cmds) == 0 && g.Messages != nil) {
		return false
	}
	for i, c := range b.cmds {
		if g.Messages[i] == nil || g.Messages[i].Message != c {
			return false
		}
	}
	return true
}

func samePM(g *raxos.ProposerMessage, m pmV) bool {
	if g.Sender != m.sender || g.Index != m.index || g.S != m.s || (g.P == nil) != (m.p == nil) ||
		len(g.DecidedSlots) != len(m.slots) || (len(m.slots) == 0 && g.DecidedSlots != nil) {
		return false
	}
	if p := m.p; p != nil {
		gp := g.P
		if gp.Priority != p.prio || gp.ProposerId != p.pid || gp.ThreadId != p.tid || !sameStrs(gp.Ids, norm(p.ids)) ||
			len(gp.ClientBatches) != len(p.batches) || (len(p.batches) == 0 && gp.ClientBatches != nil) {
			return false
		}
		for i, b := range p.batches {
			if !sameBatchPM(gp.ClientBatches[i], b) {
				return false
			}
		}
	}
	for i, d := range m.slots {
		gd := g.DecidedSlots[i]
		if gd == nil || gd.Index != d.index || gd.Proposer != d.proposer || !sameStrs(gd.Ids, norm(d.ids)) {
			return false
		}
	}
	return true
}

func sameRRProp(g *raxos.RecorderResponse_Proposal, p *rrPropV) bool {
	if (g == nil) != (p == nil) {
		return false
	}
	return p == nil || (g.Priority == p.prio && g.ProposerId == p.pid && g.ThreadId == p.tid && sameStrs(g.Ids, norm(p.ids)))
}

func sameRR(g *raxos.RecorderResponse, r rrV) bool {
	return g.S == r.s && g.ClientBatchesNotFound == r.notFound && sameRRProp(g.F, r.f) && sameRRProp(g.M, r.m)
}

// ---- the checks ----

var codec = encoding.GetCodecV2("proto")

// wire checks proto.Size and proto.Marshal of g against enc, and grpc's codec round trip into a
// fresh message of g's type (blank), returned.
func wire[T proto.Message](t *testing.T, g T, enc []byte, blank T) T {
	t.Helper()
	if got := proto.Size(g); got != len(enc) {
		t.Fatalf("proto.Size %d, wireLen %d (%T)", got, len(enc), g)
	}
	got, err := proto.Marshal(g)
	if err != nil || !bytes.Equal(got, enc) {
		t.Fatalf("proto.Marshal %x (%v), enc %x (%T)", got, err, enc, g)
	}
	bs, err := codec.Marshal(g)
	if err != nil {
		t.Fatalf("codec.Marshal: %v", err)
	}
	if !bytes.Equal(bs.Materialize(), enc) {
		t.Fatalf("codec.Marshal %x, enc %x", bs.Materialize(), enc)
	}
	if err := codec.Unmarshal(mem.BufferSlice{mem.SliceBuffer(enc)}, blank); err != nil {
		t.Fatalf("codec.Unmarshal: %v", err)
	}
	if !noUF(blank) {
		t.Fatalf("decoded %T has unknown fields", blank)
	}
	return blank
}

func TestConsensusWire(t *testing.T) {
	r := rand.New(rand.NewSource(3))
	for i := 0; i < 100000; i++ {
		m := rpm(r)
		if d := wire(t, pmToGo(m), encPM(m), &raxos.ProposerMessage{}); !samePM(d, m) {
			t.Fatalf("ProposerMessage round trip: %+v", m)
		}
		ids := rstrs(r)
		if d := wire(t, &raxos.DecideRequest{Ids: ids}, encDReq(ids), &raxos.DecideRequest{}); !sameStrs(d.Ids, norm(ids)) {
			t.Fatalf("DecideRequest round trip: %q", ids)
		}
		ds := rslots(r)
		d := wire(t, decsToGo(ds), encDecs(ds), &raxos.Decisions{})
		if len(d.DecidedSlots) != len(ds) || (len(ds) == 0 && d.DecidedSlots != nil) {
			t.Fatalf("Decisions round trip: %+v", ds)
		}
		for j, s := range ds {
			g := d.DecidedSlots[j]
			if g == nil || g.Index != s.index || g.Proposer != s.proposer || !sameStrs(g.Ids, norm(s.ids)) {
				t.Fatalf("Decisions round trip: %+v", ds)
			}
		}
		rr := rrr(r)
		if d := wire(t, rrToGo(rr), encRR(rr), &raxos.RecorderResponse{}); !sameRR(d, rr) {
			t.Fatalf("RecorderResponse round trip: %+v", rr)
		}
		bs := rbatches(r)
		dr := wire(t, dRespToGo(bs), encDResp(bs), &raxos.DecideResponse{})
		if len(dr.ClientBatches) != len(bs) || (len(bs) == 0 && dr.ClientBatches != nil) {
			t.Fatalf("DecideResponse round trip: %+v", bs)
		}
		for j, b := range bs {
			if !sameBatchDR(dr.ClientBatches[j], b) {
				t.Fatalf("DecideResponse round trip: %+v", bs)
			}
		}
		wire(t, &raxos.Empty{}, nil, &raxos.Empty{})
	}
}

// TestConsensusUTF8: a string that is not valid UTF-8 at any level makes grpc's codec (and
// proto.Marshal) fail: such a request or reply is never delivered.
func TestConsensusUTF8(t *testing.T) {
	bad := string([]byte{0xc0, 0x80})
	ms := []proto.Message{
		pmToGo(pmV{p: &propV{ids: []string{bad}}}),
		pmToGo(pmV{p: &propV{batches: []batchV{{cmds: []string{bad}}}}}),
		pmToGo(pmV{slots: []dslotV{{ids: []string{bad}}}}),
		&raxos.DecideRequest{Ids: []string{"a", bad}},
		decsToGo([]dslotV{{ids: []string{bad}}}),
		rrToGo(rrV{m: &rrPropV{ids: []string{bad}}}),
		dRespToGo([]batchV{{id: bad}}),
	}
	for _, m := range ms {
		if _, err := codec.Marshal(m); err == nil {
			t.Fatalf("codec.Marshal of %T with a bad string succeeded", m)
		}
	}
}
