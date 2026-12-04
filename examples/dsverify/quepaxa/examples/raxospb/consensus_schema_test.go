package raxospb

// Checks the hand-written Lean schemas of QuePaxa's Consensus messages and their nested messages
// (QuePaxa/Proof/raxos/replica/src/PbConsensusSchema.lean, #37 S4) against the registered descriptors: every
// field number and its one wire type (int64 and bool a varint; string and message length-delimited), no other
// field, and no repeated field but strings and messages (whose only wire type is length-delimited: no packed form).

import (
	"testing"

	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/reflect/protoreflect"
	raxos "raxos/replica/src"
)

type leanSchema = map[protowire.Number]protowire.Type

const (
	vT = protowire.VarintType
	bT = protowire.BytesType
)

var consensusSchemas = []struct {
	lean string
	msg  protoreflect.ProtoMessage
	s    leanSchema
}{
	{"qpEmptySchema", &raxos.Empty{}, leanSchema{}},
	{"qpDecReqSchema", &raxos.DecideRequest{}, leanSchema{1: bT}},
	{"qpDecSlotSchema", &raxos.Decisions_DecidedSlot{}, leanSchema{1: vT, 2: bT, 3: vT}},
	{"qpDecsSchema", &raxos.Decisions{}, leanSchema{5: bT}},
	{"qpDrSingleSchema", &raxos.DecideResponse_ClientBatch_SingleMessage{}, leanSchema{1: bT}},
	{"qpDrBatchSchema", &raxos.DecideResponse_ClientBatch{}, leanSchema{1: vT, 2: bT, 3: bT}},
	{"qpDecRespSchema", &raxos.DecideResponse{}, leanSchema{1: bT}},
	{"qpRrPropSchema", &raxos.RecorderResponse_Proposal{}, leanSchema{1: vT, 2: vT, 3: vT, 4: bT}},
	{"qpRrSchema", &raxos.RecorderResponse{}, leanSchema{1: vT, 2: bT, 3: bT, 4: vT}},
	{"qpPmSingleSchema", &raxos.ProposerMessage_ClientBatch_SingleMessage{}, leanSchema{1: bT}},
	{"qpPmBatchSchema", &raxos.ProposerMessage_ClientBatch{}, leanSchema{1: vT, 2: bT, 3: bT}},
	{"qpPmPropSchema", &raxos.ProposerMessage_Proposal{}, leanSchema{1: vT, 2: vT, 3: vT, 4: bT, 5: bT}},
	{"qpPmSlotSchema", &raxos.ProposerMessage_DecidedSlot{}, leanSchema{1: vT, 2: bT, 3: vT}},
	{"qpPmSchema", &raxos.ProposerMessage{}, leanSchema{1: vT, 2: vT, 3: bT, 4: vT, 5: bT}},
}

func TestConsensusSchemas(t *testing.T) {
	for _, c := range consensusSchemas {
		fds := c.msg.ProtoReflect().Descriptor().Fields()
		if fds.Len() != len(c.s) {
			t.Fatalf("%s: %d fields, schema %d", c.lean, fds.Len(), len(c.s))
		}
		for i := 0; i < fds.Len(); i++ {
			fd := fds.Get(i)
			wt, ok := c.s[fd.Number()]
			if !ok {
				t.Fatalf("%s: field %v not in the schema", c.lean, fd.Number())
			}
			var want protowire.Type
			switch fd.Kind() {
			case protoreflect.Int64Kind, protoreflect.BoolKind:
				want = vT
				if fd.Cardinality() == protoreflect.Repeated {
					t.Fatalf("%s: field %v: a repeated scalar (packable)", c.lean, fd.Number())
				}
			case protoreflect.StringKind, protoreflect.MessageKind:
				want = bT
			default:
				t.Fatalf("%s: field %v kind %v", c.lean, fd.Number(), fd.Kind())
			}
			if wt != want {
				t.Fatalf("%s: field %v: schema %v, descriptor %v", c.lean, fd.Number(), wt, want)
			}
		}
	}
}
