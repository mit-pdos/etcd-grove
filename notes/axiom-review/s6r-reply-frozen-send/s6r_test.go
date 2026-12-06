package s6r

// Review s12rs (grpc lead 12, #81): fresh non-author review of S6R, the seven reply models' `send` frozen
// (`EtcdPb.xRoC l c ∗ ⌜xToM c = m ∧ c.header.isSome⌝`; Txn: `txnRespOkM t ∧ txnRespDepth t ≤ 10000`;
// KeepAlive: no header conjunct). Every level of a frozen reply has its unknown fields `ufWire <schema>`
// (UfWire.lean). The codecs are the real ones at the pins: the server marshals with etcd's codec
// (v3rpc/codec.go: golang/protobuf v1.5.4 `proto.Marshal`) and, as a second sender, grpc v1.84's default
// codec (`encoding/proto` codecV2: `proto.Size` then `MarshalOptions{UseCachedSize: true}`); the client
// decodes with grpc's default codec (`proto.Unmarshal`, protobuf-go v1.36.12).
//
//   TestSchemasAreDecoderRouting   PbSchemaEtcd.lean's ten schemas == what the decoder takes, per (number, wire type)
//   TestF10InjectionsExcluded       item 1: every declared field at every level of the seven types, injected as an
//                                   unknown record: not ufWire at its level, and it overrides the client's decode
//   TestUfWireMirrorVsDecoder       ufWire's Lean definition (mirrored) vs protowire on random/biased bytes:
//                                   every admitted byte string is kept verbatim as unknown, no error
//   TestAdmissibleHarmless          item 2: admissible bytes at every level (incl. nested Txn levels), both codecs:
//                                   the decoded known fields are the sent ones, the bytes stay at their level
//   TestRecvAtFrozen                item 3: random frozen contents (+ admissible uf): the client's decode, read by
//                                   the Lean `xToM` maps mirrored here, equals the sent model; presences kept
//   TestTxnDepthBoundary            item 4: decode succeeds iff txnRespDepth <= 10000 (encode never fails)
//   TestGrpcEndToEnd                items 2-4 through a real grpc server with etcd's codec (KV, Lease, KeepAlive)
//   TestConcurrentSharedSends       shared (DAG) frozen replies sent concurrently (run with -race)

import (
	"bytes"
	"context"
	"fmt"
	"math/rand"
	"net"
	"strings"
	"sync"
	"testing"

	protov1 "github.com/golang/protobuf/proto" //nolint:staticcheck
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/mvccpb"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/encoding"
	gproto "google.golang.org/grpc/encoding/proto"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
)

// ---------------------------------------------------------------------------------------------------------
// The schemas (transcribed from Proof/google_golang_org/protobuf/proto/PbSchemaEtcd.lean)

type schema map[protowire.Number][]protowire.Type

var leanSchemas = map[protoreflect.FullName]schema{
	"etcdserverpb.ResponseHeader":         {1: {0}, 2: {0}, 3: {0}, 4: {0}, 5: {0}},
	"mvccpb.KeyValue":                     {1: {2}, 2: {0}, 3: {0}, 4: {0}, 5: {2}, 6: {0}},
	"etcdserverpb.PutResponse":            {1: {2}, 2: {2}},
	"etcdserverpb.RangeResponse":          {1: {2}, 2: {2}, 3: {0}, 4: {0}},
	"etcdserverpb.DeleteRangeResponse":    {1: {2}, 2: {0}, 3: {2}},
	"etcdserverpb.CompactionResponse":     {1: {2}},
	"etcdserverpb.TxnResponse":            {1: {2}, 2: {0}, 3: {2}},
	"etcdserverpb.ResponseOp":             {1: {2}, 2: {2}, 3: {2}, 4: {2}},
	"etcdserverpb.LeaseRevokeResponse":    {1: {2}},
	"etcdserverpb.LeaseKeepAliveResponse": {1: {2}, 2: {0}, 3: {0}},
}

func schemaOf(m protoreflect.Message) schema {
	s, ok := leanSchemas[m.Descriptor().FullName()]
	if !ok {
		panic("no schema for " + m.Descriptor().FullName())
	}
	return s
}

func (s schema) declared(num protowire.Number, wt protowire.Type) bool {
	for _, w := range s[num] {
		if w == wt {
			return true
		}
	}
	return false
}

// ---------------------------------------------------------------------------------------------------------
// ufWire, mirrored from UfWire.lean (independently of protowire)

// leanVarint: IsVarint at the start of b (<= 10 bytes, continuation bits, last byte < 128, value < 2^64).
func leanVarint(b []byte) (uint64, int) {
	var v uint64
	for i := 0; i < 10; i++ {
		if i >= len(b) {
			return 0, -1
		}
		c := b[i]
		if i == 9 && c&0x7f > 1 {
			return 0, -1 // value >= 2^64
		}
		v |= uint64(c&0x7f) << (7 * uint(i))
		if c < 0x80 {
			return v, i + 1
		}
	}
	return 0, -1 // more than 10 bytes
}

// wval: the length of a WVal d num wt prefix of b, or -1.
func wval(d int, num uint64, wt uint64, b []byte) int {
	switch wt {
	case 0:
		_, n := leanVarint(b)
		return n
	case 1:
		if len(b) < 8 {
			return -1
		}
		return 8
	case 5:
		if len(b) < 4 {
			return -1
		}
		return 4
	case 2:
		l, n := leanVarint(b)
		if n < 0 || l > uint64(len(b)-n) {
			return -1
		}
		return n + int(l)
	case 3:
		if d < 1 {
			return -1
		}
		i := 0
		for {
			v, n := leanVarint(b[i:])
			if n < 0 {
				return -1
			}
			num2, wt2 := v>>3, v&7
			if num2 < 1 || num2 >= 1<<31 {
				return -1
			}
			i += n
			if wt2 == 4 {
				if num2 != num {
					return -1
				}
				return i
			}
			m := wval(d-1, num2, wt2, b[i:])
			if m < 0 {
				return -1
			}
			i += m
		}
	}
	return -1
}

// ufWireOK: ufWire s b.
func ufWireOK(s schema, b []byte) bool {
	for len(b) > 0 {
		v, n := leanVarint(b)
		if n < 0 {
			return false
		}
		num, wt := v>>3, v&7
		if num < 1 || num >= 1<<29 {
			return false
		}
		if !bytes.Equal(b[:n], protowire.AppendVarint(nil, v)) {
			return false // not the minimal tag
		}
		if s.declared(protowire.Number(num), protowire.Type(wt)) {
			return false // not Routed
		}
		m := wval(10001, num, wt, b[n:])
		if m < 0 {
			return false
		}
		b = b[n+m:]
	}
	return true
}

// ---------------------------------------------------------------------------------------------------------
// Codecs

type etcdCodec struct{} // etcd's server codec, verbatim (v3rpc/codec.go, minus the metrics)

func (etcdCodec) Marshal(v any) ([]byte, error)      { return protov1.Marshal(v.(protov1.Message)) }
func (etcdCodec) Unmarshal(data []byte, v any) error { return protov1.Unmarshal(data, v.(protov1.Message)) }
func (etcdCodec) String() string                     { return "proto" }

type sender struct {
	name string
	enc  func(proto.Message) ([]byte, error)
}

var senders = []sender{
	{"etcd-v1", func(m proto.Message) ([]byte, error) { return etcdCodec{}.Marshal(m) }},
	{"grpc-v2", func(m proto.Message) ([]byte, error) {
		bs, err := encoding.GetCodecV2(gproto.Name).Marshal(m)
		if err != nil {
			return nil, err
		}
		return bs.Materialize(), nil
	}},
}

func clientDecode(b []byte, like proto.Message) (proto.Message, error) {
	got := like.ProtoReflect().New().Interface()
	return got, proto.Unmarshal(b, got) // grpc's default codecV2.Unmarshal
}

// ---------------------------------------------------------------------------------------------------------
// Levels of a message (as the F10 sweep's harness)

type step struct {
	fd  protoreflect.FieldDescriptor
	idx int
}

func at(m protoreflect.Message, path []step) protoreflect.Message {
	for _, s := range path {
		v := m.Get(s.fd)
		if s.fd.IsList() {
			m = v.List().Get(s.idx).Message()
		} else {
			m = v.Message()
		}
	}
	return m
}

func levels(m protoreflect.Message, path []step, out *[][]step) {
	*out = append(*out, append([]step(nil), path...))
	m.Range(func(fd protoreflect.FieldDescriptor, v protoreflect.Value) bool {
		if fd.Kind() != protoreflect.MessageKind {
			return true
		}
		if fd.IsList() {
			for i := 0; i < v.List().Len(); i++ {
				levels(v.List().Get(i).Message(), append(path, step{fd, i}), out)
			}
		} else {
			levels(v.Message(), append(path, step{fd, 0}), out)
		}
		return true
	})
}

func pathStr(p []step) string {
	s := "."
	for _, x := range p {
		if x.fd.IsList() {
			s += fmt.Sprintf("%s[%d].", x.fd.Name(), x.idx)
		} else {
			s += string(x.fd.Name()) + "."
		}
	}
	return s
}

func clearUF(m protoreflect.Message) {
	m.SetUnknown(nil)
	m.Range(func(fd protoreflect.FieldDescriptor, v protoreflect.Value) bool {
		if fd.Kind() == protoreflect.MessageKind {
			if fd.IsList() {
				for i := 0; i < v.List().Len(); i++ {
					clearUF(v.List().Get(i).Message())
				}
			} else {
				clearUF(v.Message())
			}
		}
		return true
	})
}

// every level's unknown bytes, by path
func ufByLevel(m proto.Message) map[string][]byte {
	var ls [][]step
	levels(m.ProtoReflect(), nil, &ls)
	out := map[string][]byte{}
	for _, p := range ls {
		out[pathStr(p)] = append([]byte(nil), at(m.ProtoReflect(), p).GetUnknown()...)
	}
	return out
}

// ---------------------------------------------------------------------------------------------------------
// Representative replies

func hdr() *pb.ResponseHeader {
	return &pb.ResponseHeader{ClusterId: 1, MemberId: 2, Revision: 5, RaftTerm: 3, LeaderId: 4}
}
func kv(k string) *mvccpb.KeyValue {
	return &mvccpb.KeyValue{Key: []byte(k), CreateRevision: 2, ModRevision: 4, Version: 2, Value: []byte("v" + k), Lease: 7}
}
func opRange(r *pb.RangeResponse) *pb.ResponseOp {
	return &pb.ResponseOp{Response: &pb.ResponseOp_ResponseRange{ResponseRange: r}}
}
func opPut(r *pb.PutResponse) *pb.ResponseOp {
	return &pb.ResponseOp{Response: &pb.ResponseOp_ResponsePut{ResponsePut: r}}
}
func opDel(r *pb.DeleteRangeResponse) *pb.ResponseOp {
	return &pb.ResponseOp{Response: &pb.ResponseOp_ResponseDeleteRange{ResponseDeleteRange: r}}
}
func opTxn(t *pb.TxnResponse) *pb.ResponseOp {
	return &pb.ResponseOp{Response: &pb.ResponseOp_ResponseTxn{ResponseTxn: t}}
}

func deepTxn() *pb.TxnResponse {
	inner2 := &pb.TxnResponse{Header: hdr(), Responses: []*pb.ResponseOp{
		opPut(&pb.PutResponse{Header: hdr(), PrevKv: kv("c")}),
		opRange(&pb.RangeResponse{Header: hdr(), Kvs: []*mvccpb.KeyValue{kv("d")}, More: true, Count: 9}),
	}}
	inner1 := &pb.TxnResponse{Header: hdr(), Succeeded: true, Responses: []*pb.ResponseOp{
		opTxn(inner2),
		opDel(&pb.DeleteRangeResponse{Header: hdr(), Deleted: 1, PrevKvs: []*mvccpb.KeyValue{kv("e")}}),
	}}
	return &pb.TxnResponse{Header: hdr(), Succeeded: true, Responses: []*pb.ResponseOp{
		opRange(&pb.RangeResponse{Header: hdr(), Kvs: []*mvccpb.KeyValue{kv("a"), kv("b")}, More: true, Count: 2}),
		opPut(&pb.PutResponse{Header: hdr(), PrevKv: kv("a")}),
		opDel(&pb.DeleteRangeResponse{Header: hdr(), Deleted: 2, PrevKvs: []*mvccpb.KeyValue{kv("a"), kv("b")}}),
		opTxn(inner1),
	}}
}

type rcase struct {
	name string
	msg  proto.Message
}

func replies() []rcase {
	return []rcase{
		{"PutResponse", &pb.PutResponse{Header: hdr(), PrevKv: kv("k")}},
		{"RangeResponse", &pb.RangeResponse{Header: hdr(), Kvs: []*mvccpb.KeyValue{kv("k"), kv("l")}, More: true, Count: 2}},
		{"DeleteRangeResponse", &pb.DeleteRangeResponse{Header: hdr(), Deleted: 2, PrevKvs: []*mvccpb.KeyValue{kv("k"), kv("l")}}},
		{"CompactionResponse", &pb.CompactionResponse{Header: hdr()}},
		{"TxnResponse", deepTxn()},
		{"LeaseRevokeResponse", &pb.LeaseRevokeResponse{Header: hdr()}},
		{"LeaseKeepAliveResponse", &pb.LeaseKeepAliveResponse{Header: hdr(), ID: 7, TTL: 10}},
		{"LeaseKeepAliveResponse/nohdr", &pb.LeaseKeepAliveResponse{ID: 7, TTL: 10}},
	}
}

// ---------------------------------------------------------------------------------------------------------
// The models read off a message: the Lean `…ToM` maps (InvKVConn.lean, InvLease.lean, LeaseKeepAliveMsg.lean),
// rendered as strings.

func hdrS(h *pb.ResponseHeader) string { // optHdrM (absent: hdrEmpty's)
	if h == nil {
		h = &pb.ResponseHeader{}
	}
	return fmt.Sprintf("H{%d,%d,%d,%d,%d}", h.ClusterId, h.MemberId, h.Revision, h.RaftTerm, h.LeaderId)
}
func kvS(k *mvccpb.KeyValue) string { // kvOfC
	return fmt.Sprintf("KV{%q,%d,%d,%d,%q,%d}", k.Key, k.CreateRevision, k.ModRevision, k.Version, k.Value, k.Lease)
}
func kvsS(ks []*mvccpb.KeyValue) string {
	var parts []string
	for _, k := range ks {
		parts = append(parts, kvS(k))
	}
	return "[" + strings.Join(parts, ",") + "]"
}
func optKvS(k *mvccpb.KeyValue) string {
	if k == nil {
		return "none"
	}
	return "some " + kvS(k)
}
func putToM(r *pb.PutResponse) string { return "Put{" + hdrS(r.Header) + "," + optKvS(r.PrevKv) + "}" }
func rangeToM(r *pb.RangeResponse) string {
	return fmt.Sprintf("Range{%s,%s,%v,%d}", hdrS(r.Header), kvsS(r.Kvs), r.More, r.Count)
}
func delToM(r *pb.DeleteRangeResponse) string {
	return fmt.Sprintf("Del{%s,%d,%s}", hdrS(r.Header), r.Deleted, kvsS(r.PrevKvs))
}
func compactToM(r *pb.CompactionResponse) string  { return "Compact{" + hdrS(r.Header) + "}" }
func revokeToM(r *pb.LeaseRevokeResponse) string  { return "Revoke{" + hdrS(r.Header) + "}" }
func kaToM(r *pb.LeaseKeepAliveResponse) string    { return fmt.Sprintf("KA(%d,%d)", r.ID, r.TTL) }
func rev(h *pb.ResponseHeader) int64              { return h.GetRevision() } // (optHdrM h).revision
func txnToM(t *pb.TxnResponse) string             { return fmt.Sprintf("Txn{%s,%v,%s}", hdrS(t.Header), t.Succeeded, opsToM(t.Responses)) }
func opsToM(os []*pb.ResponseOp) string {
	var parts []string
	for _, o := range os {
		parts = append(parts, opToM(o))
	}
	return "[" + strings.Join(parts, ",") + "]"
}
func opToM(o *pb.ResponseOp) string { // respOpToM
	switch r := o.Response.(type) {
	case nil:
		return ".range 0 [] false 0"
	case *pb.ResponseOp_ResponseRange:
		x := r.ResponseRange
		return fmt.Sprintf(".range %d %s %v %d", rev(x.Header), kvsS(x.Kvs), x.More, x.Count)
	case *pb.ResponseOp_ResponsePut:
		x := r.ResponsePut
		return fmt.Sprintf(".put %d %s", rev(x.Header), optKvS(x.PrevKv))
	case *pb.ResponseOp_ResponseDeleteRange:
		x := r.ResponseDeleteRange
		return fmt.Sprintf(".delete %d %d %s", rev(x.Header), x.Deleted, kvsS(x.PrevKvs))
	case *pb.ResponseOp_ResponseTxn:
		x := r.ResponseTxn
		return fmt.Sprintf(".txn %d %v %s", rev(x.Header), x.Succeeded, opsToM(x.Responses))
	}
	panic("op")
}

// txnRespOkM / respOpOkM
func txnOk(t *pb.TxnResponse) bool {
	if t.Header == nil {
		return false
	}
	for _, o := range t.Responses {
		switch r := o.Response.(type) {
		case nil:
			return false
		case *pb.ResponseOp_ResponseRange:
			if r.ResponseRange.Header == nil {
				return false
			}
		case *pb.ResponseOp_ResponsePut:
			if r.ResponsePut.Header == nil {
				return false
			}
		case *pb.ResponseOp_ResponseDeleteRange:
			if r.ResponseDeleteRange.Header == nil {
				return false
			}
		case *pb.ResponseOp_ResponseTxn:
			if !txnOk(r.ResponseTxn) {
				return false
			}
		}
	}
	return true
}

// toM: the model the registered record's M carries, and the presence facts `send` asserts and `recv` reads
// (the outer header non-nil for the six with a header conjunct; Txn: txnRespOkM).
func toM(m proto.Message) (string, bool) {
	switch r := m.(type) {
	case *pb.PutResponse:
		return putToM(r), r.Header != nil
	case *pb.RangeResponse:
		return rangeToM(r), r.Header != nil
	case *pb.DeleteRangeResponse:
		return delToM(r), r.Header != nil
	case *pb.CompactionResponse:
		return compactToM(r), r.Header != nil
	case *pb.TxnResponse:
		return txnToM(r), txnOk(r)
	case *pb.LeaseRevokeResponse:
		return revokeToM(r), r.Header != nil
	case *pb.LeaseKeepAliveResponse:
		return kaToM(r), true
	}
	panic("toM")
}

// ---------------------------------------------------------------------------------------------------------
// Test 0: the schemas are the decoder's routing

func oneRecord(num protowire.Number, wt protowire.Type) []byte {
	b := protowire.AppendTag(nil, num, wt)
	switch wt {
	case protowire.VarintType:
		b = protowire.AppendVarint(b, 1)
	case protowire.Fixed64Type:
		b = protowire.AppendFixed64(b, 1)
	case protowire.BytesType:
		b = protowire.AppendBytes(b, nil) // an empty message / empty bytes / empty packed list
	case protowire.StartGroupType:
		b = protowire.AppendTag(b, num, protowire.EndGroupType)
	case protowire.Fixed32Type:
		b = protowire.AppendFixed32(b, 1)
	}
	return b
}

var allTypes = []proto.Message{&pb.ResponseHeader{}, &mvccpb.KeyValue{}, &pb.PutResponse{}, &pb.RangeResponse{},
	&pb.DeleteRangeResponse{}, &pb.CompactionResponse{}, &pb.TxnResponse{}, &pb.ResponseOp{},
	&pb.LeaseRevokeResponse{}, &pb.LeaseKeepAliveResponse{}}

var wts = []protowire.Type{0, 1, 2, 3, 5}

func TestSchemasAreDecoderRouting(t *testing.T) {
	for _, m := range allTypes {
		d := m.ProtoReflect().Descriptor()
		s := schemaOf(m.ProtoReflect())
		maxN := protowire.Number(0)
		for i := 0; i < d.Fields().Len(); i++ {
			n := d.Fields().Get(i).Number()
			if n > maxN {
				maxN = n
			}
			if _, ok := s[n]; !ok {
				t.Errorf("%s: field %d (%s) missing from the Lean schema", d.FullName(), n, d.Fields().Get(i).Name())
			}
		}
		for n := range s {
			if d.Fields().ByNumber(n) == nil {
				t.Errorf("%s: Lean schema declares %d, the descriptor does not", d.FullName(), n)
			}
		}
		for n := protowire.Number(1); n <= maxN+2; n++ {
			for _, wt := range wts {
				rec := oneRecord(n, wt)
				got := m.ProtoReflect().New().Interface()
				if err := proto.Unmarshal(rec, got); err != nil {
					t.Fatalf("%s %d/%d: %v", d.FullName(), n, wt, err)
				}
				taken := len(got.ProtoReflect().GetUnknown()) == 0
				if taken != s.declared(n, wt) {
					t.Errorf("%s field %d wire type %d: decoder takes=%v, Lean schema declares=%v", d.FullName(), n, wt, taken, s.declared(n, wt))
				}
			}
		}
		t.Logf("%-36s schema %v == the decoder's routing for numbers 1..%d, wire types 0,1,2,3,5", d.FullName(), s, maxN+2)
	}
}

// ---------------------------------------------------------------------------------------------------------
// Test 1 (item 1): F10 excluded

// injections: for each declared field of the level, one well-formed record with the wire type the decoder
// takes, at a value that changes the decode (scalar changed; bytes changed; a message field: a record holding
// a changed scalar of the sub-message (merge) if present, else an empty message (presence / list element /
// another oneof case)).
func injections(m protoreflect.Message) []struct {
	fd  protoreflect.FieldDescriptor
	rec []byte
} {
	var out []struct {
		fd  protoreflect.FieldDescriptor
		rec []byte
	}
	fs := m.Descriptor().Fields()
	for i := 0; i < fs.Len(); i++ {
		fd := fs.Get(i)
		n := fd.Number()
		var rec []byte
		switch fd.Kind() {
		case protoreflect.BoolKind:
			v := uint64(1)
			if m.Get(fd).Bool() {
				v = 0
			}
			rec = protowire.AppendVarint(protowire.AppendTag(nil, n, 0), v)
		case protoreflect.Int64Kind, protoreflect.Uint64Kind:
			var cur uint64
			if fd.Kind() == protoreflect.Int64Kind {
				cur = uint64(m.Get(fd).Int())
			} else {
				cur = m.Get(fd).Uint()
			}
			rec = protowire.AppendVarint(protowire.AppendTag(nil, n, 0), cur+1)
		case protoreflect.BytesKind:
			rec = protowire.AppendBytes(protowire.AppendTag(nil, n, 2), []byte("injected"))
		case protoreflect.MessageKind:
			var inner []byte
			if !fd.IsList() && m.Has(fd) {
				sub := injections(m.Get(fd).Message())
				if len(sub) > 0 {
					inner = sub[0].rec
				}
			}
			rec = protowire.AppendBytes(protowire.AppendTag(nil, n, 2), inner)
		default:
			panic(fd.Kind().String())
		}
		out = append(out, struct {
			fd  protoreflect.FieldDescriptor
			rec []byte
		}{fd, rec})
	}
	return out
}

func TestF10InjectionsExcluded(t *testing.T) {
	total, overrides := 0, 0
	for _, c := range replies() {
		var ls [][]step
		levels(c.msg.ProtoReflect(), nil, &ls)
		for _, p := range ls {
			for _, inj := range injections(at(c.msg.ProtoReflect(), p)) {
				total++
				lvl := at(c.msg.ProtoReflect(), p)
				if ufWireOK(schemaOf(lvl), inj.rec) {
					t.Errorf("%s %s field %s: injection ADMITTED by ufWire", c.name, pathStr(p), inj.fd.Name())
				}
				if !ufWireOK(schema{}, inj.rec) { // well-formed, minimal tag: Routed is what excludes it
					t.Errorf("%s %s field %s: excluded for another reason than Routed", c.name, pathStr(p), inj.fd.Name())
				}
				// and in Go it overrides the decode (with a field-by-field send it would be admitted)
				for _, snd := range senders {
					sent := proto.Clone(c.msg)
					at(sent.ProtoReflect(), p).SetUnknown(protoreflect.RawFields(inj.rec))
					b, err := snd.enc(sent)
					if err != nil {
						t.Fatal(err)
					}
					got, err := clientDecode(b, sent)
					if err != nil {
						t.Fatal(err)
					}
					clearUF(got.ProtoReflect())
					if proto.Equal(got, c.msg) {
						t.Errorf("%s %s field %s (%s): injected, decoded unchanged", c.name, pathStr(p), inj.fd.Name(), snd.name)
					} else if snd.name == "etcd-v1" {
						overrides++
					}
				}
			}
		}
		t.Logf("%-28s %d levels, every declared field of each injected: none ufWire-admissible", c.name, len(ls))
	}
	t.Logf("%d injections (every declared field of every level), %d override the client's decode, 0 admitted", total, overrides)
	if overrides != total {
		t.Errorf("not every injection overrides")
	}
}

// ---------------------------------------------------------------------------------------------------------
// Admissible-bytes generator (ufWire at a schema), adversarial

func padVarint(v uint64, extra int) []byte { // a non-minimal varint (still <= 10 bytes)
	b := protowire.AppendVarint(nil, v)
	for extra > 0 && len(b) < 10 {
		b[len(b)-1] |= 0x80
		b = append(b, 0)
		extra--
	}
	return b
}

func genValue(r *rand.Rand, d int, num uint64, wt uint64, s schema) []byte {
	switch wt {
	case 0:
		if r.Intn(4) == 0 {
			return padVarint(r.Uint64()>>uint(r.Intn(64)), r.Intn(3))
		}
		return protowire.AppendVarint(nil, r.Uint64()>>uint(r.Intn(64)))
	case 1:
		return protowire.AppendFixed64(nil, r.Uint64())
	case 5:
		return protowire.AppendFixed32(nil, r.Uint32())
	case 2:
		var body []byte
		switch r.Intn(4) {
		case 0: // looks like records of every declared field (kept opaque)
			for n, ws := range s {
				body = append(body, oneRecord(n, ws[0])...)
			}
		case 1: // a whole KeyValue / header encoding
			bb, _ := proto.Marshal(kv("zz"))
			body = bb
		case 2:
			body = make([]byte, r.Intn(20))
			r.Read(body)
		}
		return append(padVarintIf(r, uint64(len(body))), body...)
	case 3:
		var b []byte
		for i := r.Intn(4); i > 0; i-- {
			n2 := uint64(1 + r.Intn(20))
			if r.Intn(5) == 0 {
				n2 = uint64(1<<31 - 1 - r.Intn(3)) // inner tags may exceed 2^29
			}
			w2 := []uint64{0, 1, 2, 3, 5}[r.Intn(5)]
			if w2 == 3 && (d <= 1 || r.Intn(3) == 0) {
				w2 = 0
			}
			b = append(b, padVarint(n2<<3|w2, r.Intn(2))...)
			b = append(b, genValue(r, d-1, n2, w2, s)...)
		}
		return append(b, padVarint(num<<3|4, r.Intn(2))...)
	}
	panic("wt")
}

func padVarintIf(r *rand.Rand, v uint64) []byte {
	if r.Intn(3) == 0 {
		return padVarint(v, 1+r.Intn(2))
	}
	return protowire.AppendVarint(nil, v)
}

func deepGroup(num uint64, depth int) []byte {
	var b []byte
	for i := 0; i < depth; i++ {
		b = protowire.AppendTag(b, protowire.Number(num), protowire.StartGroupType)
	}
	b = append(b, oneRecord(1, 0)...)
	for i := 0; i < depth; i++ {
		b = protowire.AppendTag(b, protowire.Number(num), protowire.EndGroupType)
	}
	return b[protowire.SizeTag(protowire.Number(num)):] // the value of a group field (the outer start tag is the record's)
}

// genUF: ufWire-admissible bytes at schema s: undeclared numbers (just above the schema, reserved 19000-19999,
// 2^29-1), declared numbers with each refused wire type.
func genUF(r *rand.Rand, s schema) []byte {
	var b []byte
	maxN := protowire.Number(0)
	for n := range s {
		if n > maxN {
			maxN = n
		}
	}
	for i := 1 + r.Intn(5); i > 0; i-- {
		var num protowire.Number
		switch r.Intn(4) {
		case 0:
			num = maxN + 1 + protowire.Number(r.Intn(5))
		case 1:
			num = 19000 + protowire.Number(r.Intn(1000))
		case 2:
			num = 1<<29 - 1
		case 3:
			num = 1 + protowire.Number(r.Intn(int(maxN)))
		}
		wt := wts[r.Intn(5)]
		if s.declared(num, wt) {
			continue
		}
		b = protowire.AppendTag(b, num, wt)
		b = append(b, genValue(r, 10001, uint64(num), uint64(wt), s)...)
	}
	return b
}

// ---------------------------------------------------------------------------------------------------------
// Test: the Lean ufWire (mirrored) vs the decoder

func TestUfWireMirrorVsDecoder(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	admitted, rejectedByDecoder := 0, 0
	for _, m := range allTypes {
		s := schemaOf(m.ProtoReflect())
		for i := 0; i < 4000; i++ {
			b := genUF(r, s)
			if i%7 == 0 { // mutate: flip/insert/delete a byte
				if len(b) > 0 {
					switch r.Intn(3) {
					case 0:
						b[r.Intn(len(b))] ^= byte(1 << uint(r.Intn(8)))
					case 1:
						j := r.Intn(len(b))
						b = append(b[:j], b[j+1:]...)
					case 2:
						j := r.Intn(len(b) + 1)
						b = append(b[:j], append([]byte{byte(r.Intn(256))}, b[j:]...)...)
					}
				}
			}
			if i%1000 == 0 { // a 10001-deep group at an undeclared number
				b = append(protowire.AppendTag(nil, 99, protowire.StartGroupType), deepGroup(99, 10001)...)
			}
			if !ufWireOK(s, b) {
				continue
			}
			admitted++
			got := m.ProtoReflect().New().Interface()
			err := proto.Unmarshal(b, got)
			if err != nil || !bytes.Equal(got.ProtoReflect().GetUnknown(), b) {
				rejectedByDecoder++
				t.Errorf("%s: ufWire admits %x but the decoder: err=%v unknown=%x", m.ProtoReflect().Descriptor().FullName(), b, err, got.ProtoReflect().GetUnknown())
				continue
			}
			clearUF(got.ProtoReflect())
			if !proto.Equal(got, m) {
				t.Errorf("admitted bytes set a known field: %x", b)
			}
		}
	}
	// the boundary: 10002 deep is refused by both
	b := append(protowire.AppendTag(nil, 99, protowire.StartGroupType), deepGroup(99, 10002)...)
	got := &pb.ResponseHeader{}
	errDec := proto.Unmarshal(b, got)
	t.Logf("10002-deep group: ufWire=%v decoder err=%v", ufWireOK(leanSchemas["etcdserverpb.ResponseHeader"], b), errDec)
	if ufWireOK(leanSchemas["etcdserverpb.ResponseHeader"], b) || errDec == nil {
		t.Errorf("10002 boundary")
	}
	t.Logf("%d admitted byte strings (random + mutated + 10001-deep groups): every one kept verbatim as unknown, no known field set, no error (%d mismatches)", admitted, rejectedByDecoder)
}

// ---------------------------------------------------------------------------------------------------------
// Test 2 (item 2): admissible bytes at every level are harmless, both codecs

func setAllUF(r *rand.Rand, m proto.Message) {
	var ls [][]step
	levels(m.ProtoReflect(), nil, &ls)
	for _, p := range ls {
		lvl := at(m.ProtoReflect(), p)
		lvl.SetUnknown(protoreflect.RawFields(genUF(r, schemaOf(lvl))))
	}
}

func TestAdmissibleHarmless(t *testing.T) {
	r := rand.New(rand.NewSource(2))
	n := 0
	for _, c := range replies() {
		for i := 0; i < 300; i++ {
			sent := proto.Clone(c.msg)
			setAllUF(r, sent)
			if i == 0 { // the innermost level of the Txn (and every level of the others) with a 10001-deep group
				var ls [][]step
				levels(sent.ProtoReflect(), nil, &ls)
				lvl := at(sent.ProtoReflect(), ls[len(ls)-1])
				lvl.SetUnknown(append(append([]byte(nil), lvl.GetUnknown()...),
					append(protowire.AppendTag(nil, 999, protowire.StartGroupType), deepGroup(999, 10001)...)...))
			}
			var ls [][]step
			levels(sent.ProtoReflect(), nil, &ls)
			for _, p := range ls {
				lvl := at(sent.ProtoReflect(), p)
				if !ufWireOK(schemaOf(lvl), lvl.GetUnknown()) {
					t.Fatalf("generator: not admissible at %s", pathStr(p))
				}
			}
			wantM, _ := toM(sent)
			wantUF := ufByLevel(sent)
			for _, snd := range senders {
				b, err := snd.enc(sent)
				if err != nil {
					t.Fatal(err)
				}
				got, err := clientDecode(b, sent)
				if err != nil {
					t.Fatalf("%s %s: decode: %v", c.name, snd.name, err)
				}
				gotM, ok := toM(got)
				if gotM != wantM || !ok && c.name != "LeaseKeepAliveResponse/nohdr" {
					t.Fatalf("%s %s: model %s, sent %s", c.name, snd.name, gotM, wantM)
				}
				gotUF := ufByLevel(got)
				for k, v := range wantUF {
					if !bytes.Equal(gotUF[k], v) {
						t.Fatalf("%s %s: level %s unknown bytes moved", c.name, snd.name, k)
					}
				}
				g2 := proto.Clone(got)
				clearUF(g2.ProtoReflect())
				if !proto.Equal(g2, c.msg) {
					t.Fatalf("%s %s: known fields changed", c.name, snd.name)
				}
				n++
			}
		}
		var ls [][]step
		levels(c.msg.ProtoReflect(), nil, &ls)
		t.Logf("%-28s %d levels x 300 random admissible fillings x 2 senders: known fields and model unchanged, bytes kept at their level", c.name, len(ls))
	}
	t.Logf("%d round trips", n)
}

// ---------------------------------------------------------------------------------------------------------
// Test 3 (item 3): random frozen contents decode to recv at the same model

func rhdr(r *rand.Rand) *pb.ResponseHeader {
	if r.Intn(5) == 0 {
		return &pb.ResponseHeader{} // present, all zero: encoded as an empty record, still present
	}
	return &pb.ResponseHeader{ClusterId: r.Uint64(), MemberId: r.Uint64(), Revision: int64(r.Uint64()),
		RaftTerm: r.Uint64() >> uint(r.Intn(64)), LeaderId: r.Uint64() >> uint(r.Intn(64))}
}
func rbytes(r *rand.Rand) []byte {
	switch r.Intn(3) {
	case 0:
		return nil
	case 1:
		return []byte{}
	}
	b := make([]byte, r.Intn(8))
	r.Read(b)
	return b
}
func rkv(r *rand.Rand) *mvccpb.KeyValue {
	return &mvccpb.KeyValue{Key: rbytes(r), CreateRevision: int64(r.Uint64()), ModRevision: int64(r.Uint64() >> 40),
		Version: int64(r.Intn(3)) - 1, Value: rbytes(r), Lease: int64(r.Uint64() >> uint(r.Intn(64)))}
}
func rkvs(r *rand.Rand) []*mvccpb.KeyValue {
	var ks []*mvccpb.KeyValue
	for i := r.Intn(4); i > 0; i-- {
		if len(ks) > 0 && r.Intn(3) == 0 {
			ks = append(ks, ks[0]) // a shared element (persistent cells)
		} else {
			ks = append(ks, rkv(r))
		}
	}
	if ks == nil && r.Intn(2) == 0 {
		ks = []*mvccpb.KeyValue{}
	}
	return ks
}
func rcount(r *rand.Rand) int64 { return int64(r.Uint64()) >> uint(r.Intn(64)) }
func rput(r *rand.Rand) *pb.PutResponse {
	p := &pb.PutResponse{Header: rhdr(r)}
	if r.Intn(2) == 0 {
		p.PrevKv = rkv(r)
	}
	return p
}
func rrange(r *rand.Rand) *pb.RangeResponse {
	return &pb.RangeResponse{Header: rhdr(r), Kvs: rkvs(r), More: r.Intn(2) == 0, Count: rcount(r)}
}
func rdel(r *rand.Rand) *pb.DeleteRangeResponse {
	return &pb.DeleteRangeResponse{Header: rhdr(r), Deleted: rcount(r), PrevKvs: rkvs(r)}
}
func rtxn(r *rand.Rand, d int) *pb.TxnResponse {
	t := &pb.TxnResponse{Header: rhdr(r), Succeeded: r.Intn(2) == 0}
	for i := r.Intn(4); i > 0; i-- {
		if len(t.Responses) > 0 && r.Intn(4) == 0 {
			t.Responses = append(t.Responses, t.Responses[0]) // a shared ResponseOp
			continue
		}
		switch k := r.Intn(4); {
		case k == 0:
			t.Responses = append(t.Responses, opRange(rrange(r)))
		case k == 1:
			t.Responses = append(t.Responses, opPut(rput(r)))
		case k == 2:
			t.Responses = append(t.Responses, opDel(rdel(r)))
		case d > 0:
			t.Responses = append(t.Responses, opTxn(rtxn(r, d-1)))
		}
	}
	return t
}

func TestRecvAtFrozen(t *testing.T) {
	r := rand.New(rand.NewSource(3))
	gens := []struct {
		name string
		gen  func() proto.Message
	}{
		{"Put", func() proto.Message { return rput(r) }},
		{"Range", func() proto.Message { return rrange(r) }},
		{"DeleteRange", func() proto.Message { return rdel(r) }},
		{"Compaction", func() proto.Message { return &pb.CompactionResponse{Header: rhdr(r)} }},
		{"Txn", func() proto.Message { return rtxn(r, 4) }},
		{"LeaseRevoke", func() proto.Message { return &pb.LeaseRevokeResponse{Header: rhdr(r)} }},
		{"LeaseKeepAlive", func() proto.Message {
			k := &pb.LeaseKeepAliveResponse{ID: int64(r.Uint64()), TTL: rcount(r)}
			if r.Intn(2) == 0 {
				k.Header = rhdr(r)
			}
			return k
		}},
	}
	for _, g := range gens {
		for i := 0; i < 3000; i++ {
			sent := g.gen()
			wantM, ok := toM(sent)
			if !ok {
				continue // not a frozen send (txnRespOkM fails): not admitted
			}
			if i%2 == 0 {
				setAllUF(r, sent) // shared sub-messages get one filling (last write): still admissible
			}
			for _, snd := range senders {
				b, err := snd.enc(sent)
				if err != nil {
					t.Fatal(err)
				}
				got, err := clientDecode(b, sent)
				if err != nil {
					t.Fatal(err)
				}
				gotM, gok := toM(got)
				if gotM != wantM || !gok {
					t.Fatalf("%s %s: decoded %s (presences %v), sent %s", g.name, snd.name, gotM, gok, wantM)
				}
			}
		}
		t.Logf("%-15s 3000 random frozen replies (half with admissible uf at every level, shared elements): decode's xToM == sent's, presences kept", g.name)
	}
}

// ---------------------------------------------------------------------------------------------------------
// Test 4 (item 4): the depth conjunct

// leanDepth: txnRespDepth (PbTxnResponseWire.lean) on a Go message.
func leanTxnDepth(t *pb.TxnResponse) int {
	m := 0
	if t.Header != nil {
		m = 1
	}
	for _, o := range t.Responses {
		if d := leanOpDepth(o); d > m {
			m = d
		}
	}
	return 1 + m
}
func leanOpDepth(o *pb.ResponseOp) int {
	b2 := func(b bool) int {
		if b {
			return 2
		}
		return 1
	}
	switch r := o.Response.(type) {
	case nil:
		return 1
	case *pb.ResponseOp_ResponseRange:
		return 1 + b2(r.ResponseRange.Header != nil || len(r.ResponseRange.Kvs) > 0)
	case *pb.ResponseOp_ResponsePut:
		return 1 + b2(r.ResponsePut.Header != nil || r.ResponsePut.PrevKv != nil)
	case *pb.ResponseOp_ResponseDeleteRange:
		return 1 + b2(r.ResponseDeleteRange.Header != nil || len(r.ResponseDeleteRange.PrevKvs) > 0)
	case *pb.ResponseOp_ResponseTxn:
		return 1 + leanTxnDepth(r.ResponseTxn)
	}
	panic("op")
}

// goDepth: the message nesting the decoder walks (each message level one unmarshalPointer call).
func goDepth(m protoreflect.Message) int {
	d := 0
	m.Range(func(fd protoreflect.FieldDescriptor, v protoreflect.Value) bool {
		if fd.Kind() == protoreflect.MessageKind {
			if fd.IsList() {
				for i := 0; i < v.List().Len(); i++ {
					if x := goDepth(v.List().Get(i).Message()); x > d {
						d = x
					}
				}
			} else if x := goDepth(v.Message()); x > d {
				d = x
			}
		}
		return true
	})
	return 1 + d
}

// chain: a TxnResponse of Lean depth D: innermost Txn{Header} (2) or Txn{} (1), each wrap Txn{Header,[Op{txn}]} +2;
// leaf optionally a Range with key-values instead.
func chain(D int) *pb.TxnResponse {
	var t *pb.TxnResponse
	if D%2 == 0 {
		t = &pb.TxnResponse{Header: hdr()} // 1 + max(1, 0) = 2
		D -= 2
	} else {
		t = &pb.TxnResponse{Header: hdr(), Responses: []*pb.ResponseOp{opTxn(&pb.TxnResponse{})}} // 1 + max(1, 1+1) = 3
		D -= 3
	}
	for D > 0 {
		t = &pb.TxnResponse{Header: hdr(), Responses: []*pb.ResponseOp{opTxn(t)}} // 1 + max(1, 1+d) = d+2
		D -= 2
	}
	return t
}

func TestTxnDepthBoundary(t *testing.T) {
	for _, D := range []int{9998, 9999, 10000, 10001, 10002} {
		m := chain(D)
		ld, gd := leanTxnDepth(m), goDepth(m.ProtoReflect())
		if ld != D || gd != D {
			t.Fatalf("D=%d: leanDepth=%d goDepth=%d", D, ld, gd)
		}
		for _, snd := range senders {
			b, err := snd.enc(m)
			if err != nil {
				t.Fatalf("D=%d %s: encode failed: %v", D, snd.name, err)
			}
			got, err := clientDecode(b, m)
			t.Logf("txnRespDepth=%5d (goDepth %5d) %s: encode ok (%d bytes), client decode err=%v", D, gd, snd.name, len(b), err)
			if (err == nil) != (D <= 10000) {
				t.Errorf("D=%d: decode err=%v, but the conjunct says %v", D, err, D <= 10000)
			}
			if err == nil {
				a, _ := toM(m)
				g, _ := toM(got)
				if a != g {
					t.Errorf("D=%d: model differs", D)
				}
			}
		}
	}
	// at the limit, an innermost level carrying a 10001-deep unknown group: still decodes (separate counter)
	m := chain(10000)
	inner := m
	for len(inner.Responses) > 0 {
		inner = inner.Responses[0].GetResponseTxn()
	}
	inner.ProtoReflect().SetUnknown(append(protowire.AppendTag(nil, 99, protowire.StartGroupType), deepGroup(99, 10001)...))
	if !ufWireOK(leanSchemas["etcdserverpb.TxnResponse"], inner.ProtoReflect().GetUnknown()) {
		t.Fatal("not admissible")
	}
	b, _ := etcdCodec{}.Marshal(m)
	_, err := clientDecode(b, m)
	t.Logf("depth 10000 + a 10001-deep unknown group at the innermost level: decode err=%v", err)
	if err != nil {
		t.Error(err)
	}
	// random shapes: lean depth == the decoder's nesting
	r := rand.New(rand.NewSource(4))
	for i := 0; i < 2000; i++ {
		x := rtxn(r, 6)
		if leanTxnDepth(x) != goDepth(x.ProtoReflect()) {
			t.Fatalf("depth formula differs: %d vs %d", leanTxnDepth(x), goDepth(x.ProtoReflect()))
		}
	}
	t.Logf("2000 random Txn shapes: txnRespDepth == the decoder's message nesting")
}

// ---------------------------------------------------------------------------------------------------------
// End to end through a real grpc server with etcd's codec, the client with grpc's default codec

type kvSrv struct {
	pb.UnimplementedKVServer
	put     func() *pb.PutResponse
	rng     func() *pb.RangeResponse
	del     func() *pb.DeleteRangeResponse
	txn     func() *pb.TxnResponse
	compact func() *pb.CompactionResponse
}

func (s *kvSrv) Put(context.Context, *pb.PutRequest) (*pb.PutResponse, error)       { return s.put(), nil }
func (s *kvSrv) Range(context.Context, *pb.RangeRequest) (*pb.RangeResponse, error) { return s.rng(), nil }
func (s *kvSrv) DeleteRange(context.Context, *pb.DeleteRangeRequest) (*pb.DeleteRangeResponse, error) {
	return s.del(), nil
}
func (s *kvSrv) Txn(context.Context, *pb.TxnRequest) (*pb.TxnResponse, error) { return s.txn(), nil }
func (s *kvSrv) Compact(context.Context, *pb.CompactionRequest) (*pb.CompactionResponse, error) {
	return s.compact(), nil
}

type leaseSrv struct {
	pb.UnimplementedLeaseServer
	revoke func() *pb.LeaseRevokeResponse
	ka     func() *pb.LeaseKeepAliveResponse
}

func (s *leaseSrv) LeaseRevoke(context.Context, *pb.LeaseRevokeRequest) (*pb.LeaseRevokeResponse, error) {
	return s.revoke(), nil
}
func (s *leaseSrv) LeaseKeepAlive(st pb.Lease_LeaseKeepAliveServer) error {
	for {
		if _, err := st.Recv(); err != nil {
			return nil
		}
		if err := st.Send(s.ka()); err != nil {
			return err
		}
	}
}

func serve(t *testing.T, k *kvSrv, l *leaseSrv) (*grpc.ClientConn, func()) {
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	gs := grpc.NewServer(grpc.CustomCodec(etcdCodec{}), grpc.MaxSendMsgSize(1<<30)) //nolint:staticcheck // as etcd's v3rpc.Server
	pb.RegisterKVServer(gs, k)
	pb.RegisterLeaseServer(gs, l)
	go gs.Serve(lis)
	cc, err := grpc.NewClient(lis.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()),
		grpc.WithDefaultCallOptions(grpc.MaxCallRecvMsgSize(1<<30)))
	if err != nil {
		t.Fatal(err)
	}
	return cc, func() { cc.Close(); gs.Stop() }
}

func TestGrpcEndToEnd(t *testing.T) {
	r := rand.New(rand.NewSource(5))
	var mu sync.Mutex
	var last proto.Message
	keep := func(m proto.Message) proto.Message { mu.Lock(); last = m; mu.Unlock(); return m }
	fill := func(m proto.Message) proto.Message { setAllUF(r, m); return keep(m) }
	k := &kvSrv{
		put:     func() *pb.PutResponse { return fill(rput(r)).(*pb.PutResponse) },
		rng:     func() *pb.RangeResponse { return fill(rrange(r)).(*pb.RangeResponse) },
		del:     func() *pb.DeleteRangeResponse { return fill(rdel(r)).(*pb.DeleteRangeResponse) },
		compact: func() *pb.CompactionResponse { return fill(&pb.CompactionResponse{Header: rhdr(r)}).(*pb.CompactionResponse) },
		txn: func() *pb.TxnResponse {
			for {
				x := rtxn(r, 4)
				if txnOk(x) {
					return fill(x).(*pb.TxnResponse)
				}
			}
		},
	}
	l := &leaseSrv{
		revoke: func() *pb.LeaseRevokeResponse { return fill(&pb.LeaseRevokeResponse{Header: rhdr(r)}).(*pb.LeaseRevokeResponse) },
		ka: func() *pb.LeaseKeepAliveResponse {
			return fill(&pb.LeaseKeepAliveResponse{Header: rhdr(r), ID: int64(r.Uint64()), TTL: rcount(r)}).(*pb.LeaseKeepAliveResponse)
		},
	}
	cc, stop := serve(t, k, l)
	defer stop()
	kc, lc := pb.NewKVClient(cc), pb.NewLeaseClient(cc)
	ctx := context.Background()
	check := func(name string, got proto.Message, err error) {
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		mu.Lock()
		want, _ := toM(last)
		mu.Unlock()
		g, ok := toM(got)
		if g != want || !ok {
			t.Fatalf("%s: client decoded %s, server sent %s", name, g, want)
		}
	}
	for i := 0; i < 200; i++ {
		p, err := kc.Put(ctx, &pb.PutRequest{})
		check("Put", p, err)
		rg, err := kc.Range(ctx, &pb.RangeRequest{})
		check("Range", rg, err)
		d, err := kc.DeleteRange(ctx, &pb.DeleteRangeRequest{})
		check("DeleteRange", d, err)
		c, err := kc.Compact(ctx, &pb.CompactionRequest{})
		check("Compact", c, err)
		x, err := kc.Txn(ctx, &pb.TxnRequest{})
		check("Txn", x, err)
		v, err := lc.LeaseRevoke(ctx, &pb.LeaseRevokeRequest{})
		check("LeaseRevoke", v, err)
	}
	st, err := lc.LeaseKeepAlive(ctx)
	if err != nil {
		t.Fatal(err)
	}
	for i := 0; i < 200; i++ {
		if err := st.Send(&pb.LeaseKeepAliveRequest{ID: 1}); err != nil {
			t.Fatal(err)
		}
		ka, err := st.Recv()
		check("LeaseKeepAlive", ka, err)
	}
	st.CloseSend()
	t.Logf("200 calls of each of Put, Range, DeleteRange, Compact, Txn, LeaseRevoke and 200 KeepAlive replies, random frozen replies with admissible uf at every level: the client's decode is recv at the sent model")

	// the depth boundary end to end
	for _, D := range []int{10000, 10001} {
		m := chain(D)
		k.txn = func() *pb.TxnResponse { return keep(m).(*pb.TxnResponse) }
		x, err := kc.Txn(ctx, &pb.TxnRequest{})
		t.Logf("Txn reply of txnRespDepth %d through grpc: err=%v", D, err)
		if D <= 10000 {
			check("Txn depth", x, err)
		} else if err == nil {
			t.Errorf("depth %d decoded", D)
		}
	}
}

// ---------------------------------------------------------------------------------------------------------
// Concurrent sends of one shared frozen reply (DAG: shared kvs, headers, ops), run with -race

func TestConcurrentSharedSends(t *testing.T) {
	h := hdr()
	k1 := kv("s")
	k1.ProtoReflect().SetUnknown(protoreflect.RawFields(protowire.AppendVarint(protowire.AppendTag(nil, 9, 0), 5)))
	rr := &pb.RangeResponse{Header: h, Kvs: []*mvccpb.KeyValue{k1, k1, k1}, Count: 3}
	op := opRange(rr)
	in := &pb.TxnResponse{Header: h, Responses: []*pb.ResponseOp{op, op}}
	top := &pb.TxnResponse{Header: h, Succeeded: true, Responses: []*pb.ResponseOp{op, opTxn(in), opTxn(in), opPut(&pb.PutResponse{Header: h, PrevKv: k1})}}
	want, _ := toM(top)
	k := &kvSrv{txn: func() *pb.TxnResponse { return top }, rng: func() *pb.RangeResponse { return rr }}
	cc, stop := serve(t, k, &leaseSrv{})
	defer stop()
	kc := pb.NewKVClient(cc)
	var wg sync.WaitGroup
	errs := make(chan error, 1000)
	for g := 0; g < 16; g++ {
		wg.Add(1)
		go func(g int) {
			defer wg.Done()
			for i := 0; i < 50; i++ {
				x, err := kc.Txn(context.Background(), &pb.TxnRequest{})
				if err != nil {
					errs <- err
					return
				}
				if m, _ := toM(x); m != want {
					errs <- fmt.Errorf("decoded %s", m)
				}
				// and the codecs directly, concurrently on the same message
				for _, snd := range senders {
					b, err := snd.enc(top)
					if err != nil {
						errs <- err
						return
					}
					got, err := clientDecode(b, top)
					if err != nil {
						errs <- err
						return
					}
					if m, _ := toM(got); m != want {
						errs <- fmt.Errorf("%s decoded %s", snd.name, m)
					}
				}
			}
		}(g)
	}
	wg.Wait()
	close(errs)
	for err := range errs {
		t.Error(err)
	}
	t.Logf("16 goroutines x 50: concurrent grpc Txn replies of one shared (DAG) frozen reply + concurrent direct marshals: all decode to %d-byte model", len(want))
}

// Range's owned Kvs: the decode's elements are distinct fresh KeyValues even when the sender repeats one pointer.
func TestRangeKvsFreshAtReceiver(t *testing.T) {
	k := kv("s")
	sent := &pb.RangeResponse{Header: hdr(), Kvs: []*mvccpb.KeyValue{k, k, k}, Count: 3}
	for _, snd := range senders {
		b, _ := snd.enc(sent)
		got, err := clientDecode(b, sent)
		if err != nil {
			t.Fatal(err)
		}
		g := got.(*pb.RangeResponse)
		if len(g.Kvs) != 3 || g.Kvs[0] == g.Kvs[1] || g.Kvs[1] == g.Kvs[2] || g.Kvs[0] == k {
			t.Fatalf("%s: decoded Kvs alias", snd.name)
		}
		g.Kvs[0] = nil // the receiver owns the slice cells (k8s' store writes resp.Kvs[i] = nil)
	}
	t.Logf("a sent Kvs repeating one pointer decodes to three distinct fresh KeyValues in a fresh slice")
}
