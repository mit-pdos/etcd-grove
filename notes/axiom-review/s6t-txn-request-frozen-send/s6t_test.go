package s6t

// Review s13r (grpc lead 13, #81): fresh non-author review of S6T, the registered Txn request model's
// `send` frozen (client/v3/InvKVConn.lean `pbTxnRequest`):
//
//   send inp t := ∃ req, inp ↦ req ∗ txnReqFrozenAt req t ∗
//                 ⌜req.unknownFields' = slice.nil ∧ txnModelDepth t ≤ EtcdPb.pbRecursionLimit⌝
//
// with txnReqFrozenAt (TxnReqModelBase.lean): the three slices ↦*□ frozen elements (cmpRoC, reqOpsRoC: each
// level `pbMsg … c.uf`), a content c with txnReqToM c = t, txnReqUfNil c (every level's unknown fields []),
// txnReqOkM c (codes in the enumerations, oneof member fits the target, every RequestOp has a member, an
// IgnoreValue put carries no value). `wireLen := txnWireLen` (InvEtcdTxn.lean, each reference counted),
// `recv r t := txn.txnRequestIs r t ∗ txnWireOk r t` (txn/Requests.lean, InvKVConn.lean).
//
// Codecs at the pins: the client sends with grpc v1.84's default codec (encoding/proto codecV2:
// proto.Size, then MarshalOptions{UseCachedSize: true}); the server decodes with etcd's codec
// (server/etcdserver/api/v3rpc/codec.go: golang/protobuf v1.5.4 proto.Unmarshal, protobuf-go v1.36.12).
//
//   TestF10TxnCasesExcluded      item 2: the F10 sweep's Txn cases, every level: the injected record overrides
//                                the decode, and the message violates the new send (the conjunct named)
//   TestTxnEndToEndExcluded      item 2: inner compare version 1 arriving as 9 (real grpc): violates txnReqUfNil
//   TestTxnSizeAmplifiedExcluded item 2: the 2^20-shared put with 2^28 unknown bytes: violates txnReqUfNil
//                                (the panic itself is the sweep's; here only the exclusion and a small replica)
//   TestTxnDepthBoundary         item 2: decode (etcd codec, and through a real grpc server) succeeds iff
//                                txnModelDepth <= 10000; encode never fails
//   TestFixedPartWorstCase       item 3: each element's fixed part at its widest is below wireSlack = 256
//   TestRandomFrozenDAGs         items 3, 4: random admitted shared DAGs (depth <= 3 txn levels): proto.Size <=
//                                txnWireLen (per reference), and the server's decode read as recv reads it is
//                                the sent model, with txnWireOk's facts
//   TestGrpcEndToEndRandom       items 3, 4 through a real grpc server with etcd's codec
//   TestConcurrentSharedInvokes  item 5: concurrent Invokes of requests sharing frozen sub-messages (-race):
//                                grpc writes only size caches; the shared messages are unchanged after

import (
	"bytes"
	"context"
	"fmt"
	"hash/fnv"
	"math"
	"math/rand"
	"net"
	"strings"
	"sync"
	"testing"

	protov1 "github.com/golang/protobuf/proto" //nolint:staticcheck
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/encoding"
	gproto "google.golang.org/grpc/encoding/proto"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
)

// etcd's server codec, verbatim (v3rpc/codec.go, minus the metrics).
type etcdCodec struct{}

func (etcdCodec) Marshal(v any) ([]byte, error) { return protov1.Marshal(v.(protov1.Message)) }
func (etcdCodec) Unmarshal(data []byte, v any) error {
	return protov1.Unmarshal(data, v.(protov1.Message))
}
func (etcdCodec) String() string { return "proto" }

func clientMarshal(m proto.Message) ([]byte, error) {
	bs, err := encoding.GetCodecV2(gproto.Name).Marshal(m)
	if err != nil {
		return nil, err
	}
	return bs.Materialize(), nil
}

func serverDecode(b []byte) (*pb.TxnRequest, error) {
	got := &pb.TxnRequest{}
	return got, etcdCodec{}.Unmarshal(b, got)
}

// ---------------------------------------------------------------------------------------------------------
// The new send, mirrored as a Go predicate on a *pb.TxnRequest (sender side). Returns "" if admitted, else
// the conjunct violated. Walks the Go pointers (each reference), so it also sees shared sub-messages.

const pbRecursionLimit = 10000

func ufEmpty(m proto.Message) bool { return len(m.ProtoReflect().GetUnknown()) == 0 }

// txnReqOkM's comparison part (cmpOkM): codes in the enumerations, oneof member fits the target (or none).
func cmpOk(c *pb.Compare) bool {
	if c.Target < 0 || c.Target > 4 || c.Result < 0 || c.Result > 3 {
		return false
	}
	switch c.TargetUnion.(type) {
	case nil:
		return true
	case *pb.Compare_Version:
		return c.Target == pb.Compare_VERSION
	case *pb.Compare_CreateRevision:
		return c.Target == pb.Compare_CREATE
	case *pb.Compare_ModRevision:
		return c.Target == pb.Compare_MOD
	case *pb.Compare_Value:
		return c.Target == pb.Compare_VALUE
	case *pb.Compare_Lease:
		return c.Target == pb.Compare_LEASE
	}
	return false
}

func violatesTxn(r *pb.TxnRequest, outer bool) string {
	if r == nil {
		return "frozen: l ≠ null"
	}
	if !ufEmpty(r) {
		if outer {
			return "req.unknownFields' = slice.nil (outer)"
		}
		return "txnReqUfNil (nested TxnRequest level, pbMsg TxnRequest l uf)"
	}
	for _, c := range r.Compare {
		if c == nil {
			return "cmpRoC: l ≠ null"
		}
		if !ufEmpty(c) {
			return "txnReqUfNil (Compare level, cmpRoC's pbMsg Compare l c.uf)"
		}
		if !cmpOk(c) {
			return "txnReqOkM (cmpOkM)"
		}
		if u, ok := c.TargetUnion.(*pb.Compare_Version); ok && u == nil {
			return "cmpTUAt: p ≠ null"
		}
	}
	for _, ops := range [][]*pb.RequestOp{r.Success, r.Failure} {
		for _, op := range ops {
			if s := violatesOp(op); s != "" {
				return s
			}
		}
	}
	return ""
}

func violatesOp(op *pb.RequestOp) string {
	if op == nil {
		return "reqOpRoC: l ≠ null"
	}
	if !ufEmpty(op) {
		return "txnReqUfNil (RequestOp level, reqOpRoC's pbMsg RequestOp l uf)"
	}
	switch x := op.Request.(type) {
	case nil:
		return "txnReqOkM (reqOpOkM: no member)"
	case *pb.RequestOp_RequestRange:
		if x.RequestRange == nil {
			return "reqOpURo: q frozen (≠ null)"
		}
		if !ufEmpty(x.RequestRange) {
			return "txnReqUfNil (RangeRequest member level)"
		}
	case *pb.RequestOp_RequestPut:
		if x.RequestPut == nil {
			return "reqOpURo: q frozen (≠ null)"
		}
		if !ufEmpty(x.RequestPut) {
			return "txnReqUfNil (PutRequest member level)"
		}
		if x.RequestPut.IgnoreValue && len(x.RequestPut.Value) != 0 {
			return "txnReqOkM (IgnoreValue put with a value)"
		}
	case *pb.RequestOp_RequestDeleteRange:
		if x.RequestDeleteRange == nil {
			return "reqOpURo: q frozen (≠ null)"
		}
		if !ufEmpty(x.RequestDeleteRange) {
			return "txnReqUfNil (DeleteRangeRequest member level)"
		}
	case *pb.RequestOp_RequestTxn:
		return violatesTxn(x.RequestTxn, false)
	}
	return ""
}

func violates(r *pb.TxnRequest) string {
	if s := violatesTxn(r, true); s != "" {
		return s
	}
	if d := txnModelDepth(r); d > pbRecursionLimit {
		return fmt.Sprintf("txnModelDepth t ≤ pbRecursionLimit (depth %d)", d)
	}
	return ""
}

// ---------------------------------------------------------------------------------------------------------
// The model (TxnModelDepth.lean, InvEtcdTxn.lean, TxnReqModelBase.lean, InvCmp.lean, txn/Requests.lean)

func txnModelDepth(r *pb.TxnRequest) int {
	m := 0
	if len(r.Compare) > 0 {
		m = 1
	}
	if d := opsDepth(r.Success); d > m {
		m = d
	}
	if d := opsDepth(r.Failure); d > m {
		m = d
	}
	return 1 + m
}

func opsDepth(ops []*pb.RequestOp) int {
	m := 0
	for _, op := range ops {
		d := 2
		if t, ok := op.Request.(*pb.RequestOp_RequestTxn); ok {
			d = 1 + txnModelDepth(t.RequestTxn)
		}
		if d > m {
			m = d
		}
	}
	return m
}

const wireSlack = 256

// txnWireLen of the sender's model (txnReqToM c), each reference counted. A get's opWireLen counts the
// key, the range end the model holds (rangeReqToM: the content's bytes) and the empty value; a put's
// putTxnOp: put/putKeep k+v, putIgnVal k (reqOpOkM: an IgnoreValue put's value is empty anyway).
func txnWireLen(r *pb.TxnRequest) int {
	n := 0
	for _, c := range r.Compare {
		n += cmpWireLen(c)
	}
	for _, op := range r.Success {
		n += opWireLen(op)
	}
	for _, op := range r.Failure {
		n += opWireLen(op)
	}
	return n
}

func cmpVal(c *pb.Compare) []byte {
	if v, ok := c.TargetUnion.(*pb.Compare_Value); ok {
		return v.Value
	}
	return nil
}

func cmpNum(c *pb.Compare) int64 {
	switch u := c.TargetUnion.(type) {
	case *pb.Compare_Version:
		return u.Version
	case *pb.Compare_CreateRevision:
		return u.CreateRevision
	case *pb.Compare_ModRevision:
		return u.ModRevision
	case *pb.Compare_Lease:
		return u.Lease
	}
	return 0
}

func cmpWireLen(c *pb.Compare) int { return len(c.Key) + len(c.RangeEnd) + len(cmpVal(c)) + wireSlack }

func opWireLen(op *pb.RequestOp) int {
	switch x := op.Request.(type) {
	case *pb.RequestOp_RequestRange:
		return len(x.RequestRange.Key) + len(x.RequestRange.RangeEnd) + wireSlack
	case *pb.RequestOp_RequestDeleteRange:
		return len(x.RequestDeleteRange.Key) + len(x.RequestDeleteRange.RangeEnd) + wireSlack
	case *pb.RequestOp_RequestPut:
		p := x.RequestPut
		if p.IgnoreValue {
			return len(p.Key) + wireSlack
		}
		return len(p.Key) + len(p.Value) + wireSlack
	case *pb.RequestOp_RequestTxn:
		return txnWireLen(x.RequestTxn) + wireSlack
	}
	panic("no member")
}

// The model as a canonical string. side "send": txnReqToM of the content (range ends as their bytes);
// side "recv": what txn.txnRequestIs reads (rangeEndOf: nil -> "", empty non-nil -> "\x00", else bytes),
// and it also checks the shape facts recv asks of the decoded copy (compareIs: union wrapper fits the
// target and is not a typed nil; rangeRequestIs/deleteRangeRequestIs/compareIs: RangeEnd nil or not empty;
// requestOpIs: a member, non-nil).
func rangeEnd(side string, b []byte) string {
	if side == "send" {
		return string(b)
	}
	if b == nil {
		return ""
	}
	if len(b) == 0 {
		return "\x00"
	}
	return string(b)
}

type shapeErr struct{ s string }

func modelTxn(side string, r *pb.TxnRequest) string {
	var sb strings.Builder
	sb.WriteString("txn{")
	for _, c := range r.Compare {
		if side == "recv" {
			if c.RangeEnd != nil && len(c.RangeEnd) == 0 {
				panic(shapeErr{"compare RangeEnd empty non-nil"})
			}
			if !cmpOk(c) {
				panic(shapeErr{"compare union does not fit the target"})
			}
		}
		fmt.Fprintf(&sb, "cmp(%q,%q,t%d,o%d,n%d,v%q)", c.Key, rangeEnd(side, c.RangeEnd), c.Target, c.Result,
			cmpNum(c), cmpVal(c))
	}
	sb.WriteString("|then:")
	modelOps(side, &sb, r.Success)
	sb.WriteString("|else:")
	modelOps(side, &sb, r.Failure)
	sb.WriteString("}")
	return sb.String()
}

func modelOps(side string, sb *strings.Builder, ops []*pb.RequestOp) {
	for _, op := range ops {
		switch x := op.Request.(type) {
		case *pb.RequestOp_RequestRange:
			q := x.RequestRange
			if side == "recv" && q.RangeEnd != nil && len(q.RangeEnd) == 0 {
				panic(shapeErr{"range RangeEnd empty non-nil"})
			}
			fmt.Fprintf(sb, "get(%q,%q,%d,%d,%d,%d,%v,%v,%v,%d,%d,%d,%d)", q.Key, rangeEnd(side, q.RangeEnd),
				q.Revision, q.Limit, q.SortOrder, q.SortTarget, q.Serializable, q.KeysOnly, q.CountOnly,
				q.MinModRevision, q.MaxModRevision, q.MinCreateRevision, q.MaxCreateRevision)
		case *pb.RequestOp_RequestPut:
			p := x.RequestPut
			// putTxnOp (putOpOf ...)
			switch {
			case p.IgnoreValue && p.IgnoreLease:
				fmt.Fprintf(sb, "putIgnVal(%q,none)", p.Key)
			case p.IgnoreValue:
				fmt.Fprintf(sb, "putIgnVal(%q,%d)", p.Key, p.Lease)
			case p.IgnoreLease:
				fmt.Fprintf(sb, "putKeep(%q,%q)", p.Key, p.Value)
			default:
				fmt.Fprintf(sb, "put(%q,%q,%d)", p.Key, p.Value, p.Lease)
			}
		case *pb.RequestOp_RequestDeleteRange:
			d := x.RequestDeleteRange
			if side == "recv" && d.RangeEnd != nil && len(d.RangeEnd) == 0 {
				panic(shapeErr{"delete RangeEnd empty non-nil (txnWireOk)"})
			}
			fmt.Fprintf(sb, "del(%q,%q,%v)", d.Key, rangeEnd(side, d.RangeEnd), d.PrevKv)
		case *pb.RequestOp_RequestTxn:
			if side == "recv" && x.RequestTxn == nil {
				panic(shapeErr{"nil nested txn"})
			}
			sb.WriteString(modelTxn(side, x.RequestTxn))
		default:
			if side == "recv" {
				panic(shapeErr{"RequestOp without a member"})
			}
		}
		sb.WriteString(";")
	}
}

func recvModel(r *pb.TxnRequest) (s string, err error) {
	defer func() {
		if x := recover(); x != nil {
			if e, ok := x.(shapeErr); ok {
				err = fmt.Errorf("%s", e.s)
				return
			}
			panic(x)
		}
	}()
	return modelTxn("recv", r), nil
}

// ---------------------------------------------------------------------------------------------------------
// Item 2: the F10 sweep's Txn cases (f10-sweep-gotest/f10_test.go: txnReq, levels, record), every level.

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
		if fd.Kind() != protoreflect.MessageKind || fd.IsMap() {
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

func txnReq() *pb.TxnRequest {
	inner := &pb.TxnRequest{
		Compare: []*pb.Compare{{Result: pb.Compare_EQUAL, Target: pb.Compare_VERSION, Key: []byte("b"),
			TargetUnion: &pb.Compare_Version{Version: 1}}},
		Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestRange{RequestRange: &pb.RangeRequest{Key: []byte("b")}}}},
	}
	return &pb.TxnRequest{
		Compare: []*pb.Compare{{Result: pb.Compare_GREATER, Target: pb.Compare_MOD, Key: []byte("a"),
			TargetUnion: &pb.Compare_ModRevision{ModRevision: 3}}},
		Success: []*pb.RequestOp{
			{Request: &pb.RequestOp_RequestPut{RequestPut: &pb.PutRequest{Key: []byte("a"), Value: []byte("1")}}},
			{Request: &pb.RequestOp_RequestTxn{RequestTxn: inner}},
		},
		Failure: []*pb.RequestOp{{Request: &pb.RequestOp_RequestDeleteRange{RequestDeleteRange: &pb.DeleteRangeRequest{Key: []byte("a")}}}},
	}
}

// Every declared field of the level (not just the sweep's one pick), injected as one unknown record with a
// value other than the level's: a scalar changed, bytes "injected", a message field present and empty.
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
		var b []byte
		switch fd.Kind() {
		case protoreflect.BoolKind, protoreflect.EnumKind, protoreflect.Int32Kind, protoreflect.Int64Kind,
			protoreflect.Uint32Kind, protoreflect.Uint64Kind:
			var cur uint64
			if !fd.IsList() && m.Has(fd) {
				switch fd.Kind() {
				case protoreflect.BoolKind:
					if m.Get(fd).Bool() {
						cur = 1
					}
				case protoreflect.EnumKind:
					cur = uint64(m.Get(fd).Enum())
				case protoreflect.Int32Kind, protoreflect.Int64Kind:
					cur = uint64(m.Get(fd).Int())
				default:
					cur = m.Get(fd).Uint()
				}
			}
			nv := cur + 1
			if fd.Kind() == protoreflect.BoolKind {
				nv = 1 - cur
			}
			b = protowire.AppendVarint(protowire.AppendTag(nil, n, protowire.VarintType), nv)
		case protoreflect.StringKind, protoreflect.BytesKind:
			b = protowire.AppendBytes(protowire.AppendTag(nil, n, protowire.BytesType), []byte("injected"))
		case protoreflect.MessageKind:
			var inner []byte
			if !fd.IsList() && m.Has(fd) {
				// present: an empty record would merge as a no-op; inject a record of the member that
				// changes one of its scalar or bytes fields (merged into it by the decoder)
				ins := injections(m.Get(fd).Message())
				for _, in := range ins {
					if in.fd.Kind() != protoreflect.MessageKind {
						inner = in.rec
						break
					}
				}
				if inner == nil && len(ins) > 0 { // only message fields (a TxnRequest): a list gains an element
					inner = ins[0].rec
				}
			}
			b = protowire.AppendBytes(protowire.AppendTag(nil, n, protowire.BytesType), inner)
		default:
			continue
		}
		out = append(out, struct {
			fd  protoreflect.FieldDescriptor
			rec []byte
		}{fd, b})
	}
	return out
}

func TestF10TxnCasesExcluded(t *testing.T) {
	var ls [][]step
	levels(txnReq().ProtoReflect(), nil, &ls)
	if v := violates(txnReq()); v != "" {
		t.Fatalf("base message not admitted: %s", v)
	}
	sendModel := modelTxn("send", txnReq())
	if txnModelDepth(txnReq()) != 5 {
		t.Fatalf("depth %d", txnModelDepth(txnReq()))
	}
	count := 0
	for _, p := range ls {
		base := txnReq()
		for _, inj := range injections(at(base.ProtoReflect(), p)) {
			sent := txnReq()
			lvl := at(sent.ProtoReflect(), p)
			lvl.SetUnknown(protoreflect.RawFields(inj.rec))
			v := violates(sent)
			if v == "" {
				t.Errorf("%s %s: injected, but admitted by the new send", pathStr(p), inj.fd.Name())
				continue
			}
			b, err := clientMarshal(sent)
			if err != nil {
				t.Fatal(err)
			}
			got, err := serverDecode(b)
			if err != nil {
				t.Fatal(err)
			}
			gm, err := recvModel(got)
			changed := err != nil || gm != sendModel
			// protobuf may also differ at the Go level with the same model (e.g. a oneof member present);
			// count proto inequality as an override of the decode too.
			model := txnReq()
			if !changed && proto.Equal(model, got) {
				t.Errorf("%s %s: injected, decoded unchanged", pathStr(p), inj.fd.Name())
				continue
			}
			count++
			t.Logf("%-58s unknown %-20s -> excluded by %-62s decode overridden (model changed: %v)",
				pathStr(p), inj.fd.Name(), v, changed)
		}
	}
	t.Logf("%d levels, %d injections, all excluded and all overriding the decode", len(ls), count)
}

// ---------------------------------------------------------------------------------------------------------
// Item 2: TestTxnEndToEnd (inner compare version 1 arriving as 9), through a real grpc server.

type kvSrv struct {
	pb.UnimplementedKVServer
	got chan *pb.TxnRequest
}

func (s *kvSrv) Txn(ctx context.Context, r *pb.TxnRequest) (*pb.TxnResponse, error) {
	if s.got != nil {
		s.got <- r
		return &pb.TxnResponse{}, nil
	}
	// no channel: answer with a hash of the decoded request's recv model (TestConcurrentSharedInvokes)
	m, err := recvModel(r)
	if err != nil {
		return nil, err
	}
	return &pb.TxnResponse{Header: &pb.ResponseHeader{Revision: modelHash(m)}}, nil
}

func modelHash(s string) int64 {
	h := fnv.New64a()
	h.Write([]byte(s))
	return int64(h.Sum64() >> 1)
}

func startServer(t *testing.T, s *kvSrv) (pb.KVClient, func()) {
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	gs := grpc.NewServer(grpc.CustomCodec(etcdCodec{}), grpc.MaxRecvMsgSize(math.MaxInt32)) //nolint:staticcheck
	pb.RegisterKVServer(gs, s)
	go gs.Serve(lis)
	cc, err := grpc.NewClient(lis.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	return pb.NewKVClient(cc), func() { cc.Close(); gs.Stop() }
}

func TestTxnEndToEndExcluded(t *testing.T) {
	s := &kvSrv{got: make(chan *pb.TxnRequest, 1)}
	cl, stop := startServer(t, s)
	defer stop()
	r := txnReq()
	cmp := r.Success[1].GetRequestTxn().Compare[0]
	cmp.ProtoReflect().SetUnknown(protoreflect.RawFields(protowire.AppendVarint(protowire.AppendTag(nil, 4, protowire.VarintType), 9)))
	v := violates(r)
	if v == "" {
		t.Fatal("admitted")
	}
	if _, err := cl.Txn(context.Background(), r); err != nil {
		t.Fatal(err)
	}
	got := <-s.got
	gv := got.Success[1].GetRequestTxn().Compare[0].GetVersion()
	t.Logf("sent inner compare version %d (model), server decoded %d; excluded by %s", cmp.GetVersion(), gv, v)
	if gv != 9 {
		t.Fatal("expected the injected version")
	}
}

// ---------------------------------------------------------------------------------------------------------
// Item 2: TestTxnSizeAmplifiedByUnknownFields: excluded (the shared put's unknown fields), and a small
// replica showing proto.Size counts the shared unknown bytes per reference while txnWireLen does not.

func TestTxnSizeAmplifiedExcluded(t *testing.T) {
	for _, sz := range []struct{ n, uf int }{{1 << 20, 1 << 28}, {1 << 10, 1 << 16}} {
		payload := make([]byte, sz.uf-16)
		uf := protowire.AppendBytes(protowire.AppendTag(nil, 100, protowire.BytesType), payload)
		put := &pb.PutRequest{Key: []byte("k"), Value: []byte("v")}
		put.ProtoReflect().SetUnknown(protoreflect.RawFields(uf))
		op := &pb.RequestOp{Request: &pb.RequestOp_RequestPut{RequestPut: put}}
		ops := make([]*pb.RequestOp, sz.n)
		for i := range ops {
			ops[i] = op
		}
		req := &pb.TxnRequest{Success: ops}
		v := violates(req)
		if v == "" {
			t.Fatal("admitted")
		}
		wl := txnWireLen(req)
		if sz.n == 1<<10 {
			ps := proto.Size(req)
			t.Logf("n=%d uf=%d: txnWireLen %d, proto.Size %d (bound false), excluded by %s", sz.n, sz.uf, wl, ps, v)
			if ps <= wl {
				t.Fatal("expected the bound to fail on the replica")
			}
		} else {
			t.Logf("n=%d uf=%d: txnWireLen %d < 2^32 = %v; excluded by %s", sz.n, sz.uf, wl, wl < 1<<32, v)
		}
	}
}

// ---------------------------------------------------------------------------------------------------------
// Item 2 (depth): requests at model depth d, decoded by etcd's codec and by a real grpc server.

// A chain of nested transactions with model depth exactly d (d >= 2).
func chain(d int) *pb.TxnRequest {
	// innermost: d odd -> TxnRequest{Success:[Range]} (depth 3) or d=... ; d even -> TxnRequest{Compare:[c]}
	// (depth 2); each wrap TxnRequest{Success:[RequestOp{Txn: inner}]} adds 2.
	var r *pb.TxnRequest
	base := 2
	if d%2 == 1 {
		base = 3
		r = &pb.TxnRequest{Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestRange{RequestRange: &pb.RangeRequest{Key: []byte("k")}}}}}
	} else {
		r = &pb.TxnRequest{Compare: []*pb.Compare{{Key: []byte("k"), TargetUnion: &pb.Compare_Version{Version: 1}}}}
	}
	for x := base; x < d; x += 2 {
		r = &pb.TxnRequest{Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestTxn{RequestTxn: r}}}}
	}
	return r
}

func TestTxnDepthBoundary(t *testing.T) {
	s := &kvSrv{got: make(chan *pb.TxnRequest, 1)}
	cl, stop := startServer(t, s)
	defer stop()
	for _, d := range []int{2, 3, 9998, 9999, 10000, 10001, 10002, 10003} {
		r := chain(d)
		if got := txnModelDepth(r); got != d {
			t.Fatalf("chain(%d) has depth %d", d, got)
		}
		v := violates(r)
		b, err := clientMarshal(r)
		if err != nil {
			t.Fatalf("depth %d: encode failed: %v", d, err)
		}
		_, derr := serverDecode(b)
		_, gerr := cl.Txn(context.Background(), r)
		if gerr == nil {
			<-s.got
		}
		t.Logf("depth %5d: admitted=%-5v encode ok (%d bytes); etcd codec decode err=%v; grpc Txn err=%v",
			d, v == "", len(b), derr, gerr)
		if v == "" && (derr != nil || gerr != nil) {
			t.Errorf("depth %d admitted but the server cannot decode", d)
		}
		if d > pbRecursionLimit && derr == nil {
			t.Errorf("depth %d: decoded (the conjunct is not tight)", d)
		}
	}
}

// ---------------------------------------------------------------------------------------------------------
// Item 3: each element's fixed part at its widest (every scalar at its longest varint, lengths with 5-byte
// varints) is below wireSlack. Measured as proto.Size of the element inside a TxnRequest minus the bytes
// the model counts.

func TestFixedPartWorstCase(t *testing.T) {
	big := bytes.Repeat([]byte("x"), 1<<28) // a 5-byte length varint
	neg := int64(-1)
	cases := []struct {
		name string
		r    *pb.TxnRequest
	}{
		{"range", &pb.TxnRequest{Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestRange{RequestRange: &pb.RangeRequest{
			Key: big, RangeEnd: big, Limit: neg, Revision: neg, SortOrder: -1, SortTarget: -1, Serializable: true,
			KeysOnly: true, CountOnly: true, MinModRevision: neg, MaxModRevision: neg, MinCreateRevision: neg,
			MaxCreateRevision: neg}}}}}},
		{"put", &pb.TxnRequest{Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestPut{RequestPut: &pb.PutRequest{
			Key: big, Value: big, Lease: neg, PrevKv: true, IgnoreLease: true}}}}}},
		{"putIgnVal", &pb.TxnRequest{Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestPut{RequestPut: &pb.PutRequest{
			Key: big, Lease: neg, PrevKv: true, IgnoreValue: true}}}}}},
		{"delete", &pb.TxnRequest{Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestDeleteRange{RequestDeleteRange: &pb.DeleteRangeRequest{
			Key: big, RangeEnd: big, PrevKv: true}}}}}},
		{"compare-version", &pb.TxnRequest{Compare: []*pb.Compare{{Result: pb.Compare_NOT_EQUAL, Target: pb.Compare_VERSION,
			Key: big, RangeEnd: big, TargetUnion: &pb.Compare_Version{Version: neg}}}}},
		{"compare-value", &pb.TxnRequest{Compare: []*pb.Compare{{Result: pb.Compare_NOT_EQUAL, Target: pb.Compare_VALUE,
			Key: big, RangeEnd: big, TargetUnion: &pb.Compare_Value{Value: big}}}}},
		{"nested-txn", &pb.TxnRequest{Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestTxn{RequestTxn: &pb.TxnRequest{
			Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestPut{RequestPut: &pb.PutRequest{Key: big}}}}}}}}}},
	}
	for _, c := range cases {
		if v := violates(c.r); v != "" {
			t.Fatalf("%s not admitted: %s", c.name, v)
		}
		ps, wl := proto.Size(c.r), txnWireLen(c.r)
		t.Logf("%-18s proto.Size %d, txnWireLen %d, slack left %d", c.name, ps, wl, wl-ps)
		if ps > wl {
			t.Errorf("%s: bound false", c.name)
		}
	}
}

// ---------------------------------------------------------------------------------------------------------
// Items 3, 4: random admitted shared DAGs.

type gen struct {
	rng  *rand.Rand
	cmps []*pb.Compare
	ops  []*pb.RequestOp
}

func (g *gen) bytesv() []byte {
	switch g.rng.Intn(8) {
	case 0:
		return nil
	case 1:
		return []byte{} // empty non-nil: proto3 omits it, decoded nil
	case 2:
		return bytes.Repeat([]byte{byte(g.rng.Intn(256))}, 128+g.rng.Intn(300)) // 2-byte length
	case 3:
		if g.rng.Intn(20) == 0 {
			return bytes.Repeat([]byte("y"), 1<<14+g.rng.Intn(1000)) // 3-byte length
		}
	}
	b := make([]byte, 1+g.rng.Intn(8))
	g.rng.Read(b)
	return b
}

func (g *gen) i64() int64 {
	switch g.rng.Intn(6) {
	case 0:
		return 0
	case 1:
		return -1 - g.rng.Int63n(1<<40)
	case 2:
		return math.MaxInt64
	case 3:
		return math.MinInt64
	}
	return g.rng.Int63n(1 << 20)
}

func (g *gen) i32() int32 {
	switch g.rng.Intn(4) {
	case 0:
		return 0
	case 1:
		return -1 - g.rng.Int31n(100)
	case 2:
		return math.MaxInt32
	}
	return g.rng.Int31n(3)
}

func (g *gen) cmp() *pb.Compare {
	if len(g.cmps) > 0 && g.rng.Intn(3) == 0 {
		return g.cmps[g.rng.Intn(len(g.cmps))] // shared
	}
	c := &pb.Compare{Result: pb.Compare_CompareResult(g.rng.Intn(4)), Target: pb.Compare_CompareTarget(g.rng.Intn(5)),
		Key: g.bytesv(), RangeEnd: g.bytesv()}
	if g.rng.Intn(4) != 0 {
		switch c.Target {
		case pb.Compare_VERSION:
			c.TargetUnion = &pb.Compare_Version{Version: g.i64()}
		case pb.Compare_CREATE:
			c.TargetUnion = &pb.Compare_CreateRevision{CreateRevision: g.i64()}
		case pb.Compare_MOD:
			c.TargetUnion = &pb.Compare_ModRevision{ModRevision: g.i64()}
		case pb.Compare_VALUE:
			c.TargetUnion = &pb.Compare_Value{Value: g.bytesv()}
		case pb.Compare_LEASE:
			c.TargetUnion = &pb.Compare_Lease{Lease: g.i64()}
		}
	}
	g.cmps = append(g.cmps, c)
	return c
}

func (g *gen) op(lvl int) *pb.RequestOp {
	if len(g.ops) > 0 && g.rng.Intn(3) == 0 {
		return g.ops[g.rng.Intn(len(g.ops))] // shared (possibly a nested txn)
	}
	var op *pb.RequestOp
	k := g.rng.Intn(4)
	if lvl >= 3 && k == 3 {
		k = g.rng.Intn(3)
	}
	switch k {
	case 0:
		op = &pb.RequestOp{Request: &pb.RequestOp_RequestRange{RequestRange: &pb.RangeRequest{
			Key: g.bytesv(), RangeEnd: g.bytesv(), Limit: g.i64(), Revision: g.i64(), SortOrder: pb.RangeRequest_SortOrder(g.i32()),
			SortTarget: pb.RangeRequest_SortTarget(g.i32()), Serializable: g.rng.Intn(2) == 0, KeysOnly: g.rng.Intn(2) == 0,
			CountOnly: g.rng.Intn(2) == 0, MinModRevision: g.i64(), MaxModRevision: g.i64(), MinCreateRevision: g.i64(),
			MaxCreateRevision: g.i64()}}}
	case 1:
		p := &pb.PutRequest{Key: g.bytesv(), Value: g.bytesv(), Lease: g.i64(), PrevKv: g.rng.Intn(2) == 0,
			IgnoreValue: g.rng.Intn(3) == 0, IgnoreLease: g.rng.Intn(3) == 0}
		if p.IgnoreValue && g.rng.Intn(2) == 0 {
			p.Value = nil
		} else if p.IgnoreValue {
			p.Value = []byte{}
		}
		op = &pb.RequestOp{Request: &pb.RequestOp_RequestPut{RequestPut: p}}
	case 2:
		op = &pb.RequestOp{Request: &pb.RequestOp_RequestDeleteRange{RequestDeleteRange: &pb.DeleteRangeRequest{
			Key: g.bytesv(), RangeEnd: g.bytesv(), PrevKv: g.rng.Intn(2) == 0}}}
	case 3:
		op = &pb.RequestOp{Request: &pb.RequestOp_RequestTxn{RequestTxn: g.txn(lvl + 1)}}
	}
	g.ops = append(g.ops, op)
	return op
}

func (g *gen) txn(lvl int) *pb.TxnRequest {
	r := &pb.TxnRequest{}
	for i := g.rng.Intn(4); i > 0; i-- {
		r.Compare = append(r.Compare, g.cmp())
	}
	for i := g.rng.Intn(5); i > 0; i-- {
		r.Success = append(r.Success, g.op(lvl))
	}
	for i := g.rng.Intn(4); i > 0; i-- {
		r.Failure = append(r.Failure, g.op(lvl))
	}
	return r
}

func newGen(seed int64) *gen { return &gen{rng: rand.New(rand.NewSource(seed))} }

func checkOne(t *testing.T, r *pb.TxnRequest, decode func([]byte) (*pb.TxnRequest, error)) (int, int) {
	if v := violates(r); v != "" {
		t.Fatalf("generator produced a non-admitted message: %s", v)
	}
	ps, wl := proto.Size(r), txnWireLen(r)
	if ps > wl {
		t.Errorf("proto.Size %d > txnWireLen %d", ps, wl)
	}
	b, err := clientMarshal(r)
	if err != nil {
		t.Fatal(err)
	}
	if len(b) != ps {
		t.Errorf("encoded %d bytes, proto.Size %d", len(b), ps)
	}
	got, err := decode(b)
	if err != nil {
		t.Fatalf("server decode: %v", err)
	}
	rm, err := recvModel(got)
	if err != nil {
		t.Fatalf("recv shape: %v", err)
	}
	if sm := modelTxn("send", r); rm != sm {
		t.Fatalf("recv model differs:\n send %s\n recv %s", sm, rm)
	}
	if !ufEmpty(got) {
		t.Fatal("decoded unknown fields")
	}
	return ps, wl
}

func TestRandomFrozenDAGs(t *testing.T) {
	const N = 20000
	shared, maxPs, minSlack := 0, 0, math.MaxInt
	for i := 0; i < N; i++ {
		g := newGen(int64(i))
		r := g.txn(1)
		ps, wl := checkOne(t, r, serverDecode)
		if txnWireLen(r) > 0 && countRefs(r) > countDistinct(r) {
			shared++
		}
		if ps > maxPs {
			maxPs = ps
		}
		if wl-ps < minSlack && ps > 0 {
			minSlack = wl - ps
		}
	}
	t.Logf("%d random admitted requests (%d with a shared sub-message), max proto.Size %d, min (txnWireLen - Size) %d; "+
		"every decode read as recv reads it equals the sent model", N, shared, maxPs, minSlack)
}

func countRefs(r *pb.TxnRequest) int {
	n := len(r.Compare)
	for _, ops := range [][]*pb.RequestOp{r.Success, r.Failure} {
		for _, op := range ops {
			n++
			if x, ok := op.Request.(*pb.RequestOp_RequestTxn); ok {
				n += countRefs(x.RequestTxn)
			}
		}
	}
	return n
}

func countDistinct(r *pb.TxnRequest) int {
	seen := map[any]bool{}
	var walk func(r *pb.TxnRequest)
	walk = func(r *pb.TxnRequest) {
		for _, c := range r.Compare {
			seen[c] = true
		}
		for _, ops := range [][]*pb.RequestOp{r.Success, r.Failure} {
			for _, op := range ops {
				seen[op] = true
				if x, ok := op.Request.(*pb.RequestOp_RequestTxn); ok {
					walk(x.RequestTxn)
				}
			}
		}
	}
	walk(r)
	return len(seen)
}

func TestGrpcEndToEndRandom(t *testing.T) {
	s := &kvSrv{got: make(chan *pb.TxnRequest, 1)}
	cl, stop := startServer(t, s)
	defer stop()
	const N = 500
	for i := 0; i < N; i++ {
		r := newGen(int64(1_000_000 + i)).txn(1)
		checkOne(t, r, func(b []byte) (*pb.TxnRequest, error) {
			if _, err := cl.Txn(context.Background(), r); err != nil {
				return nil, err
			}
			return <-s.got, nil
		})
	}
	t.Logf("%d random admitted requests through grpc (client default codec, server etcd codec): recv model = sent", N)
}

// ---------------------------------------------------------------------------------------------------------
// Item 5: concurrent Invokes sharing frozen sub-messages; run with -race.

func TestConcurrentSharedInvokes(t *testing.T) {
	s := &kvSrv{}
	cl, stop := startServer(t, s)
	defer stop()
	g := newGen(42)
	pool := g.txn(1) // populates g.cmps / g.ops
	for len(g.ops) < 20 {
		g.txn(1)
	}
	_ = pool
	snapC := make([]*pb.Compare, len(g.cmps))
	for i, c := range g.cmps {
		snapC[i] = proto.Clone(c).(*pb.Compare)
	}
	snapO := make([]*pb.RequestOp, len(g.ops))
	for i, o := range g.ops {
		snapO[i] = proto.Clone(o).(*pb.RequestOp)
	}
	const W, K = 16, 50
	var wg sync.WaitGroup
	errs := make(chan error, W*K)
	for w := 0; w < W; w++ {
		wg.Add(1)
		go func(w int) {
			defer wg.Done()
			rng := rand.New(rand.NewSource(int64(w)))
			for k := 0; k < K; k++ {
				r := &pb.TxnRequest{}
				for i := rng.Intn(3); i > 0; i-- {
					r.Compare = append(r.Compare, g.cmps[rng.Intn(len(g.cmps))])
				}
				for i := 1 + rng.Intn(5); i > 0; i-- {
					r.Success = append(r.Success, g.ops[rng.Intn(len(g.ops))])
				}
				before := modelTxn("send", r)
				resp, err := cl.Txn(context.Background(), r)
				if err != nil {
					errs <- err
					return
				}
				if resp.GetHeader().GetRevision() != modelHash(before) {
					errs <- fmt.Errorf("server decoded another model than the one sent")
					return
				}
				if after := modelTxn("send", r); after != before || violates(r) != "" {
					errs <- fmt.Errorf("request changed by Invoke")
					return
				}
			}
		}(w)
	}
	wg.Wait()
	close(errs)
	for err := range errs {
		t.Fatal(err)
	}
	for i, c := range g.cmps {
		if !proto.Equal(c, snapC[i]) || !ufEmpty(c) {
			t.Fatalf("shared compare %d changed", i)
		}
	}
	for i, o := range g.ops {
		if !proto.Equal(o, snapO[i]) || violatesOp(o) != "" {
			t.Fatalf("shared op %d changed", i)
		}
	}
	t.Logf("%d concurrent Invokes over %d shared compares and %d shared ops: each decoded by the server to the sent model; no race reported; all unchanged and still admitted",
		W*K, len(g.cmps), len(g.ops))
}
