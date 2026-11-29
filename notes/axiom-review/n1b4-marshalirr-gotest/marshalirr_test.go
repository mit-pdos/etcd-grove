// Independent review (2026-11-28) of `proto.MarshalIRR.spec` and `pbutil.MustUnmarshalMessage.spec` at
// branch nomode-n1b4/2026-11-28 @ 527c149803 (report: ../n1b4-marshalirr.md). protobuf-go v1.36.12,
// etcd api at the fork's 18ab647 (the server pin). Run: GOTOOLCHAIN=go1.27.3 go test -v ./...
package n1b4marshalirr

import (
	"bytes"
	"math/rand"
	"reflect"
	"testing"

	"go.etcd.io/etcd/api/v3/authpb"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
)

func rt(t *testing.T, r *pb.InternalRaftRequest) ([]byte, *pb.InternalRaftRequest) {
	t.Helper()
	bs, err := proto.Marshal(r)
	if err != nil {
		t.Fatalf("marshal: %v", err)
	}
	var d pb.InternalRaftRequest
	if err := proto.Unmarshal(bs, &d); err != nil {
		t.Fatalf("unmarshal: %v", err)
	}
	return bs, &d
}

// endShape walks every message reachable from m by reflection and calls f on every field named
// RangeEnd (of RangeRequest, DeleteRangeRequest, Compare, at any txn depth).
func walkEnds(v reflect.Value, path string, f func(path string, e []byte)) {
	switch v.Kind() {
	case reflect.Pointer, reflect.Interface:
		if !v.IsNil() {
			walkEnds(v.Elem(), path, f)
		}
	case reflect.Slice:
		if v.Type().Elem().Kind() != reflect.Uint8 {
			for i := 0; i < v.Len(); i++ {
				walkEnds(v.Index(i), path+"[]", f)
			}
		}
	case reflect.Struct:
		for i := 0; i < v.NumField(); i++ {
			sf := v.Type().Field(i)
			if !sf.IsExported() {
				continue
			}
			if sf.Name == "RangeEnd" {
				tn := v.Type().Name()
				if tn == "RangeRequest" || tn == "DeleteRangeRequest" || tn == "Compare" {
					f(path+"."+tn+".RangeEnd", v.Field(i).Bytes())
				}
				continue
			}
			walkEnds(v.Field(i), path+"."+sf.Name, f)
		}
	}
}

func shapeOK(e []byte) bool { return e == nil || len(e) > 0 }

var endCases = [][]byte{nil, {}, {0}, {0, 0}, {'a'}, {'a', 0}, {0xff}}

func rng(e []byte) *pb.RangeRequest { return &pb.RangeRequest{Key: []byte("k"), RangeEnd: e} }
func del(e []byte) *pb.DeleteRangeRequest {
	return &pb.DeleteRangeRequest{Key: []byte("k"), RangeEnd: e}
}
func cmp(e []byte) *pb.Compare {
	return &pb.Compare{Key: []byte("k"), RangeEnd: e, Target: pb.Compare_VALUE,
		TargetUnion: &pb.Compare_Value{Value: []byte("v")}}
}
func opR(e []byte) *pb.RequestOp {
	return &pb.RequestOp{Request: &pb.RequestOp_RequestRange{RequestRange: rng(e)}}
}
func opD(e []byte) *pb.RequestOp {
	return &pb.RequestOp{Request: &pb.RequestOp_RequestDeleteRange{RequestDeleteRange: del(e)}}
}
func opT(t *pb.TxnRequest) *pb.RequestOp {
	return &pb.RequestOp{Request: &pb.RequestOp_RequestTxn{RequestTxn: t}}
}

// nest builds a txn whose comparisons, ops and nested txns (3 levels) all carry the end e.
func nest(e []byte, lvl int) *pb.TxnRequest {
	t := &pb.TxnRequest{Compare: []*pb.Compare{cmp(e)},
		Success: []*pb.RequestOp{opR(e), opD(e)}, Failure: []*pb.RequestOp{opD(e), opR(e)}}
	if lvl > 0 {
		t.Success = append(t.Success, opT(nest(e, lvl-1)))
		t.Failure = append([]*pb.RequestOp{opT(nest(e, lvl-1))}, t.Failure...)
	}
	return t
}

// Q1/Q2: every end shape, in every position, round-trips: nil and []byte{} both decode to nil;
// a non-empty end decodes to its bytes, "\x00" included; never a non-nil empty slice.
func TestEndShapesRoundTrip(t *testing.T) {
	for _, e := range endCases {
		reqs := []*pb.InternalRaftRequest{
			{ID: 1, Range: rng(e)},
			{ID: 2, DeleteRange: del(e)},
			{ID: 3, Txn: nest(e, 3)},
		}
		for _, r := range reqs {
			_, d := rt(t, r)
			n := 0
			walkEnds(reflect.ValueOf(d), "irr", func(p string, got []byte) {
				n++
				if !shapeOK(got) {
					t.Errorf("end %q at %s decoded to a non-nil empty slice", e, p)
				}
				if !bytes.Equal(got, e) {
					t.Errorf("end %q at %s decoded to %q", e, p, got)
				}
				if len(e) == 0 && got != nil {
					t.Errorf("empty end %q at %s not nil after decode", e, p)
				}
			})
			if n == 0 {
				t.Fatalf("no RangeEnd visited")
			}
			if !proto.Equal(r, d) {
				t.Errorf("not proto.Equal for end %q", e)
			}
		}
	}
	t.Logf("%d end values x 3 request shapes (txn: 3 nested levels, compares/ops in both branches): ok", len(endCases))
}

// Q2: bytes that NO protobuf-go Marshal produces still decode to nil-or-non-empty ends: explicit
// zero-length range_end records, repeated records (last wins, a later empty one resets to nil),
// at depth, inside every RangeEnd-bearing message.
func TestCraftedZeroLengthEnds(t *testing.T) {
	// RangeRequest: key(1) "k", range_end(2) "x", range_end(2) "" (empty after non-empty).
	rr := protowire.AppendTag(nil, 1, protowire.BytesType)
	rr = protowire.AppendBytes(rr, []byte("k"))
	rr = protowire.AppendTag(rr, 2, protowire.BytesType)
	rr = protowire.AppendBytes(rr, []byte("x"))
	rr = protowire.AppendTag(rr, 2, protowire.BytesType)
	rr = protowire.AppendBytes(rr, nil)
	// DeleteRangeRequest the same fields.
	dr := rr
	// Compare: key(3), range_end(64) "", value(7, oneof) "".
	cm := protowire.AppendTag(nil, 3, protowire.BytesType)
	cm = protowire.AppendBytes(cm, []byte("k"))
	cm = protowire.AppendTag(cm, 64, protowire.BytesType)
	cm = protowire.AppendBytes(cm, nil)
	cm = protowire.AppendTag(cm, 2, protowire.VarintType) // target VALUE
	cm = protowire.AppendVarint(cm, 3)
	cm = protowire.AppendTag(cm, 7, protowire.BytesType)
	cm = protowire.AppendBytes(cm, nil)
	op := func(field protowire.Number, inner []byte) []byte {
		b := protowire.AppendTag(nil, field, protowire.BytesType)
		return protowire.AppendBytes(b, inner)
	}
	// RequestOp: request_range 1, request_delete_range 3, request_txn 4.
	// TxnRequest: compare 1, success 2, failure 3.
	inner := op(1, cm)
	inner = append(inner, op(2, op(1, rr))...)
	inner = append(inner, op(3, op(3, dr))...)
	txn := inner
	for i := 0; i < 4; i++ {
		txn = append(append(op(1, cm), op(2, op(4, txn))...), op(3, op(1, rr))...)
	}
	irr := op(3, rr)            // range
	irr = append(irr, op(5, dr)...) // delete_range
	irr = append(irr, op(6, txn)...) // txn
	var d pb.InternalRaftRequest
	if err := proto.Unmarshal(irr, &d); err != nil {
		t.Fatal(err)
	}
	n := 0
	walkEnds(reflect.ValueOf(&d), "irr", func(p string, got []byte) {
		n++
		if got != nil {
			t.Errorf("%s: %q (non-nil) from an explicit zero-length record", p, got)
		}
	})
	// The oneof bytes member takes the other path: Compare_Value decodes to a NON-nil empty slice.
	cv := d.Txn.Compare[0].TargetUnion.(*pb.Compare_Value).Value
	t.Logf("%d RangeEnd fields from explicit zero-length records: all nil; Compare_Value.Value (oneof path, consumeBytes) = %#v, nil? %v",
		n, cv, cv == nil)
}

// Q2, random: random requests (random ends, random nesting) round-trip with every end nil or non-empty.
func TestRandomRoundTrip(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	var genTxn func(d int) *pb.TxnRequest
	end := func() []byte { return endCases[r.Intn(len(endCases))] }
	genOps := func(d int) []*pb.RequestOp {
		var ops []*pb.RequestOp
		for i := r.Intn(3); i > 0; i-- {
			switch k := r.Intn(4); {
			case k == 0:
				ops = append(ops, opR(end()))
			case k == 1:
				ops = append(ops, opD(end()))
			case k == 2:
				ops = append(ops, &pb.RequestOp{Request: &pb.RequestOp_RequestPut{RequestPut: &pb.PutRequest{Key: []byte("p"), Value: end()}}})
			case d > 0:
				ops = append(ops, opT(genTxn(d-1)))
			}
		}
		return ops
	}
	genTxn = func(d int) *pb.TxnRequest {
		t := &pb.TxnRequest{Success: genOps(d), Failure: genOps(d)}
		for i := r.Intn(3); i > 0; i-- {
			t.Compare = append(t.Compare, cmp(end()))
		}
		return t
	}
	for i := 0; i < 20000; i++ {
		req := &pb.InternalRaftRequest{ID: uint64(i), Txn: genTxn(4)}
		_, d := rt(t, req)
		walkEnds(reflect.ValueOf(d), "irr", func(p string, got []byte) {
			if !shapeOK(got) {
				t.Fatalf("iteration %d: %s non-nil empty", i, p)
			}
		})
		if !proto.Equal(req, d) {
			t.Fatalf("iteration %d: not equal", i)
		}
	}
	t.Logf("20000 random nested txns: every decoded RangeEnd nil or non-empty, proto.Equal to the original")
}

// Q1: the header case and irrPutsLe.
func TestHeaderAndPutsLe(t *testing.T) {
	bs, d := rt(t, &pb.InternalRaftRequest{Header: &pb.RequestHeader{}})
	if len(bs) == 0 || d.Header == nil {
		t.Fatalf("empty header: bs=%x header=%v", bs, d.Header)
	}
	t.Logf("all-zero Header: bs = %x (non-empty), decoded Header non-nil", bs)
	_, d0 := rt(t, &pb.InternalRaftRequest{})
	t.Logf("no Header, nothing set: bs empty -> decoded Header nil = %v", d0.Header == nil)
	big := bytes.Repeat([]byte("x"), 1000)
	tx := &pb.TxnRequest{Success: []*pb.RequestOp{opT(&pb.TxnRequest{Failure: []*pb.RequestOp{{Request: &pb.RequestOp_RequestPut{RequestPut: &pb.PutRequest{Key: big, Value: big}}}}})}}
	bs, _ = rt(t, &pb.InternalRaftRequest{Txn: tx, Put: &pb.PutRequest{Key: big, Value: big}})
	if len(bs) < 1000 {
		t.Fatal("irrPutsLe false")
	}
	t.Logf("puts of 1000-byte keys/values (top and in a nested txn): len(bs) = %d >= 1000", len(bs))
}

// Q3 (the depth premise, `apply.irrDepthOk`): the model's msgDepth and protobuf-go's limit agree at
// the boundary. depthOfChain(n) mirrors TxnModel.msgDepth for a chain of n nested txns, innermost
// with a comparison.
func chain(n int) *pb.TxnRequest {
	t := &pb.TxnRequest{Compare: []*pb.Compare{cmp([]byte("z"))}}
	for i := 0; i < n; i++ {
		t = &pb.TxnRequest{Success: []*pb.RequestOp{opT(t)}}
	}
	return t
}

func TestDepthBoundary(t *testing.T) {
	// innermost TxnModel.msgDepth = 1 + 1 (a comparison) = 2; each wrap adds 2 (RequestOp + TxnRequest):
	// msgDepth(chain n) = 2 + 2n; irrDepthOk iff msgDepth + 1 <= 10000 iff n <= 4998 (2+2*4998+1 = 9999).
	// Also n = 4998.5 is not a chain; test the next shape with a get instead of a compare (depth 2+... same).
	for _, n := range []int{4998, 4999} {
		bs, err := proto.Marshal(&pb.InternalRaftRequest{Txn: chain(n)})
		if err != nil {
			t.Fatal(err)
		}
		var d pb.InternalRaftRequest
		err = proto.Unmarshal(bs, &d)
		md := 2 + 2*n
		t.Logf("chain %d: model msgDepth+1 = %d (ok? %v); Go Unmarshal err = %v", n, md+1, md+1 <= 10000, err)
		if (md+1 <= 10000) != (err == nil) {
			t.Errorf("model and Go disagree at n=%d", n)
		}
	}
	// exactly 10000: innermost a get op (RequestOp + RangeRequest) under the chain: depth 1 (irr) + 1 + 2n... :
	// TxnRequest{Success:[get]} msgDepth = 1 + 2 = 3; wraps +2: 3 + 2n; +1 <= 10000 iff n <= 4998 (=10000).
	for _, n := range []int{4998, 4999} {
		in := &pb.TxnRequest{Success: []*pb.RequestOp{opR([]byte("z"))}}
		tx := in
		for i := 0; i < n; i++ {
			tx = &pb.TxnRequest{Success: []*pb.RequestOp{opT(tx)}}
		}
		bs, _ := proto.Marshal(&pb.InternalRaftRequest{Txn: tx})
		var d pb.InternalRaftRequest
		err := proto.Unmarshal(bs, &d)
		md := 3 + 2*n
		t.Logf("get chain %d: model msgDepth+1 = %d (ok? %v); Go Unmarshal err = %v", n, md+1, md+1 <= 10000, err)
		if (md+1 <= 10000) != (err == nil) {
			t.Errorf("model and Go disagree at n=%d", n)
		}
	}
}

// Q3, the counterexample's Go half. A Compare with Target VALUE pins only its `val`
// (`compareUnionAt`'s `.value` case); the model's `num` is free, so `compareIs c cm` holds of the same
// heap for cm.num = 0 and cm.num = 1, and MarshalIRR's post (`irrDecode bs = some rq`) gives
// irrDecode bs1 = some rq0 and irrDecode bs2 = some rq1 for two Marshals of the same request. Go's
// Marshal is deterministic, so bs1 = bs2, which in Lean makes rq0 = rq1: False. The program below
// panics in Go on every run; in Lean its `panic` branch is unreachable.
func Main() {
	c := &pb.Compare{Key: []byte("k"), Target: pb.Compare_VALUE, TargetUnion: &pb.Compare_Value{Value: []byte("v")}}
	r := &pb.InternalRaftRequest{ID: 1, Txn: &pb.TxnRequest{Compare: []*pb.Compare{c}}}
	b1, err1 := proto.Marshal(r)
	if err1 != nil {
		return
	}
	b2, err2 := proto.Marshal(r)
	if err2 != nil {
		return
	}
	if len(b1) != len(b2) {
		return
	}
	for i := range b1 {
		if b1[i] != b2[i] {
			return
		}
	}
	panic("same bytes: the two models the axiom decoded them to are equal")
}

func TestCounterexampleMainPanics(t *testing.T) {
	defer func() {
		if p := recover(); p != nil {
			t.Logf("Main panicked, as Go always does: %v", p)
		} else {
			t.Errorf("Main did not panic")
		}
	}()
	Main()
}

// The model-slack census, `compareUnionAt`: for each target, the other operand (`num` for VALUE,
// `val` for the numeric targets) has no bit on the wire; two encodings of Compare with different
// "other" operands do not exist (the struct has one oneof).
func TestCompareOperandNotOnWire(t *testing.T) {
	a, _ := proto.Marshal(&pb.Compare{Target: pb.Compare_VALUE, TargetUnion: &pb.Compare_Value{Value: []byte("v")}})
	b, _ := proto.Marshal(&pb.Compare{Target: pb.Compare_VERSION, TargetUnion: &pb.Compare_Version{Version: 0}})
	c, _ := proto.Marshal(&pb.Compare{Target: pb.Compare_VERSION})
	t.Logf("VALUE v: %x; VERSION Version=0 wrapper: %x; VERSION nil union: %x", a, b, c)
}

// Out of the Lean program's reach, but outside the precondition's truth: `ownPermW` (an
// AuthRoleGrantPermission's Perm) lets the Permission's unknownFields be ANY bytes `ub`. Marshal
// copies them verbatim; known-field records there are read back as known fields (the model's key
// changes), garbage there makes Unmarshal fail (MustUnmarshalMessage panics). A Go program reaches
// such a heap only through protoreflect's SetUnknown (no Lean spec); gRPC's decoder (the real source)
// only stores records the schema does not consume, which a re-decode stores back as unknown.
func TestPermissionUnknownFields(t *testing.T) {
	mk := func(uf []byte) *pb.InternalRaftRequest {
		p := &authpb.Permission{PermType: authpb.READ, Key: []byte("a"), RangeEnd: []byte("b")}
		p.ProtoReflect().SetUnknown(protoreflect.RawFields(uf))
		return &pb.InternalRaftRequest{AuthRoleGrantPermission: &pb.AuthRoleGrantPermissionRequest{Name: "r", Perm: p}}
	}
	// a known record (field 2 = key "evil") in unknownFields
	kr := protowire.AppendTag(nil, 2, protowire.BytesType)
	kr = protowire.AppendBytes(kr, []byte("evil"))
	_, d := rt(t, mk(kr))
	t.Logf("unknownFields = key record: decoded Perm.Key = %q (was \"a\")", d.AuthRoleGrantPermission.Perm.Key)
	bs, _ := proto.Marshal(mk([]byte{0xff}))
	var d2 pb.InternalRaftRequest
	t.Logf("unknownFields = 0xff: Marshal ok (%d bytes), Unmarshal err = %v", len(bs), proto.Unmarshal(bs, &d2))
	// gRPC-shaped: a record of field 2 with the wrong wire type is kept unknown, and stays so.
	wr := protowire.AppendTag(nil, 2, protowire.VarintType)
	wr = protowire.AppendVarint(wr, 7)
	perm := protowire.AppendTag(nil, 2, protowire.BytesType)
	perm = protowire.AppendBytes(perm, []byte("a"))
	perm = append(perm, wr...)
	var p authpb.Permission
	if err := proto.Unmarshal(perm, &p); err != nil {
		t.Fatal(err)
	}
	_, d3 := rt(t, &pb.InternalRaftRequest{AuthRoleGrantPermission: &pb.AuthRoleGrantPermissionRequest{Name: "r", Perm: &p}})
	t.Logf("decoded (gRPC-like) Permission with a wrong-wire-type key record: unknown=%x; after the IRR round trip key=%q unknown=%x",
		[]byte(p.ProtoReflect().GetUnknown()), d3.AuthRoleGrantPermission.Perm.Key,
		[]byte(d3.AuthRoleGrantPermission.Perm.ProtoReflect().GetUnknown()))
}
