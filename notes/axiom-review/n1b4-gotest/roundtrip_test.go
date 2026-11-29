// N1b-4 (2026-11-28): the witness for `proto.MarshalIRR.spec` without its `irrNoZeroEnd` guard and for
// the decode boundaries' `esl = slice.nil ∨ e ≠ []` (`txn.rangeRequestIs`, `deleteRangeRequestIs`,
// `compareIs`; `pbutil.MustUnmarshalMessage`'s `internalRaftRequestIs`).
//
// For every range end in {nil, []byte{}, "\x00", "a\x00", "z"}, placed in an InternalRaftRequest's
// Range, DeleteRange, Txn compare, Txn Success range/delete, and a nested Txn's compare, Success
// delete and Failure range: proto.Marshal then proto.Unmarshal (protobuf-go v1.36.12, the fork's
// etcdserverpb at examples/go.mod's pin) gives back a message whose every RangeEnd
//   (1) is nil when the original was empty (nil or []byte{}): never a non-nil empty slice;
//   (2) has the original's bytes otherwise ("\x00" stays the one byte 0x00);
// and the decoded message is proto.Equal to the original (equal up to nil = empty).
// Also: bytes that encode a range_end field explicitly with length 0 (which protobuf-go never
// emits, another encoder may) decode to a nil RangeEnd.
package n1b4review

import (
	"bytes"
	"testing"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
)

func ends() map[string][]byte {
	return map[string][]byte{
		"nil":    nil,
		"empty":  {},
		"zero":   {0},
		"a-zero": {'a', 0},
		"z":      {'z'},
	}
}

func rangeOp(e []byte) *pb.RequestOp {
	return &pb.RequestOp{Request: &pb.RequestOp_RequestRange{RequestRange: &pb.RangeRequest{Key: []byte("k"), RangeEnd: e}}}
}

func delOp(e []byte) *pb.RequestOp {
	return &pb.RequestOp{Request: &pb.RequestOp_RequestDeleteRange{RequestDeleteRange: &pb.DeleteRangeRequest{Key: []byte("k"), RangeEnd: e}}}
}

func cmp(e []byte) *pb.Compare {
	return &pb.Compare{Key: []byte("k"), RangeEnd: e, Target: pb.Compare_VERSION,
		Result: pb.Compare_EQUAL, TargetUnion: &pb.Compare_Version{Version: 0}}
}

// every RangeEnd of the request, in a fixed order
func collect(r *pb.InternalRaftRequest) [][]byte {
	var out [][]byte
	if r.Range != nil {
		out = append(out, r.Range.RangeEnd)
	}
	if r.DeleteRange != nil {
		out = append(out, r.DeleteRange.RangeEnd)
	}
	var txn func(t *pb.TxnRequest)
	op := func(o *pb.RequestOp) {
		switch x := o.Request.(type) {
		case *pb.RequestOp_RequestRange:
			out = append(out, x.RequestRange.RangeEnd)
		case *pb.RequestOp_RequestDeleteRange:
			out = append(out, x.RequestDeleteRange.RangeEnd)
		case *pb.RequestOp_RequestTxn:
			txn(x.RequestTxn)
		}
	}
	txn = func(t *pb.TxnRequest) {
		for _, c := range t.Compare {
			out = append(out, c.RangeEnd)
		}
		for _, o := range t.Success {
			op(o)
		}
		for _, o := range t.Failure {
			op(o)
		}
	}
	if r.Txn != nil {
		txn(r.Txn)
	}
	return out
}

func requests(e []byte) map[string]*pb.InternalRaftRequest {
	h := &pb.RequestHeader{ID: 7, Username: "u", AuthRevision: 3}
	nested := &pb.TxnRequest{Compare: []*pb.Compare{cmp(e)},
		Success: []*pb.RequestOp{delOp(e)}, Failure: []*pb.RequestOp{rangeOp(e)}}
	return map[string]*pb.InternalRaftRequest{
		"Range":       {ID: 1, Header: h, Range: &pb.RangeRequest{Key: []byte("k"), RangeEnd: e}},
		"DeleteRange": {ID: 2, Header: h, DeleteRange: &pb.DeleteRangeRequest{Key: []byte("k"), RangeEnd: e, PrevKv: true}},
		"TxnCompare":  {ID: 3, Header: h, Txn: &pb.TxnRequest{Compare: []*pb.Compare{cmp(e)}}},
		"TxnOps": {ID: 4, Header: h, Txn: &pb.TxnRequest{
			Success: []*pb.RequestOp{rangeOp(e), delOp(e)}, Failure: []*pb.RequestOp{delOp(e)}}},
		"TxnNested": {ID: 5, Header: h, Txn: &pb.TxnRequest{
			Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestTxn{RequestTxn: nested}}}}},
	}
}

func TestRoundTrip(t *testing.T) {
	for en, e := range ends() {
		for rn, r := range requests(e) {
			bs, err := proto.Marshal(r)
			if err != nil {
				t.Fatalf("%s/%s: marshal: %v", rn, en, err)
			}
			var d pb.InternalRaftRequest
			if err := proto.Unmarshal(bs, &d); err != nil {
				t.Fatalf("%s/%s: unmarshal: %v", rn, en, err)
			}
			if !proto.Equal(r, &d) {
				t.Errorf("%s/%s: decoded differs: %v vs %v", rn, en, r, &d)
			}
			orig, got := collect(r), collect(&d)
			if len(orig) != len(got) || len(got) == 0 {
				t.Fatalf("%s/%s: %d range ends, decoded %d", rn, en, len(orig), len(got))
			}
			for i := range got {
				if len(orig[i]) == 0 {
					if got[i] != nil {
						t.Errorf("%s/%s[%d]: empty end decoded non-nil %#v", rn, en, i, got[i])
					}
				} else if got[i] == nil || !bytes.Equal(got[i], orig[i]) {
					t.Errorf("%s/%s[%d]: end %q decoded %#v", rn, en, i, orig[i], got[i])
				}
			}
			t.Logf("%-11s end=%-6s ends=%d: decoded %q (nil: %v)", rn, en, len(got), got[0], got[0] == nil)
		}
	}
}

// A range_end field explicitly encoded with length 0 decodes to nil (in a RangeRequest, a
// DeleteRangeRequest and a Compare, and in an InternalRaftRequest's Range).
func TestExplicitEmptyField(t *testing.T) {
	key := protowire.AppendBytes(protowire.AppendTag(nil, 1, protowire.BytesType), []byte("k"))
	withEnd := func(field protowire.Number) []byte {
		b := append([]byte{}, key...)
		b = protowire.AppendTag(b, field, protowire.BytesType)
		return protowire.AppendBytes(b, nil)
	}
	var rr pb.RangeRequest
	if err := proto.Unmarshal(withEnd(2), &rr); err != nil || rr.RangeEnd != nil || string(rr.Key) != "k" {
		t.Errorf("RangeRequest: err %v end %#v", err, rr.RangeEnd)
	}
	var dr pb.DeleteRangeRequest
	if err := proto.Unmarshal(withEnd(2), &dr); err != nil || dr.RangeEnd != nil {
		t.Errorf("DeleteRangeRequest: err %v end %#v", err, dr.RangeEnd)
	}
	var c pb.Compare
	if err := proto.Unmarshal(withEnd(64), &c); err != nil || c.RangeEnd != nil {
		t.Errorf("Compare: err %v end %#v", err, c.RangeEnd)
	}
	inner := withEnd(2)
	irr := protowire.AppendBytes(protowire.AppendTag(nil, 3, protowire.BytesType), inner)
	var r pb.InternalRaftRequest
	if err := proto.Unmarshal(irr, &r); err != nil || r.Range == nil || r.Range.RangeEnd != nil {
		t.Errorf("InternalRaftRequest.Range: err %v %v", err, r.Range)
	}
	t.Logf("explicit zero-length range_end: decoded nil in RangeRequest, DeleteRangeRequest, Compare, IRR.Range")
}
