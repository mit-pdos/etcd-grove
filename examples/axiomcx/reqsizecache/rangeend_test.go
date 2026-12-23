package reqsizecache

import (
	"testing"

	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
)

func lenF(num protowire.Number, b []byte) []byte {
	return protowire.AppendBytes(protowire.AppendTag(nil, num, protowire.BytesType), b)
}

func cat(bs ...[]byte) []byte {
	var r []byte
	for _, b := range bs {
		r = append(r, b...)
	}
	return r
}

// TestEmptyBytes: what the decoder leaves in a proto3 `bytes` field (no
// explicit presence) that is absent, present with length 0, or set and then
// present again with length 0: nil in every case, at every nesting level.
func TestEmptyBytes(t *testing.T) {
	key := lenF(1, []byte("k"))
	ends := map[string][]byte{
		"absent":         nil,
		"length 0":       lenF(2, nil),
		"set, length 0":  cat(lenF(2, []byte("z")), lenF(2, nil)),
		"length 0 twice": cat(lenF(2, nil), lenF(2, nil)),
	}
	opts := []proto.UnmarshalOptions{{}, {Merge: true}, {AllowPartial: true, DiscardUnknown: true}}
	for name, end := range ends {
		for _, o := range opts {
			chk := func(what string, b []byte) {
				if b != nil {
					t.Errorf("%s, %s: non-nil slice of length %d", what, name, len(b))
				}
			}
			var r pb.RangeRequest
			if err := o.Unmarshal(cat(key, end), &r); err != nil {
				t.Fatal(err)
			}
			chk("Range", r.RangeEnd)
			var d pb.DeleteRangeRequest
			if err := o.Unmarshal(cat(key, end), &d); err != nil {
				t.Fatal(err)
			}
			chk("DeleteRange", d.RangeEnd)

			// Compare.range_end is field 64
			var cend []byte
			switch name {
			case "length 0":
				cend = lenF(64, nil)
			case "set, length 0":
				cend = cat(lenF(64, []byte("z")), lenF(64, nil))
			case "length 0 twice":
				cend = cat(lenF(64, nil), lenF(64, nil))
			}
			cmp := lenF(1, cat(lenF(3, []byte("k")), cend))
			inner := cat(cmp, lenF(2, lenF(1, cat(key, end))), lenF(3, lenF(3, cat(key, end))))
			outer := cat(inner, lenF(2, lenF(4, inner)))
			var x pb.TxnRequest
			if err := o.Unmarshal(outer, &x); err != nil {
				t.Fatal(err)
			}
			lvl := func(what string, y *pb.TxnRequest) {
				chk(what+" compare", y.Compare[0].RangeEnd)
				chk(what+" range", y.Success[0].GetRequestRange().RangeEnd)
				chk(what+" delete", y.Failure[0].GetRequestDeleteRange().RangeEnd)
			}
			lvl("txn", &x)
			lvl("nested txn", x.Success[1].GetRequestTxn())
		}
	}
}

// TestReusedMessage: Unmarshal resets the message first; merging into one that
// holds a non-nil empty RangeEnd keeps it only if the wire has no such field.
func TestReusedMessage(t *testing.T) {
	d := &pb.DeleteRangeRequest{Key: []byte("k"), RangeEnd: []byte{}}
	if err := proto.Unmarshal(lenF(1, []byte("k")), d); err != nil {
		t.Fatal(err)
	}
	if d.RangeEnd != nil {
		t.Error("Unmarshal kept the old RangeEnd")
	}
}

// TestSenderEmpty: a sender's non-nil empty RangeEnd arrives as nil.
func TestSenderEmpty(t *testing.T) {
	b, err := proto.Marshal(&pb.DeleteRangeRequest{Key: []byte("k"), RangeEnd: []byte{}})
	if err != nil {
		t.Fatal(err)
	}
	var d pb.DeleteRangeRequest
	if err := proto.Unmarshal(b, &d); err != nil {
		t.Fatal(err)
	}
	if d.RangeEnd != nil {
		t.Error("non-nil RangeEnd")
	}
}
