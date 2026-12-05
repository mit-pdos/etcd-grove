package txnwork

import (
	"math"
	"testing"

	"go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/protobuf/proto"
)

// TestRequestSize bounds the encoded size of every transaction Gen can draw below the deployment's
// --max-request-bytes (1.5 MiB, etcdstart and examples/etcd/dist/server): so ErrRequestTooLarge (and
// gRPC's receive limit, larger) never refuses one, and the model has no such refusal. The request
// here is larger than any Gen draws: MaxOps operations in each branch and, besides, 2*MaxTxnOps +
// MaxOps nested transactions (more than Gen's nested operations allow) of MaxCmps comparisons and an
// operation each, every operation the largest (a range with every option), every string the
// longest. (A top-level transaction over MaxTxnOps operations has nested ones with no operation and
// no comparison; within it, its nested operations number at most MaxOps.)
func TestRequestSize(t *testing.T) {
	k := keyName(NKeys - 1)
	rng := &etcdserverpb.RequestOp{Request: &etcdserverpb.RequestOp_RequestRange{RequestRange: &etcdserverpb.RangeRequest{
		Key: []byte(k), RangeEnd: []byte(k), Limit: NKeys, SortOrder: 2, SortTarget: 4, KeysOnly: true}}}
	put := &etcdserverpb.RequestOp{Request: &etcdserverpb.RequestOp_RequestPut{RequestPut: &etcdserverpb.PutRequest{
		Key: []byte(k), Value: []byte(valName(NVals - 1)), IgnoreLease: true}}}
	del := &etcdserverpb.RequestOp{Request: &etcdserverpb.RequestOp_RequestDeleteRange{
		RequestDeleteRange: &etcdserverpb.DeleteRangeRequest{Key: []byte(k), RangeEnd: []byte(k)}}}
	if proto.Size(put) > proto.Size(rng) || proto.Size(del) > proto.Size(rng) {
		t.Fatalf("a put or a delete is larger than a range")
	}
	cmp := &etcdserverpb.Compare{Key: []byte(k), Target: etcdserverpb.Compare_VALUE, Result: etcdserverpb.Compare_NOT_EQUAL,
		TargetUnion: &etcdserverpb.Compare_Value{Value: []byte(valName(NVals - 1))}}
	cmpNum := &etcdserverpb.Compare{Key: []byte(k), Target: etcdserverpb.Compare_CREATE, Result: etcdserverpb.Compare_NOT_EQUAL,
		TargetUnion: &etcdserverpb.Compare_CreateRevision{CreateRevision: MaxNum}}
	if proto.Size(cmpNum) > proto.Size(cmp) {
		cmp = cmpNum
	}
	cmps := func() []*etcdserverpb.Compare {
		out := []*etcdserverpb.Compare{}
		for i := 0; i < MaxCmps; i++ {
			out = append(out, cmp)
		}
		return out
	}
	r := &etcdserverpb.TxnRequest{Compare: cmps()}
	for i := 0; i < MaxOps; i++ {
		r.Success = append(r.Success, rng)
		r.Failure = append(r.Failure, rng)
	}
	for i := 0; i < 2*MaxTxnOps+MaxOps; i++ {
		r.Success = append(r.Success, &etcdserverpb.RequestOp{Request: &etcdserverpb.RequestOp_RequestTxn{
			RequestTxn: &etcdserverpb.TxnRequest{Compare: cmps(), Success: []*etcdserverpb.RequestOp{rng}}}})
	}
	irr := &etcdserverpb.InternalRaftRequest{Header: &etcdserverpb.RequestHeader{ID: math.MaxUint64,
		AuthRevision: math.MaxUint64}, Txn: r}
	n := proto.Size(irr)
	t.Logf("the bound's request: %d bytes (--max-request-bytes %d)", n, 1536*1024)
	if n >= 1536*1024 {
		t.Fatalf("a transaction may pass --max-request-bytes: %d bytes", n)
	}
}
