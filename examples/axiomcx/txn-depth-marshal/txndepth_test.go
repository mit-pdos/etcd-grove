// Package txndepth is the Go evidence that protobuf-go's recursion limit is decode-only (#37,
// `PbMarshalFailOk`, 2026-12-04; notes/decisions.md, "`PbMarshalFailOk`: what is provable"): a
// `TxnRequest` nested through `RequestOp.RequestTxn` beyond the limit (`protowire.DefaultRecursionLimit`,
// 10000) marshals without error, and only its `Unmarshal` fails ("exceeded maximum recursion depth").
//
// So at the four Txn types (`TxnRequest`, `RequestOp`, `TxnResponse`, `ResponseOp`) and the
// `InternalRaftRequest`'s `TxnRequest` sub-instance, whose `marshals` includes the depth bound
// (`Proof/go_etcd_io/etcd/api/v3/etcdserverpb/PbTxnRequestOwn.lean`, `PbTxnResponseOwn.lean`,
// `PbInternalRaftRequestSubs.lean`), `marshals` means "encodes and round-trips", and "does not marshal"
// does not mean that Go's marshal fails: those instances have no `PbMarshalFailOk`.
package txndepth

import (
	"testing"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/protobuf/proto"
)

// depth is one past protobuf-go's default recursion limit.
const depth = 10001

func TestDeepTxnMarshals(t *testing.T) {
	r := &pb.TxnRequest{}
	for i := 0; i < depth; i++ {
		r = &pb.TxnRequest{Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestTxn{RequestTxn: r}}}}
	}
	b, err := proto.Marshal(r)
	if err != nil {
		t.Fatalf("Marshal of a %d-deep TxnRequest: %v (expected no error)", depth, err)
	}
	var r2 pb.TxnRequest
	uerr := proto.Unmarshal(b, &r2)
	t.Logf("Marshal ok, %d bytes; Unmarshal err: %v", len(b), uerr)
	if uerr == nil {
		t.Fatalf("expected Unmarshal to fail past the recursion limit")
	}
}
