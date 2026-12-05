package txn_test

import (
	"testing"
	"time"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/server/v3/etcdserver/txn"
	"go.uber.org/zap"
)

// Every premise of the new txn.WarnOfFailedRequest.spec holds: lg = zap.NewNop() (zapLoggerOk),
// req a fresh *InternalRaftStringer of a non-nil request, resp the nil interface, P = True.
func TestWarnFailedNilOp(t *testing.T) {
	r := &pb.InternalRaftRequest{Txn: &pb.TxnRequest{Success: []*pb.RequestOp{nil}}}
	txn.WarnOfFailedRequest(zap.NewNop(), time.Now(), &pb.InternalRaftStringer{Request: r}, nil, nil)
}

func TestWarnFailedNilPut(t *testing.T) {
	r := &pb.InternalRaftRequest{Txn: &pb.TxnRequest{Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestPut{}}}}}
	txn.WarnOfFailedRequest(zap.NewNop(), time.Now(), &pb.InternalRaftStringer{Request: r}, nil, nil)
}

func TestWarnFailedNilCompareValue(t *testing.T) {
	r := &pb.InternalRaftRequest{Txn: &pb.TxnRequest{Compare: []*pb.Compare{{TargetUnion: (*pb.Compare_Value)(nil)}}}}
	txn.WarnOfFailedRequest(zap.NewNop(), time.Now(), &pb.InternalRaftStringer{Request: r}, nil, nil)
}

// Expensive: d negative, so time.Since(now) > d always; same stringer.
func TestWarnExpensiveNilOp(t *testing.T) {
	r := &pb.InternalRaftRequest{Txn: &pb.TxnRequest{Success: []*pb.RequestOp{nil}}}
	txn.WarnOfExpensiveRequest(zap.NewNop(), -time.Hour, time.Now(), &pb.InternalRaftStringer{Request: r}, nil, nil)
}

// Control: a well-formed request does not panic.
func TestWarnFailedOk(t *testing.T) {
	r := &pb.InternalRaftRequest{Txn: &pb.TxnRequest{Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestPut{RequestPut: &pb.PutRequest{Key: []byte("k")}}}}}}
	txn.WarnOfFailedRequest(zap.NewNop(), time.Now(), &pb.InternalRaftStringer{Request: r}, &pb.PutResponse{Header: &pb.ResponseHeader{}}, nil)
	txn.WarnOfExpensiveRequest(zap.NewNop(), -time.Hour, time.Now(), &pb.InternalRaftStringer{Request: r}, &pb.PutResponse{}, nil)
}
