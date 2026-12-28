package v3rpc

import (
	"context"
	"testing"
	"time"

	"go.uber.org/zap"
	"google.golang.org/grpc"
	"google.golang.org/protobuf/proto"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
)

// logStats calls logUnaryRequestStats as the interceptor does for a call that took an hour.
func logStats(req, resp any) {
	logUnaryRequestStats(context.Background(), zap.NewNop(), 0, &grpc.UnaryServerInfo{FullMethod: "/x"},
		time.Now().Add(-time.Hour), req, resp)
}

// Unknown fields that are not wire records: prototext panics.
func TestLogStatsMalformedUnknown(t *testing.T) {
	r := &pb.RangeRequest{Key: []byte("a")}
	r.ProtoReflect().SetUnknown([]byte{0x80})
	logStats(r, &pb.RangeResponse{})
}

// A nil element of Success: the transaction's redacting stringer dereferences it.
func TestLogStatsTxnNilOp(t *testing.T) {
	r := &pb.TxnRequest{Success: []*pb.RequestOp{nil}}
	logStats(r, &pb.TxnResponse{Succeeded: true})
}

// What gRPC's codec (proto.Unmarshal) makes of the same two messages' bytes: it refuses the first, and the
// second arrives with an empty, non-nil element, which is logged.
func TestLogStatsDecoded(t *testing.T) {
	if err := proto.Unmarshal([]byte{0x0a, 0x01, 'a', 0x80}, &pb.RangeRequest{}); err == nil {
		t.Fatal("malformed unknown fields decoded")
	}
	b, err := proto.Marshal(&pb.TxnRequest{Success: []*pb.RequestOp{nil}})
	if err != nil {
		t.Fatal(err)
	}
	r := &pb.TxnRequest{}
	if err := proto.Unmarshal(b, r); err != nil {
		t.Fatal(err)
	}
	if len(r.Success) != 1 || r.Success[0] == nil {
		t.Fatalf("decoded %v", r.Success)
	}
	logStats(r, &pb.TxnResponse{Succeeded: true})
}
