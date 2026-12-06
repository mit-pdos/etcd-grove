package cx

import (
	"testing"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/membershippb"
)

// Branch/UTF-8 probes (premises of the pre only): none should panic.
func TestMisc(t *testing.T) {
	bad := "\xff\xfe"
	warnFailed(&pb.InternalRaftRequest{LeaseGrant: &pb.LeaseGrantRequest{TTL: 1}})                       // nil header
	warnFailed(&pb.InternalRaftRequest{Authenticate: &pb.InternalAuthenticateRequest{Name: bad}})         // %s of invalid UTF-8
	warnFailed(&pb.InternalRaftRequest{AuthRoleAdd: &pb.AuthRoleAddRequest{Name: bad}})                    // default, prototext string
	warnFailed(&pb.InternalRaftRequest{ClusterMemberAttrSet: &membershippb.ClusterMemberAttrSetRequest{
		MemberAttributes: &membershippb.Attributes{Name: bad, ClientUrls: []string{bad}}}})
	warnFailed(&pb.InternalRaftRequest{Put: &pb.PutRequest{Key: []byte(bad), Value: []byte(bad)}})         // loggable put
	warnFailed(&pb.InternalRaftRequest{Header: &pb.RequestHeader{Username: bad}, Txn: &pb.TxnRequest{
		Compare: []*pb.Compare{{Key: []byte(bad), TargetUnion: &pb.Compare_Value{Value: []byte(bad)}},
			{Key: []byte(bad), Target: 9, Result: 9, TargetUnion: &pb.Compare_Lease{Lease: 1}}},
		Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestRange{RequestRange: &pb.RangeRequest{Key: []byte(bad), SortOrder: 77}}},
			{Request: &pb.RequestOp_RequestTxn{RequestTxn: &pb.TxnRequest{}}}},
		Failure: []*pb.RequestOp{{}}}})                                                                    // enum out of range, empty op
	t.Log("ok")
}
