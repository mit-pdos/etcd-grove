// Package marshaluserbig shows the gap of the axioms proto.MarshalUser, proto.MarshalRole and proto.MarshalIRR (its
// coreOk): they promise that proto.Marshal returns, with no premise on the size, but a message whose encoding needs 2^48 bytes or more
// makes it panic (makeslice). Memory does not bound the encoding: parts that share storage are encoded once per
// reference. etcd's auth store is not known to reach it: it marshals users and roles it decoded or built itself.
package marshaluserbig

import (
	"strings"
	"testing"

	"go.etcd.io/etcd/api/v3/authpb"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/protobuf/proto"
)

func mustPanic(t *testing.T, m proto.Message) {
	t.Helper()
	defer func() {
		p := recover()
		if p == nil {
			t.Fatal("proto.Marshal returned: the axioms' missing size premise is not needed")
		}
		t.Logf("proto.Marshal panics: %v", p)
	}()
	proto.Marshal(m)
}

func TestUser(t *testing.T) {
	s := strings.Repeat("a", 1<<27)
	roles := make([]string, 1<<22)
	for i := range roles {
		roles[i] = s
	}
	mustPanic(t, &authpb.User{Roles: roles})
}

func TestRole(t *testing.T) {
	p := &authpb.Permission{Key: make([]byte, 1<<27)}
	perms := make([]*authpb.Permission, 1<<22)
	for i := range perms {
		perms[i] = p
	}
	mustPanic(t, &authpb.Role{KeyPermission: perms})
}

func TestInternalRaftRequest(t *testing.T) {
	op := &pb.RequestOp{Request: &pb.RequestOp_RequestPut{RequestPut: &pb.PutRequest{
		Key: []byte("k"), Value: make([]byte, 1<<27)}}}
	ops := make([]*pb.RequestOp, 1<<22)
	for i := range ops {
		ops[i] = op
	}
	mustPanic(t, &pb.InternalRaftRequest{Txn: &pb.TxnRequest{Success: ops}})
}
