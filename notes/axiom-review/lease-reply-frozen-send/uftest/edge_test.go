package uftest

import (
	"bytes"
	"context"
	"testing"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
)

// Q4: a Grant reply whose Error is not UTF-8 (the frozen send does not exclude it): the server's marshal fails,
// the client gets grpc's Internal error (not a handler's), not a reply.
func TestGrantErrorNotUTF8(t *testing.T) {
	cl, stop := serve(t, &leaseSrv{grant: func() *pb.LeaseGrantResponse {
		return &pb.LeaseGrantResponse{Header: &pb.ResponseHeader{}, ID: 7, Error: "\xff"}
	}})
	defer stop()
	out, err := cl.LeaseGrant(context.Background(), &pb.LeaseGrantRequest{TTL: 10})
	t.Logf("client: out=%v err=%v", out, err)
	if err == nil {
		t.Fatal("expected an error")
	}
}

// Q4: a TimeToLive reply above the client's receive limit (raw grpc default 4 MiB): an error, not a panic.
func TestTTLOversized(t *testing.T) {
	big := bytes.Repeat([]byte("k"), 1<<20)
	cl, stop := serve(t, &leaseSrv{ttl: func() *pb.LeaseTimeToLiveResponse {
		return &pb.LeaseTimeToLiveResponse{Header: &pb.ResponseHeader{}, ID: 7, Keys: [][]byte{big, big, big, big, big}}
	}})
	defer stop()
	out, err := cl.LeaseTimeToLive(context.Background(), &pb.LeaseTimeToLiveRequest{ID: 7, Keys: true})
	t.Logf("client: out=nil? %v err=%v", out == nil, err)
	if err == nil {
		t.Fatal("expected an error")
	}
}

// Q4: nil vs empty keys at the sender: every element is sent (an empty one as an empty record); the decoded
// Keys slice is nil iff there is no key; each decoded element is a fresh copy of the sender's bytes.
func TestTTLNilEmptyKeys(t *testing.T) {
	for _, ks := range [][][]byte{nil, {}, {nil}, {{}, nil, []byte("a")}} {
		cl, stop := serve(t, &leaseSrv{ttl: func() *pb.LeaseTimeToLiveResponse {
			return &pb.LeaseTimeToLiveResponse{Header: &pb.ResponseHeader{}, ID: 7, Keys: ks}
		}})
		out, err := cl.LeaseTimeToLive(context.Background(), &pb.LeaseTimeToLiveRequest{ID: 7, Keys: true})
		stop()
		if err != nil || len(out.Keys) != len(ks) || out.Header == nil {
			t.Fatalf("%q: %v %v", ks, err, out)
		}
		t.Logf("sender keys %q (len %d) -> decoded %q (len %d, nil=%v), header non-nil", ks, len(ks), out.Keys, len(out.Keys), out.Keys == nil)
	}
}
