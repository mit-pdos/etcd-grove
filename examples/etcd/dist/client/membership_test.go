package client

import (
	"testing"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
)

func TestCheckMembers(t *testing.T) {
	peers := map[uint64]string{1: "a", 2: "b"}
	a := &pb.Member{ID: 1, PeerURLs: []string{"a"}}
	b := &pb.Member{ID: 2, PeerURLs: []string{"b"}, IsLearner: true}
	checkMembers([]*pb.Member{b, a}, peers, 2)
	for _, bad := range [][]*pb.Member{
		{a}, {a, a}, {a, nil}, {a, {ID: 2, PeerURLs: []string{"b"}}},
		{a, {ID: 2, PeerURLs: []string{"c"}, IsLearner: true}},
		{a, {ID: 3, PeerURLs: []string{"b"}, IsLearner: true}},
	} {
		func() {
			defer func() {
				if recover() == nil {
					t.Errorf("accepted %v", bad)
				}
			}()
			checkMembers(bad, peers, 2)
		}()
	}
}
