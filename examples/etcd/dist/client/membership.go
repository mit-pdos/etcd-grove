package client

import (
	"context"
	"time"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	clientv3 "go.etcd.io/etcd/client/v3"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// checkMembers checks the exact set of IDs, peer URLs and voter/learner
// roles. Names and client URLs can change independently as members publish.
func checkMembers(ms []*pb.Member, peers map[uint64]string, learner uint64) {
	if len(ms) != len(peers) {
		panic("dist membership: wrong member count")
	}
	seen := map[uint64]bool{}
	for _, m := range ms {
		if m == nil || seen[m.ID] || len(m.PeerURLs) != 1 || peers[m.ID] == "" ||
			m.PeerURLs[0] != peers[m.ID] || m.IsLearner != (m.ID == learner) {
			panic("dist membership: wrong or repeated member, peer URL or learner status")
		}
		seen[m.ID] = true
	}
}

// Check the change response and a subsequent linearizable MemberList.
// No other workload can reconfigure this deployment.
func checkChange(cli *clientv3.Client, ms []*pb.Member, peers map[uint64]string, learner uint64) bool {
	checkMembers(ms, peers, learner)
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	resp, err := cli.MemberList(ctx)
	cancel()
	if err != nil {
		return false
	}
	checkMembers(resp.Members, peers, learner)
	return true
}

// RunMembership changes only the last peer, once. Any RPC error ends the
// sequence: an unacknowledged change may still take effect. The sleeps give
// strict reconfiguration's health interval and learner catch-up time to pass;
// neither is a safety assumption.
func RunMembership(d deployment.Deployment, ready func()) Result {
	cli, err := newClient(d.Endpoints())
	if err != nil {
		return ended("membership client")
	}
	defer cli.Close()
	peers := map[uint64]string{}
	for i, id := range d.InitialIDs() {
		peers[id] = "http://" + d.Members[i].Peer
	}
	peer := "http://" + d.Members[len(d.Members)-1].Peer
	time.Sleep(6 * time.Second)
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	add, err := cli.MemberAddAsLearner(ctx, []string{peer})
	cancel()
	if err != nil {
		return ended("add learner")
	}
	m := add.Member
	if m == nil || !m.IsLearner || len(m.PeerURLs) != 1 || m.PeerURLs[0] != peer || peers[m.ID] != "" {
		panic("dist membership: wrong learner added")
	}
	id := m.ID
	if !d.JoinIDOk(id) {
		return ended("unsupported learner ID")
	}
	peers[id] = peer
	if !checkChange(cli, add.Members, peers, id) {
		return ended("list after add")
	}
	time.Sleep(3 * time.Second)
	ctx, cancel = context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	promote, err := cli.MemberPromote(ctx, id)
	cancel()
	if err != nil {
		return ended("promote learner")
	}
	ready()
	if !checkChange(cli, promote.Members, peers, 0) {
		return ended("list after promotion")
	}
	time.Sleep(3 * time.Second)
	ctx, cancel = context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	remove, err := cli.MemberRemove(ctx, id)
	cancel()
	if err != nil {
		return ended("remove promoted member")
	}
	delete(peers, id)
	if !checkChange(cli, remove.Members, peers, 0) {
		return ended("list after removal")
	}
	return checked()
}
