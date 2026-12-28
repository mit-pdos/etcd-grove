// Package memberchange runs one membership writer beside the KV workload.
package memberchange

import (
	"context"
	"time"

	"github.com/goose-lang/primitive"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/etcdserver/api/membership"
	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// Match IDs, roles and peer URLs, independent of ordering. Names and client
// URLs are published separately and may lag a configuration change.
func check(ms []*pb.Member, id uint64, peer string, learner bool) {
	found := false
	for _, m := range ms {
		if m == nil {
			panic("nil member")
		}
		if m.ID == id {
			if found || m.IsLearner != learner || len(m.PeerURLs) != 1 || m.PeerURLs[0] != peer {
				panic("duplicate or inconsistent member")
			}
			found = true
		}
	}
	if !found {
		panic("missing member")
	}
}

func initialID(d deployment.Deployment, m deployment.Member) uint64 {
	u := types.URLs{{Scheme: "http", Host: m.Peer}}
	return uint64(membership.NewMember(m.Name, u, d.Token, nil).ID)
}

// The initial IDs are distinct by WellFormed. id==0 denotes no extra member.
func checkSet(d deployment.Deployment, ms []*pb.Member, id uint64, peer string, learner bool) {
	want := len(d.Members)
	if id != 0 {
		want++
		check(ms, id, peer, learner)
	}
	if len(ms) != want {
		panic("wrong member count")
	}
	for _, m := range d.Members {
		check(ms, initialID(d, m), "http://"+m.Peer, false)
	}
}

const (
	add = iota
	addAndJoin
	promote
	update
	remove
)

// At most one extra member is present. Only a learner can be promoted,
// and only a member added by this writer can be changed or removed.
func choose(id uint64, learner bool, draw uint64) int {
	if id == 0 {
		return int(draw%2) + add
	}
	if learner {
		return int(draw%3) + promote
	}
	return int(draw%2) + update
}

// Run assumes a validated deployment and two spare peer addresses.
// Every attempt consumes a step, including explicit readiness refusals.
// An ambiguous RPC failure may have changed the cluster. Stop there.
func Run(d deployment.Deployment, peer, next, client, dir string, ops int) string {
	cli, err := etcdstart.NewClients(d.Endpoints(), zap.NewNop())
	if err != nil {
		return "dial failed"
	}
	defer cli.Close()
	ctx, cancel := context.WithTimeout(context.Background(), 45*time.Second)
	defer cancel()

	// Do not reuse a request ID prefix, even after removing its member.
	used := map[uint64]bool{}
	for _, m := range d.Members {
		used[initialID(d, m)&0xffff] = true
	}
	var id uint64
	learner, changed := false, false
	var stop func()
	defer func() {
		if stop != nil {
			stop()
		}
	}()
	for i := 0; i < ops; i++ {
		op := choose(id, learner, primitive.RandomUint64())
		switch op {
		case add, addAndJoin:
			if primitive.RandomUint64()%2 == 0 {
				peer, next = next, peer
			}
			url := "http://" + peer
			added, err := cli.MemberAddAsLearner(ctx, []string{url})
			if err == rpctypes.ErrUnhealthy {
				time.Sleep(time.Second)
				continue
			}
			if err != nil {
				return "add failed"
			}
			if added.Member == nil {
				panic("missing learner ID")
			}
			id, learner = added.Member.ID, true
			if id == 0 {
				return "reserved ID"
			}
			check([]*pb.Member{added.Member}, id, url, true)
			checkSet(d, added.Members, id, url, true)
			if !deployment.RaftIdOk(id) || id&0xffff == 0 {
				return "reserved ID"
			}
			if used[id&0xffff] {
				return "ID prefix collision"
			}
			used[id&0xffff] = true
			if op == addAndJoin {
				stop, err = server.Join(ctx, d, peer, next, client, dir)
				if err != nil {
					return "join failed"
				}
			}
		case promote:
			promoted, err := cli.MemberPromote(ctx, id)
			if err == rpctypes.ErrMemberLearnerNotReady || err == rpctypes.ErrUnhealthy {
				continue
			}
			if err != nil {
				return "promotion failed"
			}
			learner = false
			checkSet(d, promoted.Members, id, "http://"+peer, learner)
		case update:
			updated, err := cli.MemberUpdate(ctx, id, []string{"http://" + next})
			if err != nil {
				return "update failed"
			}
			peer, next = next, peer
			checkSet(d, updated.Members, id, "http://"+peer, learner)
		case remove:
			removed, err := cli.MemberRemove(ctx, id)
			if err == rpctypes.ErrUnhealthy {
				time.Sleep(time.Second)
				continue
			}
			if err != nil {
				return "remove failed"
			}
			id, learner = 0, false
			checkSet(d, removed.Members, id, "", learner)
			if stop != nil {
				stop()
				stop = nil
			}
			// etcd derives the ID from the URL and whole Unix seconds.
			if i+1 < ops {
				time.Sleep(time.Second)
			}
		}
		changed = true
	}
	if !changed {
		return "no changes"
	}
	final, err := cli.MemberList(ctx)
	if err != nil {
		return "list failed"
	}
	checkSet(d, final.Members, id, "http://"+peer, learner)
	return "checked"
}
