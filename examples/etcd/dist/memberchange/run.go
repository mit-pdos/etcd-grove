// Package memberchange runs one membership writer beside the KV workload.
package memberchange

import (
	"context"
	"time"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/etcdserver/api/membership"
	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// Eligible limits membership changes to one auth-off KV workload with room for a learner.
func Eligible(d deployment.Deployment) bool {
	if d.Cfg.Auth || len(d.Workloads) != 1 || d.Workloads[0].Kind != deployment.KV || len(d.Members) >= deployment.MaxMembers || deployment.WellFormed(d) != nil {
		return false
	}
	for _, m := range d.Members {
		if m.Name == "joining" || m.Health != "" || m.StopAfter != 0 {
			return false
		}
	}
	return true
}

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

// Run returns "checked" only after the original voter set is restored.
// Retry explicit readiness rejections only. An ambiguous RPC failure may
// have taken effect, so stop the sequence and leave that run unchecked.
func Run(d deployment.Deployment, peer, next, client, dir string) string {
	if !Eligible(d) {
		return "invalid deployment"
	}
	cli, err := etcdstart.NewClients(d.Endpoints(), zap.NewNop())
	if err != nil {
		return "dial failed"
	}
	defer cli.Close()
	ctx, cancel := context.WithTimeout(context.Background(), 45*time.Second)
	defer cancel()
	url := "http://" + peer
	added, err := cli.MemberAddAsLearner(ctx, []string{url})
	for err == rpctypes.ErrUnhealthy && ctx.Err() == nil {
		time.Sleep(time.Second)
		added, err = cli.MemberAddAsLearner(ctx, []string{url})
	}
	if err != nil {
		return "add failed"
	}
	if added.Member == nil {
		panic("missing learner ID")
	}
	id := added.Member.ID
	if id == 0 {
		return "reserved ID"
	}
	check([]*pb.Member{added.Member}, id, url, true)
	checkSet(d, added.Members, id, url, true)
	// The new ID depends on time. Check raft's reserved IDs and etcd's
	// request ID prefix before starting another request generator.
	if !deployment.RaftIdOk(id) || id&0xffff == 0 {
		return "reserved ID"
	}
	for _, m := range d.Members {
		if initialID(d, m)&0xffff == id&0xffff {
			return "ID prefix collision"
		}
	}
	if err := server.Join(ctx, d, peer, next, client, dir); err != nil {
		return "join failed"
	}
	promoted, err := cli.MemberPromote(ctx, id)
	for err == rpctypes.ErrMemberLearnerNotReady && ctx.Err() == nil {
		time.Sleep(time.Second)
		promoted, err = cli.MemberPromote(ctx, id)
	}
	if err != nil {
		return "promotion failed"
	}
	checkSet(d, promoted.Members, id, url, false)
	newURL := "http://" + next
	updated, err := cli.MemberUpdate(ctx, id, []string{newURL})
	if err != nil {
		return "update failed"
	}
	checkSet(d, updated.Members, id, newURL, false)
	removed, err := cli.MemberRemove(ctx, id)
	for err == rpctypes.ErrUnhealthy && ctx.Err() == nil {
		time.Sleep(time.Second)
		removed, err = cli.MemberRemove(ctx, id)
	}
	if err != nil {
		return "remove failed"
	}
	checkSet(d, removed.Members, 0, "", false)
	final, err := cli.MemberList(ctx)
	if err != nil {
		return "list failed"
	}
	checkSet(d, final.Members, 0, "", false)
	return "checked"
}
