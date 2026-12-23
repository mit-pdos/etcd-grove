package releasecheck

import (
	"context"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/etcdserver/api/v3election"
	epb "go.etcd.io/etcd/server/v3/etcdserver/api/v3election/v3electionpb"
	"go.etcd.io/etcd/server/v3/etcdserver/api/v3lock"
	lpb "go.etcd.io/etcd/server/v3/etcdserver/api/v3lock/v3lockpb"
)

// A release retires the observed creation. Another acquisition under the
// same lease may already have reused the key.
func checkRetired(ctx context.Context, cli *clientv3.Client, key []byte, created int64) bool {
	r, err := cli.KV.Get(ctx, string(key))
	if err != nil {
		return false
	}
	if len(r.Kvs) != 0 && r.Kvs[0].CreateRevision == created {
		panic("dist locks: released key still has the same creation revision")
	}
	return true
}

// Call the server handlers directly over the contest's networked client.
func Check(ctx context.Context, cli *clientv3.Client, lease int64) bool {
	locks := v3lock.NewLockServer(cli)
	l, err := locks.Lock(ctx, &lpb.LockRequest{Name: []byte("api/mutex"), Lease: lease})
	if err != nil {
		return false
	}
	// A queued Lock can return a header newer than its key.
	before, err := cli.KV.Get(ctx, string(l.Key))
	if err != nil || len(before.Kvs) == 0 {
		return false
	}
	created := before.Kvs[0].CreateRevision
	if _, err := locks.Unlock(ctx, &lpb.UnlockRequest{Key: l.Key}); err != nil {
		return false
	}
	if !checkRetired(ctx, cli, l.Key, created) {
		return false
	}

	return checkElection(ctx, cli, lease)
}

func checkElection(ctx context.Context, cli *clientv3.Client, lease int64) bool {
	e := v3election.NewElectionServer(cli)
	name := []byte("api/election")
	won, err := e.Campaign(ctx, &epb.CampaignRequest{Name: name, Lease: lease, Value: []byte("first")})
	if err != nil {
		return false
	}
	if _, err := e.Proclaim(ctx, &epb.ProclaimRequest{Leader: won.Leader, Value: []byte("second")}); err != nil {
		return false
	}
	if _, err := e.Leader(ctx, &epb.LeaderRequest{Name: name}); err != nil {
		return false
	}
	if _, err := e.Resign(ctx, &epb.ResignRequest{Leader: won.Leader}); err != nil {
		return false
	}
	return checkRetired(ctx, cli, won.Leader.Key, won.Leader.Rev)
}
