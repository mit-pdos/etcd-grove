// Package recipecheck checks a queue claim and a barrier handoff against
// linearizable reads from the same client.
package recipecheck

import (
	"context"

	"go.etcd.io/etcd/api/v3/mvccpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	recipe "go.etcd.io/etcd/client/v3/experimental/recipes"
)

// Check returns false if either observation is inconclusive.
func Check(ctx context.Context, cli *clientv3.Client) bool {
	return checkQueue(ctx, cli) && checkBarrier(ctx, cli)
}

func checkQueue(ctx context.Context, cli *clientv3.Client) bool {
	q := recipe.NewQueue(cli, "recipes/q")
	if q.Enqueue("first") != nil || q.Enqueue("second") != nil {
		return false
	}
	before, err := cli.KV.Get(ctx, "recipes/q", clientv3.WithPrefix())
	if err != nil || len(before.Kvs) != 2 {
		return false
	}
	got, err := q.Dequeue()
	if err != nil {
		return false
	}
	after, err := cli.KV.Get(ctx, "recipes/q", clientv3.WithPrefix())
	if err != nil || len(after.Kvs) != 1 {
		return false
	}
	// This exact version must have survived from the first read.
	if after.Kvs[0].ModRevision > before.Header.Revision {
		return false
	}
	return checkFIFO(got, before.Kvs[0], before.Kvs[1], after.Kvs[0])
}

// Prefix reads return keys in key order. Either record may be the
// survivor, and equal modification revisions allow either claim.
func checkFIFO(got string, x, y, w *mvccpb.KeyValue) bool {
	if string(w.Key) == string(y.Key) && got == string(x.Value) && x.ModRevision <= w.ModRevision {
		return true
	}
	if string(w.Key) == string(x.Key) && got == string(y.Value) && y.ModRevision <= w.ModRevision {
		return true
	}
	panic("dist recipes: wrong queue claim")
}

func checkBarrier(ctx context.Context, cli *clientv3.Client) bool {
	b := recipe.NewBarrier(cli, "recipes/barrier")
	if b.Hold() != nil {
		return false
	}
	before, err := cli.KV.Get(ctx, "recipes/barrier")
	if err != nil || len(before.Kvs) == 0 {
		return false
	}
	rev := before.Header.Revision
	done := make(chan bool, 1)
	go func() {
		done <- checkWait(ctx, cli, b, rev)
	}()
	if b.Release() != nil {
		return false
	}
	return <-done
}

func checkWait(ctx context.Context, cli *clientv3.Client, b *recipe.Barrier, before int64) bool {
	if b.Wait() != nil {
		return false
	}
	after, err := cli.KV.Get(ctx, "recipes/barrier")
	if err != nil {
		return false
	}
	// Another Hold may already have created a new generation.
	if len(after.Kvs) != 0 && after.Kvs[0].CreateRevision <= before {
		panic("dist recipes: barrier generation survived Wait")
	}
	return true
}
