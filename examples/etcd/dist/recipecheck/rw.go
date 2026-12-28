package recipecheck

import (
	"context"

	"go.etcd.io/etcd/api/v3/mvccpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/client/v3/concurrency"
	recipe "go.etcd.io/etcd/client/v3/experimental/recipes"
)

// CheckRW races a writer against the release of an observed reader.
// Both sessions must use cli.
func CheckRW(ctx context.Context, cli *clientv3.Client, a, b *concurrency.Session) bool {
	reader := recipe.NewRWMutex(a, "recipes/rw")
	if reader.RLock() != nil {
		return false
	}
	before, err := cli.KV.Get(ctx, "recipes/rw/read/", clientv3.WithPrefix())
	if err != nil || len(before.Kvs) == 0 {
		reader.RUnlock()
		return false
	}
	rev := before.Header.Revision
	done := make(chan bool, 1)
	go func() {
		done <- checkWriter(ctx, cli, b, rev)
	}()
	if reader.RUnlock() != nil {
		return false
	}
	return <-done
}

func checkWriter(ctx context.Context, cli *clientv3.Client, b *concurrency.Session, before int64) bool {
	writer := recipe.NewRWMutex(b, "recipes/rw")
	if writer.Lock() != nil {
		return false
	}
	after, err := cli.KV.Get(ctx, "recipes/rw/read/", clientv3.WithPrefix())
	if err == nil && !allNewer(after.Kvs, before) {
		panic("dist recipes: earlier reader survived writer Lock")
	}
	return writer.Unlock() == nil && err == nil
}

// Readers may join the queue while the writer holds the lock.
func allNewer(kvs []*mvccpb.KeyValue, before int64) bool {
	for _, kv := range kvs {
		if kv.ModRevision <= before {
			return false
		}
	}
	return true
}
