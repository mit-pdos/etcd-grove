package client

import (
	"context"

	"go.etcd.io/etcd/client/v3/concurrency"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/recipecheck"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// RunRecipes checks a queue, a barrier and a reader/writer handoff on disjoint prefixes.
func RunRecipes(eps []string) Result {
	cli, err := newClient(eps)
	if err != nil {
		return ended("recipes: connect")
	}
	defer cli.Close()
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	defer cancel()
	a, err := concurrency.NewSession(cli, concurrency.WithContext(ctx), concurrency.WithTTL(2))
	if err != nil {
		return ended("recipes: first session")
	}
	defer a.Close()
	b, err := concurrency.NewSession(cli, concurrency.WithContext(ctx), concurrency.WithTTL(2))
	if err != nil {
		return ended("recipes: second session")
	}
	defer b.Close()
	if a.Lease() == b.Lease() {
		return ended("recipes: same lease")
	}
	if !recipecheck.Check(ctx, cli) {
		return ended("recipes: queue or barrier incomplete")
	}
	if !recipecheck.CheckRW(ctx, cli, a, b) {
		return ended("recipes: reader/writer handoff incomplete")
	}
	return checked()
}
