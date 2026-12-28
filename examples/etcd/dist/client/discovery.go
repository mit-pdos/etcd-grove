package client

import (
	"context"
	"strconv"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// discoverySizeKey is where etcd's discovery reads the size of the cluster that bootstraps under token
// (v3discovery's getClusterSizeKey).
func discoverySizeKey(token string) string {
	return "/_etcd/registry/" + token + "/_config/size"
}

// MainDiscoverySize is the machine of the deployment d that prepares its discovery service, as etcd's
// documentation has the operator do before starting the members: it writes the cluster's size, and
// tries again until a write succeeds (every write is the same). It checks nothing: that every member learns the same
// cluster is what d's workloads check. If d is not well formed or has no discovery service, it
// returns at once. A member that starts before the size is written stops with etcd's error.
func MainDiscoverySize(d deployment.Deployment) {
	if deployment.WellFormed(d) != nil || len(d.Discovery) == 0 {
		return
	}
	cli, err := newClient(d.DiscoveryService().Endpoints())
	if err != nil {
		return
	}
	defer cli.Close()
	for {
		ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
		_, err := cli.Put(ctx, discoverySizeKey(d.Token), strconv.Itoa(len(d.Members)))
		cancel()
		if err == nil {
			return
		}
		time.Sleep(time.Second)
	}
}
