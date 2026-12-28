// Package readlaunch starts the read proxy and its selected KV clients.
// Each machine checks the same deployment as the direct clients.
package readlaunch

import (
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/client"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/readproxy"
)

// Serve starts the proxy at the fresh address supplied by the launcher.
func Serve(d deployment.Deployment, proxy string) {
	if deployment.WellFormed(d) != nil {
		return
	}
	readproxy.Serve(proxy, d.Endpoints())
}

// Node keeps the original KV client's index, address and endpoint rotation.
func Node(d deployment.Deployment, n int, proxy string) {
	if deployment.WellFormed(d) != nil {
		return
	}
	j, c, ok := d.Node(n)
	if !ok {
		return
	}
	if d.Workloads[j].Kind != deployment.KV {
		return
	}
	readproxy.Node(c, d.Nodes[j][c], client.Rotate(d.Endpoints(), c), proxy)
}
