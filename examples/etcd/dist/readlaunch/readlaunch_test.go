package readlaunch

import (
	"testing"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
)

func TestRejectInvalidInputs(t *testing.T) {
	d := deployment.Deployment{
		Members:   []deployment.Member{{Name: "m", Peer: "127.0.0.1:2380", Client: "127.0.0.1:2379"}},
		Token:     "readlaunch",
		Cfg:       deployment.ServerCfg{SnapCount: 10, CatchUp: 1},
		Workloads: []deployment.Workload{{Kind: deployment.Watch, Clients: 1, Ops: 1}},
		Nodes:     [][]string{{"127.0.0.1:2390"}},
	}
	if err := deployment.WellFormed(d); err != nil {
		t.Fatal(err)
	}
	const p = "127.0.0.1:2391"
	Node(d, -1, p)
	Node(d, 1, p)
	Node(d, 0, p) // A watch writer cannot use the KV proxy.
	d.Members = nil
	d.Workloads[0].Kind = deployment.KV
	Serve(d, p)
	Node(d, 0, p)
}
