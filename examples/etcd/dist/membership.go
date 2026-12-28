package dist

import (
	"fmt"
	"os"
	"path/filepath"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/memberchange"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"
	"github.com/mit-pdos/etcd-grove/examples/lib/robust"
)

const RoleVoter = "initial-voter"
const RoleMembership = "membership"

func freshAddresses(d Deployment, peer, next, client string) bool {
	return peer != next && peer != client && client != next && readProxyAddrOK(d, peer) && readProxyAddrOK(d, next) && readProxyAddrOK(d, client)
}

// StartWithMembership runs the ordinary KV workload and a membership writer
// hosting a learner on a stable machine. Start the original voters with etcd
// main for MaxLearners=1 and strict reconfiguration checks on every boot.
func StartWithMembership(d Deployment, r *robust.Run, n *robust.Network, ms []*robust.Machine, nodes [][]*robust.Machine) (*Cluster, error) {
	if !memberchange.Eligible(d) {
		return Start(d, r, n, ms, nodes)
	}
	m, err := n.AddMachine(RoleMembership)
	if err != nil {
		return nil, err
	}
	peer, next, client := m.IP+":2470", m.IP+":2471", m.IP+":2472"
	if !freshAddresses(d, peer, next, client) {
		return Start(d, r, n, ms, nodes)
	}
	c, err := start(d, r, n, ms, nodes, RoleVoter)
	if err != nil {
		return nil, err
	}
	c.machines = append(c.machines, m)
	c.membership = &robust.Client{Name: RoleMembership, Machine: m, Args: []string{RoleMembership, c.file, "0", peer, next, client}, Ready: ReadyFile(c.file, 1)}
	return c, nil
}

func runMembership(d Deployment, file string, i int, peer, next, client string) error {
	if i != 0 || !memberchange.Eligible(d) || !freshAddresses(d, peer, next, client) {
		return fmt.Errorf("invalid membership plan")
	}
	dir, err := os.MkdirTemp(filepath.Dir(file), "joining-")
	if err != nil {
		return err
	}
	if err := os.WriteFile(ReadyFile(file, 1), nil, 0644); err != nil {
		return err
	}
	fmt.Printf("membership: %s\n", memberchange.Run(d, peer, next, client, dir))
	return nil
}

// runVoter uses the same deployment check on every restart.
func runVoter(d Deployment, i int) error {
	if !memberchange.Eligible(d) || i < 0 || i >= len(d.Members) {
		return fmt.Errorf("invalid membership voter")
	}
	server.EtcdMain(server.ConfigOf(d, i))
	return fmt.Errorf("server.EtcdMain returned")
}
