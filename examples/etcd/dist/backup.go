package dist

import (
	"fmt"
	"os"
	"path/filepath"
	"strconv"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/backup"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/client"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/lib/robust"
)

func backupEligible(d Deployment) bool {
	return len(d.Members) == 1 && !d.Cfg.Auth &&
		len(d.Workloads) == 1 && d.Workloads[0].Kind == deployment.PutGet && WellFormed(d) == nil
}

// StartWithBackup runs PutGet and a single offline restore check in separate
// stable processes against one auth-off voter. Other deployments use Start.
func StartWithBackup(d Deployment, r *robust.Run, n *robust.Network, ms []*robust.Machine, nodes [][]*robust.Machine) (*Cluster, error) {
	if !backupEligible(d) {
		return Start(d, r, n, ms, nodes)
	}
	m, err := n.AddMachine(RoleBackup)
	if err != nil {
		return nil, err
	}
	c, err := Start(d, r, n, ms, nodes)
	if err != nil {
		return nil, err
	}
	c.backup = m
	c.machines = append(c.machines, m)
	return c, nil
}

// Both clients participate in network faults. Wait for both and surface a
// panic in either, even if the other has already finished.
func (c *Cluster) runBackupClients() Result {
	var clients []robust.Client
	for i, m := range []*robust.Machine{c.clients[0], c.backup} {
		clients = append(clients, robust.Client{Name: m.Name, Machine: m,
			Args: []string{RoleBackup, c.file, strconv.Itoa(i)}, Ready: ReadyFile(c.file, i)})
	}
	lines := c.run.RunClientsAwait(nil, clients, c.machines, c.await)
	return Result{Lines: lines, Err: c.run.Err()}
}

func runBackup(d Deployment, file string, i int) error {
	if !backupEligible(d) || (i != 0 && i != 1) {
		return fmt.Errorf("invalid backup deployment or client index %d", i)
	}
	if err := os.WriteFile(ReadyFile(file, i), nil, 0o644); err != nil {
		return err
	}
	if i == 0 {
		fmt.Printf("putget: %v\n", client.RunPutGet(d.Endpoints()))
		return nil
	}
	// A fresh private directory on the stable filesystem, disjoint from
	// the member's restartable disk. Only this process opens the two copies.
	dir, err := os.MkdirTemp(filepath.Dir(file), "backup-")
	if err != nil {
		return err
	}
	if err := os.Mkdir(filepath.Join(dir, "out"), 0o700); err != nil {
		return err
	}
	if backup.Run(d.Members[0].Client, dir) {
		fmt.Println("backup: checked")
	} else {
		fmt.Println("backup: Save failed")
	}
	return nil
}
