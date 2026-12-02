package hraftnet

import (
	"net"
	"time"

	"github.com/hashicorp/raft"
	"github.com/hashicorp/raft/examples/hraftnet/rpctransport"
)

// (share.go: named to sort after the driver's other files, so that the package's imports keep their
// order.) The driver's helpers that the traced deployment (examples/antithesis, #68) reuses, exported.

// ServerID is server s's raft ID (serverID).
func ServerID(s uint64) raft.ServerID { return serverID(s) }

// ServerAddr is server s's raft address (serverAddr).
func ServerAddr(s uint64) raft.ServerAddress { return serverAddr(s) }

// Peers is every server's net/rpc address in d, by raft address (peers).
func Peers(d Deployment) map[raft.ServerAddress]string { return peers(d) }

// BootConfiguration is servers 1..n0 as voters (bootConfiguration).
func BootConfiguration(n0 uint64) raft.Configuration { return bootConfiguration(n0) }

// Listen listens at addr, retrying a failed Listen (listen).
func Listen(addr string) net.Listener { return listen(addr) }

// Rnd is a number below n, at random (rnd).
func Rnd(n uint64) uint64 { return rnd(n) }

// ServerConns is a connection to every server's API in d (serverConns).
func ServerConns(d Deployment) []*rpctransport.Conn { return serverConns(d) }

// AdminTarget is the server the admin asks (adminTarget).
func AdminTarget(conns []*rpctransport.Conn) uint64 { return adminTarget(conns) }

// APITimeout is a call's wait for a server's API answer (apiTimeout).
func APITimeout() time.Duration { return apiTimeout() }

// RemoteCheck checks d's clients' operations, ops each (remoteCheck).
func RemoteCheck(d Deployment, ops uint64) { remoteCheck(d, ops) }
