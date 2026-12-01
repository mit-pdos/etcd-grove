package paxosnet

import "github.com/mit-pdos/etcd-grove/examples/lib/scw"

// The deployment, as every machine's program receives it (vsrnet's, hraftnet's and etcd/dist's
// pattern): one value, checked first by every program (WellFormed), which returns at once if the
// check fails. So the theorem quantifies over every deployment, with no premise on it.

// ClientAddrs is a client machine's two addresses: its paxos node's (paxos.NewNetCluster listens
// there; it hosts the client's proposer and its box, where the learners report what they learned)
// and the one it serves the orchestrator's calls at (remote.ServeClient).
type ClientAddrs struct {
	Paxos string
	Serve string
}

// Deployment is the system's deployment: the acceptor machines (Acceptors[i] runs acceptor i+1),
// the learner machines (Learners[j] runs learner 2001+j) and the client machines (Clients[c] is
// client c's: its proposer 1001+c and box 3001+c). The orchestrator listens nowhere, so it has no
// address.
type Deployment struct {
	Acceptors []string
	Learners  []string
	Clients   []ClientAddrs
}

// The bounds on a deployment's sizes, all the code's (paxos's netcluster.go, "Bounds as
// paxos-m0's NewCluster"): the agents' ids must be distinct, acceptors 1..nA, proposers
// 1001+c, learners 2001+j, boxes 3001+c, so at most 1000 of each kind (and a proposer's id stays
// below 1<<16, as its proposal numbers lastSeq<<16 | id need).
const (
	// MaxAcceptors: acceptor ids 1..nA stay below the first proposer's, 1001.
	MaxAcceptors uint64 = 1000
	// MaxLearners: learner ids 2001+j stay below the first box's, 3001.
	MaxLearners uint64 = 1000
	// MaxClients: proposer ids 1001+c stay below the first learner's, 2001.
	MaxClients uint64 = 1000
)

// Addrs is every address of d: the acceptors', the learners', the clients' paxos addresses (in
// that order, PaxosAddrs), then the clients' serve addresses.
func (d Deployment) Addrs() []string {
	as := PaxosAddrs(d)
	for _, c := range d.Clients {
		as = append(as, c.Serve)
	}
	return as
}

// PaxosAddrs is d's paxos node addresses in paxos.NewNetCluster's and paxos.RunServer's layout:
// acceptor i+1's at index i, learner 2001+j's at nA+j, client c's at nA+nL+c.
func PaxosAddrs(d Deployment) []string {
	var as []string
	for _, a := range d.Acceptors {
		as = append(as, a)
	}
	for _, a := range d.Learners {
		as = append(as, a)
	}
	for _, c := range d.Clients {
		as = append(as, c.Paxos)
	}
	return as
}

// WellFormed says whether d is a deployment the system runs: 1 to MaxAcceptors acceptors (a
// proposer needs a majority of at least one acceptor), 0 to MaxLearners learners (with none, no
// proposal learns its outcome: every operation is unknown), 1 to MaxClients clients, and every
// address (Addrs) valid (AddrOk) and distinct from the others (one listener per address).
func WellFormed(d Deployment) bool {
	na := uint64(len(d.Acceptors))
	nl := uint64(len(d.Learners))
	nc := uint64(len(d.Clients))
	if na < 1 || MaxAcceptors < na || MaxLearners < nl || nc < 1 || MaxClients < nc {
		return false
	}
	seen := make(map[string]bool)
	for _, a := range d.Addrs() {
		if !scw.AddrOk(a) || seen[a] {
			return false
		}
		seen[a] = true
	}
	return true
}

// ExampleDeployment is the deployment the system ran at before the deployment value: three
// acceptors, two learners and four clients, every address on 127.0.0.1 (acceptors 7401..7403,
// learners 7404..7405, the clients' paxos addresses 7406..7409 and serve addresses 7411..7414), as
// the old PaxosAddrs() and ClientAddrs() had them.
func ExampleDeployment() Deployment {
	var d Deployment
	for i := uint64(0); i < 3; i++ {
		d.Acceptors = append(d.Acceptors, "127.0.0.1:"+digits(7401+i))
	}
	for j := uint64(0); j < 2; j++ {
		d.Learners = append(d.Learners, "127.0.0.1:"+digits(7404+j))
	}
	for c := uint64(0); c < 4; c++ {
		d.Clients = append(d.Clients, ClientAddrs{Paxos: "127.0.0.1:" + digits(7406+c),
			Serve: "127.0.0.1:" + digits(7411+c)})
	}
	return d
}
