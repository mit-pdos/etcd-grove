package paxosnet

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
		if !AddrOk(a) || seen[a] {
			return false
		}
		seen[a] = true
	}
	return true
}

// AddrOk is the net extension's addrOk (Lean: Net.addrOk): a canonical a.b.c.d:p, the first octet
// 1-223, the port 1-65535 outside Linux's ephemeral range. vsrnet's AddrOk's code (itself
// hraftnet's and etcd/dist's deployment.AddrOk's), copied with its decimal helper, so that its
// proof is reused.
func AddrOk(a string) bool {
	var parts [5]string
	n := 0
	start := 0
	for i := 0; i <= len(a); i++ {
		end := i == len(a)
		if end || a[i] == '.' || a[i] == ':' {
			// three dots, then one colon, in that order
			if n >= 5 || (!end && a[i] == '.' && n >= 3) || (!end && a[i] == ':' && n != 3) || (end && n != 4) {
				return false
			}
			parts[n] = a[start:i]
			n++
			start = i + 1
		}
	}
	var v [5]uint64
	for i := 0; i < 5; i++ {
		x, ok := decimal(parts[i], 65535)
		if !ok {
			return false
		}
		v[i] = x
	}
	return 1 <= v[0] && v[0] < 224 && v[1] <= 255 && v[2] <= 255 && v[3] <= 255 &&
		1 <= v[4] && (v[4] < 32768 || 60999 < v[4])
}

// decimal is the value of s as a canonical decimal numeral (digits, at least one, no leading
// zero), at most max; false otherwise.
func decimal(s string, max uint64) (uint64, bool) {
	if len(s) == 0 || len(s) > 5 || (len(s) > 1 && s[0] == '0') {
		return 0, false
	}
	n := uint64(0)
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return 0, false
		}
		n = n*10 + uint64(s[i]-'0')
	}
	return n, n <= max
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
