package rabianet

import "github.com/mit-pdos/etcd-grove/examples/lib/scw"

// The deployment, as every machine's program receives it (vsrnet's and hraftnet's pattern): one
// value, checked first by every program (WellFormed), which returns at once if the check fails.
// So the theorem quantifies over every deployment, with no premise on it.

// ServerAddrs is a server machine's three addresses: its Rabia proxy's (where clients connect:
// tcp.ProxyTcpInit), its network layer's (Conf.Peers: where the servers connect to one another,
// tcp.NetTCPInit) and its configuration listener's (awaitConf).
type ServerAddrs struct {
	Proxy string
	Net   string
	Conf  string
}

// ClientAddrs is a client machine's two addresses: the one it serves the orchestrator's calls at
// (remote.ServeClient) and its configuration listener's (awaitConf). (Its Rabia client endpoint
// only dials a proxy, so it has no address of its own.)
type ClientAddrs struct {
	Serve string
	Conf  string
}

// Deployment is the system's deployment: the server machines (Servers[i] runs Rabia server i,
// whose network address is Conf.Peers[i]) and the client machines (Clients[c] is client c's, Rabia
// client id c, connected to the proxy of server c mod len(Servers)). The orchestrator listens
// nowhere, so it has no address.
type Deployment struct {
	Servers []ServerAddrs
	Clients []ClientAddrs
}

// The bounds on a deployment's sizes, both the code's:
const (
	// MaxServers: the configuration carries its number of servers N (len(Servers)) in one byte
	// (Conf.encode).
	MaxServers uint64 = 255
	// MaxClients: each proxy numbers the batches it proposes with one uint32 for all its clients
	// (ConsensusObj's ProSeq), and a batch holds at least one request. A client makes at most 16
	// requests (K = 8 operations, a get retried up to remote.ReadTries = 3 times; the proof counts
	// 24 per client, 3 attempts for each of the 8), so a proxy (of one server, N = 1) gets up to
	// 24 * len(Clients) requests, which must stay within 2^32 (two batches with one ProSeq would
	// be taken for one): 24 * 2^27 < 2^32. This is also below the proxy's
	// WaitGroup bound (tcp.ProxyTCP's Wg: two routines per client, in Go's int32 counter: 2^30
	// clients overflow it) and Rabia's uint32 client ids (message.Command's CliId: 2^32).
	MaxClients uint64 = 1 << 27
)

// Addrs is every address of d: the servers' proxy addresses, then their network addresses, then
// their configuration addresses, then the clients' serve addresses, then their configuration
// addresses.
func (d Deployment) Addrs() []string {
	var as []string
	for _, s := range d.Servers {
		as = append(as, s.Proxy)
	}
	for _, s := range d.Servers {
		as = append(as, s.Net)
	}
	for _, s := range d.Servers {
		as = append(as, s.Conf)
	}
	for _, c := range d.Clients {
		as = append(as, c.Serve)
	}
	for _, c := range d.Clients {
		as = append(as, c.Conf)
	}
	return as
}

// WellFormed says whether d is a deployment the system runs: 1 to MaxServers servers, 1 to
// MaxClients clients, every address (Addrs) valid (AddrOk) and distinct from the others.
func WellFormed(d Deployment) bool {
	n := uint64(len(d.Servers))
	m := uint64(len(d.Clients))
	if n < 1 || MaxServers < n || m < 1 || MaxClients < m {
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

// ExampleDeployment is the deployment the system ran at before the deployment value: five
// servers and six clients, every address on 127.0.0.1 (the servers' proxy addresses 7601..7605,
// network addresses 7611..7615 and configuration addresses 7621..7625; the clients' serve
// addresses 7631..7636 and configuration addresses 7641..7646), as the old ProxyAddrs(),
// NetAddrs(), ServerConfAddrs(), ClientAddrs() and ClientConfAddrs() had them.
func ExampleDeployment() Deployment {
	var d Deployment
	for i := uint64(0); i < 5; i++ {
		d.Servers = append(d.Servers, ServerAddrs{Proxy: "127.0.0.1:" + digits(7601+i),
			Net: "127.0.0.1:" + digits(7611+i), Conf: "127.0.0.1:" + digits(7621+i)})
	}
	for c := uint64(0); c < 6; c++ {
		d.Clients = append(d.Clients, ClientAddrs{Serve: "127.0.0.1:" + digits(7631+c),
			Conf: "127.0.0.1:" + digits(7641+c)})
	}
	return d
}
