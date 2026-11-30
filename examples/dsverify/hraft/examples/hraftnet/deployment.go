package hraftnet

// The deployment, as every machine's program receives it (etcd/dist's pattern: notes/dsv-hraft.md,
// "The deployment"): one value, checked first by every program (WellFormed), which returns at
// once if the check fails. So the theorems quantify over every deployment, with no premise on it.

// Member is a server machine's two addresses: its net/rpc server's (raft's RPCs and the API) and
// its configuration listener's (awaitConf).
type Member struct {
	RPC  string
	Conf string
}

// Deployment is the kit's deployment: the server machines (Servers[i] is server i+1's: raft's
// server IDs are 1..len(Servers)) and the client machines' addresses (Clients[c] is client c's,
// for the orchestrator's calls). The orchestrator listens nowhere, so it has no address.
type Deployment struct {
	Servers []Member
	Clients []string
}

// The kit's bounds on a deployment's sizes, each for a reason of the code:
const (
	// MaxServers: configure sends the first configuration's size n0 (1..len(Servers)) in one
	// byte, and rserver's marker keeps it in one byte.
	MaxServers uint64 = 255
	// MaxClients: an element's top byte is its client (opID), and the list every read returns
	// stays within remote's frames and porcupine's bounds only for at most 8 clients (each at most
	// MaxOps appends of 8 bytes; notes/dsv-hraft.md, "Appends").
	MaxClients uint64 = 8
)

// Addrs is every address of d: the servers' net/rpc addresses, then their configuration
// addresses, then the client machines'.
func (d Deployment) Addrs() []string {
	var as []string
	for _, s := range d.Servers {
		as = append(as, s.RPC)
	}
	for _, s := range d.Servers {
		as = append(as, s.Conf)
	}
	for _, c := range d.Clients {
		as = append(as, c)
	}
	return as
}

// WellFormed says whether d is a deployment the kit runs: 1 to MaxServers servers, 1 to
// MaxClients clients, and every address (Addrs) valid (AddrOk) and distinct from the others.
func WellFormed(d Deployment) bool {
	n := uint64(len(d.Servers))
	m := uint64(len(d.Clients))
	if n < 1 || MaxServers < n || m < 1 || MaxClients < m {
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
// 1-223, the port 1-65535 outside Linux's ephemeral range. etcd/dist's deployment.AddrOk's code
// (itself kvnet.AddrOk's), copied with its decimal helper, so that its proof is reused.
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

// KitDeployment is the deployment the kit ran at before the deployment value (and the
// multi-process runs', examples/dsverify/hraftrobust's, and the tests'): six servers and five
// clients, machine k at 10.77.k.1 (examples/lib/robust's machine addresses), servers 1..6 on
// machines 1..6 (net/rpc at port 7700, the configuration at 7701), clients 0..4 on machines 7..11
// (port 7700).
func KitDeployment() Deployment {
	return Deployment{
		Servers: []Member{
			{RPC: "10.77.1.1:7700", Conf: "10.77.1.1:7701"},
			{RPC: "10.77.2.1:7700", Conf: "10.77.2.1:7701"},
			{RPC: "10.77.3.1:7700", Conf: "10.77.3.1:7701"},
			{RPC: "10.77.4.1:7700", Conf: "10.77.4.1:7701"},
			{RPC: "10.77.5.1:7700", Conf: "10.77.5.1:7701"},
			{RPC: "10.77.6.1:7700", Conf: "10.77.6.1:7701"},
		},
		Clients: []string{"10.77.7.1:7700", "10.77.8.1:7700", "10.77.9.1:7700", "10.77.10.1:7700",
			"10.77.11.1:7700"},
	}
}
