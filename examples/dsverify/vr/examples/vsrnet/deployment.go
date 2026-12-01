package vsrnet

import "github.com/tangledbytes/go-vsr/pkg/ipv4port"

// The deployment, as every machine's program receives it (hraftnet's and etcd/dist's pattern):
// one value, checked first by every program (WellFormed), which returns at once if the check
// fails. So the theorem quantifies over every deployment, with no premise on it.

// ServerAddrs is a server machine's two addresses: its go-vsr replica's (where its network.TCP
// listens, and the address the other replicas and the clients send it) and its configuration
// listener's (awaitConf).
type ServerAddrs struct {
	VSR  string
	Conf string
}

// ClientAddrs is a client machine's three addresses: the one it serves the orchestrator's calls at
// (remote.ServeClient), its configuration listener's (awaitConf), and its go-vsr client's own
// (network.NewTCP needs one: go-vsr's client parses it and never listens there, since the
// replicas answer it on the connections it dialed).
type ClientAddrs struct {
	Serve string
	Conf  string
	VSR   string
}

// Deployment is the system's deployment: the server machines (Servers[i] runs replica i) and the
// client machines (Clients[c] is client c's, go-vsr client ID c+1). The orchestrator listens
// nowhere, so it has no address.
type Deployment struct {
	Servers []ServerAddrs
	Clients []ClientAddrs
}

// The bounds on a deployment's sizes:
const (
	// MaxServers: the configuration carries its number of replicas N (len(Servers)) in one byte
	// (Conf.encode).
	MaxServers uint64 = 255
	// MaxClients: a bound of the proof, not of the code (which has none below 2^63): a view's log
	// holds at most MaxClients * 2^28 entries (each client's requests are numbered below 2^28),
	// and every message line, which may carry a whole log, must stay below 2^60 bytes (the
	// decoder's buffer arithmetic): 2^13 * 2^28 entries of at most 2^18 + 101 bytes each are
	// about 2^59 + 2^48 bytes (notes/vr-plain-plan.md, "Bounds").
	MaxClients uint64 = 1 << 13
)

// Addrs is every address of d: the servers' go-vsr addresses, then their configuration
// addresses, then the clients' serve, configuration and go-vsr addresses.
func (d Deployment) Addrs() []string {
	var as []string
	for _, s := range d.Servers {
		as = append(as, s.VSR)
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
	for _, c := range d.Clients {
		as = append(as, c.VSR)
	}
	return as
}

// WellFormed says whether d is a deployment the system runs: 1 to MaxServers servers, 1 to
// MaxClients clients, every address (Addrs) valid (AddrOk) and distinct from the others, and the
// go-vsr addresses ones go-vsr takes as they are, the servers' in its member order (VsrOk).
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
	return VsrOk(d)
}

// parsesBack says whether go-vsr's parse of a (ipv4port's FromHostPort) succeeds and gives a back
// (its String()), and returns the parse: what go-vsr's network.TCP keys its connections by and
// listens at. (On an AddrOk address it always does; checked here, so that the proof need not show
// that go-vsr's parser and AddrOk agree.)
func parsesBack(a string) (ipv4port.IPv4Port, bool) {
	var p ipv4port.IPv4Port
	if err := p.FromHostPort(a); err != nil {
		return p, false
	}
	return p, p.String() == a
}

// VsrOk says whether every go-vsr address of d (the clients' and the servers') parses back
// (parsesBack), and the servers' are strictly increasing in go-vsr's order (ipv4port's Less: by
// port on the same IP, else by the IPs' first two bytes), every pair of them: then go-vsr's
// replicas and clients, which sort the members they are given (sort.Sort(ipv4port.ByLess)), keep
// them in d's order, so that replica i's own address is the i-th member, and the order sorted is
// a strict order on them (what sort.Sort's spec needs: ipv4port's Less is not a strict weak order
// on all addresses, as on 10.77.1.1 and 10.77.2.1, which it does not order, with 10.77.1.1:2
// after 10.77.1.1:1).
func VsrOk(d Deployment) bool {
	for _, c := range d.Clients {
		if _, ok := parsesBack(c.VSR); !ok {
			return false
		}
	}
	ps := make([]ipv4port.IPv4Port, len(d.Servers))
	for i := 0; i < len(d.Servers); i++ {
		p, ok := parsesBack(d.Servers[i].VSR)
		if !ok {
			return false
		}
		ps[i] = p
	}
	for i := 0; i < len(ps); i++ {
		for j := i + 1; j < len(ps); j++ {
			if !ps[i].Less(ps[j]) {
				return false
			}
		}
	}
	return true
}

// AddrOk is the net extension's addrOk (Lean: Net.addrOk): a canonical a.b.c.d:p, the first octet
// 1-223, the port 1-65535 outside Linux's ephemeral range. hraftnet's AddrOk's code (itself
// etcd/dist's deployment.AddrOk's), copied with its decimal helper, so that its proof is reused.
// (On such a string go-vsr's FromHostPort succeeds and its String() is the string itself.)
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

// ExampleDeployment is the deployment the system ran at before the deployment value: five
// servers and six clients, every address on 127.0.0.1 (go-vsr addresses 7506..7511 for the
// servers, 7500..7505 for the clients; configuration addresses 7520..7530; the clients' serve
// addresses 7541..7546), as the old Addrs(), CfgAddrs() and ClientAddrs() had them, less the
// orchestrator's unused ones.
func ExampleDeployment() Deployment {
	var d Deployment
	for i := 0; i < 5; i++ {
		d.Servers = append(d.Servers, ServerAddrs{VSR: "127.0.0.1:" + digits(uint64(7507+i)),
			Conf: "127.0.0.1:" + digits(uint64(7527+i))})
	}
	for c := 0; c < 6; c++ {
		d.Clients = append(d.Clients, ClientAddrs{Serve: "127.0.0.1:" + digits(uint64(7541+c)),
			Conf: "127.0.0.1:" + digits(uint64(7521+c)), VSR: "127.0.0.1:" + digits(uint64(7501+c))})
	}
	return d
}
