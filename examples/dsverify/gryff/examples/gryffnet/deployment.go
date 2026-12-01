package gryffnet

// The deployment, as every machine's program receives it (vsrnet's, hraftnet's and etcd/dist's
// pattern): one value, checked first by every program (WellFormed), which returns at once if the
// check fails. So the theorem quantifies over every deployment, with no premise on it.

// Deployment is the system's deployment: the master's machine's address (Gryff's master listens at
// its port on every local address, masterlib.NewMaster's Listen(":port"); the replicas register
// with it there, rpc.DialHTTP(d.Master)), the replicas' machines' addresses (Replicas[i] runs a
// replica: it registers this address with the master, which hands the list to every replica; it
// listens at its port on every local address for its peers and its clients, genericsmr's
// waitForPeerConnections, and at RPCAddr(Replicas[i])'s port for net/rpc, where the master dials
// it; the replicas' Gryff ids are the master's registration order), and the client machines'
// addresses, where each serves the orchestrator's calls (Clients[c] is client c's; it sends its
// operations to replica c mod len(Replicas)). The orchestrator listens nowhere, so it has no
// address.
type Deployment struct {
	Master   string
	Replicas []string
	Clients  []string
}

// The bounds on a deployment's sizes:
const (
	// NReplicas: the number of replicas, a bound of the proof, not of the code: Gryff, the master
	// and the driver run any number of replicas (quorums N/2+1, the master waits for len(Replicas)
	// registrations), but the proof of the replicas (its protocol model, unit by unit, and the
	// handlers' proofs) is for three (notes/gryff-plain-plan.md, §1 and Q1).
	NReplicas uint64 = 3
	// MaxClients: a bound of the proof (notes/gryff-plain-plan.md, §1 and Q2): the proof bounds
	// the requests of a run (K per client) by a budget below the replicas' instance rows (2^21
	// slots, epaxosrmwhandler.go) and keeps every tag's timestamp, at most three times the budget,
	// an int32. The code's own bounds are wider: Gryff client ids are int32s (c + nc*g, g < K),
	// which gryffcommon.ShiftInts sign-extends, so they must stay below 2^31 (nc*K <= 2^31).
	MaxClients uint64 = 1 << 18
)

// RPCOff is a replica's net/rpc port's offset above its port: the master dials replica (ip, port)'s
// net/rpc server at ip:(port+1000) (masterlib.Run's fmt.Sprintf("%s:%d", addr, port+1000)), where
// serverlib.Serve(port+1000) listens.
const RPCOff uint64 = 1000

// host is addr's host part (addr is "host:port").
func host(addr string) string {
	for i := len(addr) - 1; i >= 0; i-- {
		if addr[i] == ':' {
			return addr[:i]
		}
	}
	return addr
}

// port is addr's port (addr is "host:port" with a canonical decimal port; 0 otherwise).
func port(addr string) uint64 {
	for i := len(addr) - 1; i >= 0; i-- {
		if addr[i] == ':' {
			p, _ := decimal(addr[i+1:], 65535)
			return p
		}
	}
	return 0
}

// itoa is n in decimal.
func itoa(n uint64) []byte {
	if n == 0 {
		return []byte{'0'}
	}
	var b []byte
	for n > 0 {
		b = append([]byte{byte('0' + n%10)}, b...)
		n /= 10
	}
	return b
}

// RPCAddr is the net/rpc address of the replica at addr: its host, its port RPCOff above (as the
// master forms it).
func RPCAddr(addr string) string {
	return host(addr) + ":" + string(itoa(port(addr)+RPCOff))
}

// Addrs is every address d gives: the master's, the replicas', the clients'.
func (d Deployment) Addrs() []string {
	as := []string{d.Master}
	for _, a := range d.Replicas {
		as = append(as, a)
	}
	for _, a := range d.Clients {
		as = append(as, a)
	}
	return as
}

// WellFormed says whether d is a deployment the system runs: NReplicas replicas, 1 to MaxClients
// clients; every address (Addrs, and every replica's RPCAddr) valid (AddrOk) and distinct from the
// others; and the port of every address a server listens at on every local address (the master's,
// each replica's and each replica's RPCAddr) the port of no other address (a listener at ":p"
// takes every connection to port p on its machine, and, in the net extension, every valid address
// with port p).
func WellFormed(d Deployment) bool {
	n := uint64(len(d.Replicas))
	m := uint64(len(d.Clients))
	if n != NReplicas || m < 1 || MaxClients < m {
		return false
	}
	all := d.Addrs()
	wild := []string{d.Master}
	for _, a := range d.Replicas {
		if !AddrOk(a) {
			return false
		}
		all = append(all, RPCAddr(a))
		wild = append(wild, a, RPCAddr(a))
	}
	seen := make(map[string]bool)
	for _, a := range all {
		if !AddrOk(a) || seen[a] {
			return false
		}
		seen[a] = true
	}
	for _, w := range wild {
		if !portAlone(all, w) {
			return false
		}
	}
	return true
}

// portAlone says whether no address of as but w has w's port (as's addresses valid).
func portAlone(as []string, w string) bool {
	for _, a := range as {
		if a != w && port(a) == port(w) {
			return false
		}
	}
	return true
}

// AddrOk is the net extension's addrOk (Lean: Net.addrOk): a canonical a.b.c.d:p, the first octet
// 1-223, the port 1-65535 outside Linux's ephemeral range. hraftnet's AddrOk's code (itself
// etcd/dist's deployment.AddrOk's), copied with its decimal helper, so that its proof is reused.
// (On such a string the master's fmt.Sprintf("%s:%d", host, port) gives the string itself back,
// and strings.Split(a, ":") its host and port.)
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

// ExampleDeployment is the deployment the system ran at before the deployment value: the master at
// 127.0.0.1:7501, three replicas at 127.0.0.1:7502..7504 (net/rpc 8502..8504), six clients serving
// at 127.0.0.1:7511..7516, as the old ServerAddrs() and ClientAddrs() had them.
func ExampleDeployment() Deployment {
	d := Deployment{Master: "127.0.0.1:7501"}
	for i := uint64(0); i < NReplicas; i++ {
		d.Replicas = append(d.Replicas, "127.0.0.1:"+string(itoa(7502+i)))
	}
	for c := uint64(0); c < 6; c++ {
		d.Clients = append(d.Clients, "127.0.0.1:"+string(itoa(7511+c)))
	}
	return d
}
