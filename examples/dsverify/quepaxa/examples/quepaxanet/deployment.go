package quepaxanet

import "strings"

// The deployment, as every machine's program receives it (vr's and hraftnet's pattern): one value,
// checked first by every program (WellFormed), which returns at once if the check fails. So the
// theorem quantifies over every deployment, with no premise on it.

// ServerAddrs is a server machine's three addresses: its replica's proxy's (where the clients
// connect; QuePaxa's configuration gives the replica's IP and PROXYPORT from it), its recorder's
// (where every replica's proposers dial it over gRPC; RECORDERPORT, on the proxy's IP: QuePaxa's
// configuration has one IP per replica), and its configuration listener's (awaitConf). The proxy
// and the recorder listen at the wildcard "0.0.0.0:<port>" (proxy.go:205, recorder.go:69, QuePaxa's
// own code), not at these addresses.
type ServerAddrs struct {
	Proxy    string
	Recorder string
	Conf     string
}

// ClientAddrs is a client machine's three addresses: its QuePaxa client's (where it listens for the
// proxies' connections back; QuePaxa's configuration gives the client's IP and CLIENTPORT from
// it), its configuration listener's (awaitConf), and the one it serves the orchestrator's calls at
// (remote.ServeClient).
type ClientAddrs struct {
	Client string
	Conf   string
	Serve  string
}

// Deployment is the system's deployment: the server machines (Servers[i] runs QuePaxa replica
// i+1) and the client machines (Clients[c] is client c's, QuePaxa client ClientName+c). The
// orchestrator listens nowhere, so it has no address.
type Deployment struct {
	Servers []ServerAddrs
	Clients []ClientAddrs
}

// The bounds on a deployment's sizes:
const (
	// MinServers: with 1 or 2 replicas, QuePaxa's replica panics. In leader mode 2 a proxy
	// proposes, at each epoch's first slot, the epoch's leader summary "Epoch<r1>,...,<rN>"
	// (proxymabhandler.go:233-238) as a batch, and executes every decided batch as key-value
	// commands (proxysmrhandler.go:97, executeClientBatches); the resident store slices a command's
	// key, cmd[1:1+KeyLen] (kvStore.go:107), out of range on a summary shorter than 1+KeyLen = 9
	// bytes: "Epoch1" or "Epoch1,2" (found by TestDeployment; with 3 or more replicas the summary
	// has at least 10 bytes and executes as a read of a key nobody writes, answered to nobody).
	MinServers uint64 = 3
	// MaxServers: the configuration carries its number of replicas N (len(Servers)) in one byte
	// (Conf.encode).
	MaxServers uint64 = 255
	// MaxSlots bounds the replicas' log: a proxy keeps a timer per slot in a slice of 1000000
	// (proxy.go:164, "assumes that number of instances do not exceed 1000000"), indexed by the
	// slot it proposes for. The proof bounds every slot by the workload, one ticket per replica
	// and request: len(Servers) * len(Clients) * K (Ghost.lean's tickets). So a deployment has
	// len(Servers) * len(Clients) * K below MaxSlots, which also keeps every client's name
	// (ClientName + c, at most 21 + 49998) within the two bytes of QuePaxa's handshake.
	MaxSlots uint64 = 1000000
)

// host is the host of the address addr ("host:port").
func host(addr string) string {
	return strings.Split(addr, ":")[0]
}

// port is the port of the address addr ("host:port"), its decimal digits read one by one.
func port(addr string) uint64 {
	p := strings.Split(addr, ":")[1]
	n := uint64(0)
	for i := 0; i < len(p); i++ {
		n = n*10 + uint64(p[i]-'0')
	}
	return n
}

// Addrs is every address of d: each server's proxy, recorder and configuration addresses, then
// each client's QuePaxa, configuration and serve addresses.
func (d Deployment) Addrs() []string {
	var as []string
	for _, s := range d.Servers {
		as = append(as, s.Proxy)
		as = append(as, s.Recorder)
		as = append(as, s.Conf)
	}
	for _, c := range d.Clients {
		as = append(as, c.Client)
		as = append(as, c.Conf)
		as = append(as, c.Serve)
	}
	return as
}

// WellFormed says whether d is a deployment the system runs: MinServers to MaxServers servers, at least
// one client, len(Servers) * len(Clients) * K below MaxSlots; every address (Addrs) valid (AddrOk)
// and distinct from the others; each server's recorder on its proxy's host; and the port of each
// server's proxy and recorder the port of no other address (they listen there on every local
// address: in the net extension, a wildcard listener takes every valid address with its port,
// D21; on one Linux host, a wildcard and another address at one port cannot both listen).
func WellFormed(d Deployment) bool {
	n := uint64(len(d.Servers))
	m := uint64(len(d.Clients))
	// n*K*m < MaxSlots, in a form that cannot wrap: m <= (MaxSlots-1)/(n*K)
	if n < MinServers || MaxServers < n || m < 1 || (MaxSlots-1)/(n*K) < m {
		return false
	}
	all := d.Addrs()
	seen := make(map[string]bool)
	for _, a := range all {
		if !AddrOk(a) || seen[a] {
			return false
		}
		seen[a] = true
	}
	for _, s := range d.Servers {
		if host(s.Recorder) != host(s.Proxy) || !portAlone(all, s.Proxy) || !portAlone(all, s.Recorder) {
			return false
		}
	}
	return true
}

// portAlone says whether no address of as but w has w's port (as's addresses valid).
// (swiftnet's, copied.)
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
// (On such a string grpc's Dial resolves the target through passthrough to itself, and QuePaxa's
// IP + ":" + port gives the string back.)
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
// servers and six clients, every address on 127.0.0.1 (proxies 7607..7611, recorders 7627..7631,
// the servers' configuration addresses 7647..7651; the clients' QuePaxa addresses 7601..7606,
// configuration addresses 7641..7646 and serve addresses 7661..7666), as the old Addrs(),
// RecAddrs(), CfgAddrs() and ClientAddrs() had them, less the orchestrator's and the client
// machines' unused ones.
func ExampleDeployment() Deployment {
	var d Deployment
	for i := uint64(0); i < 5; i++ {
		d.Servers = append(d.Servers, ServerAddrs{Proxy: "127.0.0.1:" + digits(7607+i),
			Recorder: "127.0.0.1:" + digits(7627+i), Conf: "127.0.0.1:" + digits(7647+i)})
	}
	for c := uint64(0); c < 6; c++ {
		d.Clients = append(d.Clients, ClientAddrs{Client: "127.0.0.1:" + digits(7601+c),
			Conf: "127.0.0.1:" + digits(7641+c), Serve: "127.0.0.1:" + digits(7661+c)})
	}
	return d
}
