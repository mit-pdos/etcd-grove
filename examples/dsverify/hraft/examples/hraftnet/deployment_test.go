package hraftnet

import (
	"fmt"
	"testing"
	"time"
)

// randomDeployment is a deployment of n servers and m clients (n + m <= testHosts) at random
// ports of the test hosts: server i on host i+1 (net/rpc and configuration ports distinct),
// client c on host n+c+1, every port 1024-32767 or 61000-65535 (outside Linux's ephemeral range).
func randomDeployment(n uint64, m uint64) Deployment {
	port := func() uint64 {
		if rnd(2) == 0 {
			return 1024 + rnd(32768-1024)
		}
		return 61000 + rnd(65536-61000)
	}
	host := func(k uint64) string { return fmt.Sprintf("10.77.%d.1", k) }
	var d Deployment
	for i := uint64(0); i < n; i++ {
		p := port()
		q := port()
		for q == p {
			q = port()
		}
		d.Servers = append(d.Servers, Member{RPC: fmt.Sprintf("%s:%d", host(i+1), p),
			Conf: fmt.Sprintf("%s:%d", host(i+1), q)})
	}
	for c := uint64(0); c < m; c++ {
		d.Clients = append(d.Clients, fmt.Sprintf("%s:%d", host(n+c+1), port()))
	}
	return d
}

// wideDeployment is a deployment of n servers and m clients whose addresses are distinct for any
// sizes the bounds allow: server i at 10.1.(i/250).(i%250+1), client c at 10.2.(c/250).(c%250+1), at
// random ports (as randomDeployment's).
func wideDeployment(n uint64, m uint64) Deployment {
	d := randomDeployment(0, 0)
	for i := uint64(0); i < n; i++ {
		h := fmt.Sprintf("10.1.%d.%d", i/250, i%250+1)
		d.Servers = append(d.Servers, Member{RPC: h + ":7700", Conf: h + ":7701"})
	}
	for c := uint64(0); c < m; c++ {
		d.Clients = append(d.Clients, fmt.Sprintf("10.2.%d.%d:%d", c/250, c%250+1, 1024+rnd(32768-1024)))
	}
	return d
}

// TestWellFormed: WellFormed accepts random deployments of every size within the bounds (1 to
// MaxServers servers, 1 to MaxClients clients) and ExampleDeployment, and refuses each kind of
// malformed one (a size out of the bounds, a repeated address, an invalid one).
func TestWellFormed(t *testing.T) {
	if !WellFormed(ExampleDeployment()) {
		t.Fatalf("ExampleDeployment is not well formed")
	}
	for k := 0; k < 500; k++ {
		n, m := 1+rnd(testHosts-runMaxClients), 1+rnd(runMaxClients)
		if d := randomDeployment(n, m); !WellFormed(d) {
			t.Fatalf("a random deployment is not well formed: %v", d)
		}
		if d := wideDeployment(1+rnd(MaxServers), 1+rnd(MaxClients)); !WellFormed(d) {
			t.Fatalf("a random deployment is not well formed: %v", d)
		}
	}
	for _, nm := range [][2]uint64{{1, 1}, {MaxServers, 1}, {1, MaxClients}, {MaxServers, MaxClients}} {
		if d := wideDeployment(nm[0], nm[1]); !WellFormed(d) {
			t.Errorf("%d servers, %d clients refused", nm[0], nm[1])
		}
	}
	for _, nm := range [][2]uint64{{0, 1}, {MaxServers + 1, 1}, {1, 0}, {1, MaxClients + 1}} {
		if d := wideDeployment(nm[0], nm[1]); WellFormed(d) {
			t.Errorf("%d servers, %d clients passed", nm[0], nm[1])
		}
	}
	d := randomDeployment(3, 2)
	bad := func(f func(*Deployment)) Deployment {
		b := Deployment{Servers: append([]Member(nil), d.Servers...), Clients: append([]string(nil), d.Clients...)}
		f(&b)
		return b
	}
	for name, b := range map[string]Deployment{
		"a server's two addresses the same": bad(func(b *Deployment) { b.Servers[1].Conf = b.Servers[1].RPC }),
		"two servers' addresses the same":   bad(func(b *Deployment) { b.Servers[2].RPC = b.Servers[0].Conf }),
		"a client's address a server's":     bad(func(b *Deployment) { b.Clients[1] = b.Servers[2].RPC }),
		"two clients' addresses the same":   bad(func(b *Deployment) { b.Clients[1] = b.Clients[0] }),
		"an ephemeral port":                 bad(func(b *Deployment) { b.Servers[0].RPC = "10.77.1.1:40000" }),
		"no port":                           bad(func(b *Deployment) { b.Clients[0] = "10.77.9.1" }),
		"a host name":                       bad(func(b *Deployment) { b.Servers[1].Conf = "localhost:7701" }),
		"a leading zero":                    bad(func(b *Deployment) { b.Clients[0] = "10.77.09.1:7700" }),
	} {
		if WellFormed(b) {
			t.Errorf("%s: passed (%v)", name, b)
		}
	}
}

// TestBadDeployment: on a malformed deployment, or an index that is no machine's, every program
// returns at once (the theorem's malformed deployments: each machine stops after its check).
func TestBadDeployment(t *testing.T) {
	good := randomDeployment(3, 2)
	malformed := Deployment{Servers: good.Servers, Clients: []string{good.Servers[0].RPC}}
	done := make(chan string, 8)
	run := func(name string, f func()) {
		go func() { f(); done <- name }()
	}
	run("Orch(malformed)", func() { Orch(malformed) })
	run("Server(malformed, 0)", func() { Server(malformed, 0) })
	run("Client(malformed, 0)", func() { Client(malformed, 0) })
	run("Server(good, 3)", func() { Server(good, 3) })
	run("Client(good, 2)", func() { Client(good, 2) })
	for k := 0; k < 5; k++ {
		select {
		case <-done:
		case <-time.After(5 * time.Second):
			t.Fatalf("a program did not return on a malformed deployment")
		}
	}
}
