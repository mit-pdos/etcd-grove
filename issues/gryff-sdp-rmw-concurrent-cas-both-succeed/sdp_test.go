package main

// Gryff with the SDP read-modify-write handler (server -t -exec -dreply -proxy -rmwHandler sdp, the
// documented flags; RMWs are coordinated by the replica a client sends them to) is not linearizable:
// two compare-and-swaps from the same value, sent at the same time through two replicas, can both
// succeed.
//
// TestSDPConcurrentCAS: 3 replicas (the issue).
// TestSDPBallotCollision17, TestSDPControl16: the same race with 17 and 16 replicas, where replica
// 0's second ballot and replica 16's first are the same number ((1<<4)|0 == (0<<4)|16,
// sdprmwhandler.go nextBallot; nonissues/gryff-ballot-replica-id-four-bits.md).
//
// Copy into upstream's GOPATH tree at src/lintest (matthelb/gryff@faea8bf) and run there:
//   GO111MODULE=off GOPATH=$PWD/../.. go test -run TestSDPConcurrentCAS -count=1 -v .
// It builds bin/master and bin/server itself and runs them on loopback.

import (
	"clients"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"sync"
	"testing"
	"time"
)

// the replicas run in proxy mode (server -proxy; the client sends every operation to one replica)
const proxy = true

func buildBins(t *testing.T) (string, string) {
	gopath, _ := filepath.Abs("../..")
	bin := t.TempDir()
	cmd := exec.Command("go", "install", "master", "server")
	cmd.Env = append(os.Environ(), "GO111MODULE=off", "GOPATH="+gopath, "GOBIN="+bin)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("build: %v\n%s", err, out)
	}
	return filepath.Join(bin, "master"), filepath.Join(bin, "server")
}

// cluster starts a master and n Gryff replicas (proxy mode, SDP RMW handler) on loopback.
func cluster(t *testing.T, master, server string, n int) (int, func()) {
	base := 20000 + rand.Intn(9000)
	mport := base
	logDir := os.Getenv("GRYFF_LOGDIR")
	if logDir == "" {
		logDir = t.TempDir()
	} else {
		logDir, _ = os.MkdirTemp(logDir, "run")
		t.Logf("logs in %s", logDir)
	}
	var procs []*exec.Cmd
	start := func(name string, args ...string) {
		f, err := os.Create(filepath.Join(logDir, fmt.Sprintf("%s-%d.log", filepath.Base(name), len(procs))))
		if err != nil {
			t.Fatal(err)
		}
		c := exec.Command(name, args...)
		c.Stdout, c.Stderr = f, f
		// server.go's signal.Notify(interrupt) catches every signal and exits: without this, the
		// runtime's preemption signal (SIGURG, Go >= 1.14) stops a replica at random
		c.Env = append(os.Environ(), "GODEBUG=asyncpreemptoff=1")
		if err := c.Start(); err != nil {
			t.Fatal(err)
		}
		procs = append(procs, c)
	}
	start(master, "-N", fmt.Sprint(n), "-port", fmt.Sprint(mport))
	time.Sleep(500 * time.Millisecond)
	for i := 0; i < n; i++ {
		p := base + 1 + i
		args := []string{"-t", "-exec", "-dreply", "-rmwHandler", "sdp"}
		if proxy {
			args = append(args, "-proxy")
		}
		if os.Getenv("GRYFF_DEBUG") != "" {
			args = append(args, "-debug")
		}
		start(server, append(args, "-addr", "127.0.0.1",
			"-port", fmt.Sprint(p), "-rpcport", fmt.Sprint(p+1000),
			"-maddr", "127.0.0.1", "-mport", fmt.Sprint(mport))...)
		time.Sleep(100 * time.Millisecond)
	}
	time.Sleep(3 * time.Second)
	return mport, func() {
		for _, c := range procs {
			c.Process.Kill()
			c.Wait()
		}
	}
}

// within runs f, failing the test if it does not return in 20s (so the cluster is stopped).
func within(t *testing.T, what string, f func()) {
	done := make(chan bool)
	go func() { f(); close(done) }()
	select {
	case <-done:
	case <-time.After(20 * time.Second):
		t.Fatalf("%s: no answer in 20s", what)
	}
}

// casRace: replica a coordinates one warm-up RMW (so its next ballot is (1<<4)|a, replica b's
// first is (0<<4)|b); then, for rounds fresh keys k, client 1 writes 5 to k, and client 1 via
// replica a and client 2 via replica b run CAS(k,5,1) and CAS(k,5,2) at once. Neither coordinator
// is ever preempted by the other (their ballots are equal), so each round's ballots stay equal
// ((r+1)<<4|a and (r<<4)|b). It returns the first round where both CASes saw 5 (-1 if none).
func casRace(t *testing.T, n, a, b, rounds int) int {
	master, server := buildBins(t)
	mport, stop := cluster(t, master, server, n)
	defer stop()
	ca := clients.NewGryffClient(1, "127.0.0.1", mport, a, "", false, false, proxy, false, true, false)
	cb := clients.NewGryffClient(2, "127.0.0.1", mport, b, "", false, false, proxy, false, true, false)
	within(t, "warm-up CAS", func() { ca.CompareAndSwap(1000, 0, 1) })
	for r := 0; r < rounds; r++ {
		k := int64(1 + r)
		var v int64
		within(t, "write", func() { ca.Write(k, 5) })
		within(t, "read", func() { _, v = cb.Read(k) })
		if v != 5 {
			t.Fatalf("round %d: read after the write saw %d, not 5", r, v)
		}
		var wg sync.WaitGroup
		var oa, ob int64
		start := make(chan bool)
		wg.Add(2)
		go func() { defer wg.Done(); <-start; _, oa = ca.CompareAndSwap(k, 5, 1) }()
		go func() { defer wg.Done(); <-start; _, ob = cb.CompareAndSwap(k, 5, 2) }()
		close(start)
		within(t, "CASes", wg.Wait)
		var ra, rb int64
		within(t, "reads", func() { _, ra = ca.Read(k); _, rb = cb.Read(k) })
		if oa == 5 && ob == 5 {
			t.Logf("round %d, %d replicas: CAS(k,5,1) via replica %d and CAS(k,5,2) via replica %d both saw 5 (both succeeded); reads then see %d and %d",
				r, n, a, b, ra, rb)
			return r
		}
	}
	return -1
}

func TestSDPConcurrentCAS(t *testing.T) {
	if r := casRace(t, 3, 0, 1, 1000); r >= 0 {
		t.Fatalf("not linearizable: with 3 replicas, CAS(k,5,1) and CAS(k,5,2) both succeeded (round %d)", r)
	}
}

func TestSDPBallotCollision17(t *testing.T) {
	if r := casRace(t, 17, 0, 16, 200); r >= 0 {
		t.Fatalf("not linearizable: with 17 replicas, CAS(k,5,1) and CAS(k,5,2) both succeeded (round %d)", r)
	}
}

func TestSDPControl16(t *testing.T) {
	if r := casRace(t, 16, 0, 15, 200); r >= 0 {
		t.Fatalf("not linearizable: with 16 replicas, CAS(k,5,1) and CAS(k,5,2) both succeeded (round %d)", r)
	}
}
