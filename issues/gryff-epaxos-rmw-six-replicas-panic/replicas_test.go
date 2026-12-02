package main

// Gryff with its default read-modify-write handler (server -t -exec -dreply -proxy, -rmwHandler
// epaxos by default) and six replicas: the replica that coordinates the first read-modify-write
// panics (index out of range [5] with length 5): the handler's dependency arrays have DS = 5
// entries (epaxosrmwhandler.go:21), indexed by replica id up to N-1.
//
// Copy into upstream's GOPATH tree at src/lintest (matthelb/gryff@faea8bf) and run there:
//   GO111MODULE=off GOPATH=$PWD/../.. go test -run TestEPaxosRMWReplicas -count=1 -v .
// It builds bin/master and bin/server itself and runs them on loopback.

import (
	"clients"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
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

// cluster starts a master and n Gryff replicas (proxy mode, the default EPaxos RMW handler) on loopback.
func cluster(t *testing.T, master, server string, n int) (int, string, func()) {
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
		args := []string{"-t", "-exec", "-dreply", "-rmwHandler", "epaxos"}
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
	return mport, logDir, func() {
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

// casOnce runs one CAS through replica 0 of an n-replica cluster; it fails the test if a replica
// panicked or the CAS is not answered in 20s.
func casOnce(t *testing.T, n int) {
	master, server := buildBins(t)
	mport, logDir, stop := cluster(t, master, server, n)
	defer stop()
	c := clients.NewGryffClient(1, "127.0.0.1", mport, 0, "", false, false, proxy, false, true, false)
	done := make(chan bool)
	go func() { c.CompareAndSwap(1, 0, 1); close(done) }()
	answered := false
	select {
	case <-done:
		answered = true
	case <-time.After(20 * time.Second):
	}
	logs, _ := filepath.Glob(filepath.Join(logDir, "server-*.log"))
	for _, l := range logs {
		b, _ := os.ReadFile(l)
		if i := strings.Index(string(b), "panic: "); i >= 0 {
			line := strings.SplitN(string(b[i:]), "\n", 2)[0]
			t.Fatalf("%d replicas: a replica panicked on the first CAS (%s): %s", n, filepath.Base(l), line)
		}
	}
	if !answered {
		t.Fatalf("%d replicas: the CAS was not answered in 20s", n)
	}
	t.Logf("%d replicas: the CAS was answered", n)
}

func TestEPaxosRMWReplicas(t *testing.T) {
	for _, n := range []int{5, 6} {
		casOnce(t, n)
	}
}
