package leasetiming

import (
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"syscall"
	"testing"
	"time"

	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// The fault test (etcd-grove#90 S4; issues/etcd-lease-revoke-stale-leader.md, etcd-io/etcd#22714):
// the workload against a cluster whose leader stalls. Each member is a process of its own (this
// test binary, re-run with memberEnv set), so that the test can stop one (SIGSTOP). In cycles, the
// test moves the leadership to member 0, waits, stops member 0 for faultPause (longer than the TTL,
// faultMaxTTL, so that every lease is expired on its clock when it resumes; the other two elect a
// leader meanwhile and keep renewing), and resumes it. The cache and writer machines are clients of
// members 1 and 2 only: they never talk to the stalled member.
//
// On etcd with the stale-leader window, the resumed member revokes leases the new leader renewed
// (those after the first maxPendingRevokes, 16, which it proposes as a follower: hence many cache
// machines, whose failed acquisitions leave leases to expire), and the workload panics: a cached
// read of a value a writer overwrote (porcupine, assertion 1) or the cache told its lease or
// ownership key is gone before its deadline (assertion 2). On a fixed etcd it passes. At the sizes
// below it has not yet failed on the pinned (unfixed) etcd: the window is narrow for this workload
// (notes/lease-timing.md, the 2026-12-06 cache entry).
//
// Slow (minutes) and nondeterministic: run with LT_FAULT=1.

// memberEnv names the environment variable that makes this test binary a member: its value is the
// member's server.Config, as JSON.
const memberEnv = "LT_MEMBER"

const (
	faultCaches  = 40
	faultWriters = 4
	faultMaxTTL  = 2
	faultPause   = 3 * time.Second
	faultSettle  = 4 * time.Second // after the leadership moves, before the stop; after the resume
	faultOps     = 200
)

func TestMain(m *testing.M) {
	if js := os.Getenv(memberEnv); js != "" {
		var c server.Config
		if err := json.Unmarshal([]byte(js), &c); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(2)
		}
		server.MainLogger(c, zap.NewNop())
		select {}
	}
	os.Exit(m.Run())
}

// startProcs starts a fresh cluster of k members, each a process of its own (killed when the test
// process dies), and returns the processes and the members' client endpoints.
func startProcs(t *testing.T, k int) ([]*exec.Cmd, []string) {
	var ps []*exec.Cmd
	var eps []string
	for _, c := range clusterConfigs(t, k) {
		js, err := json.Marshal(c)
		if err != nil {
			t.Fatal(err)
		}
		p := exec.Command(os.Args[0], "-test.run=^$")
		p.Env = append(os.Environ(), memberEnv+"="+string(js))
		p.SysProcAttr = &syscall.SysProcAttr{Pdeathsig: syscall.SIGKILL}
		if err := p.Start(); err != nil {
			t.Fatal(err)
		}
		ps = append(ps, p)
		eps = append(eps, c.Client)
	}
	t.Cleanup(func() {
		for _, p := range ps {
			p.Process.Signal(syscall.SIGCONT)
			p.Process.Kill()
			p.Wait()
		}
	})
	return ps, eps
}

// status is the member at ep's id and its leader's.
func status(ep string) (uint64, uint64, bool) {
	cli, err := etcdstart.NewClients([]string{ep}, zap.NewNop())
	if err != nil {
		return 0, 0, false
	}
	defer cli.Close()
	c, cancel := ctx()
	defer cancel()
	s, err := cli.Status(c, ep)
	if err != nil {
		return 0, 0, false
	}
	return s.Header.MemberId, s.Leader, true
}

// makeLeader moves the leadership to the member at eps[0], waiting for it.
func makeLeader(t *testing.T, eps []string) {
	for i := 0; i < 60; i++ {
		id0, lead, ok := status(eps[0])
		if ok && lead == id0 {
			return
		}
		for _, ep := range eps[1:] {
			id, l, ok := status(ep)
			if !ok || l != id {
				continue
			}
			cli, err := etcdstart.NewClients([]string{ep}, zap.NewNop())
			if err != nil {
				continue
			}
			c, cancel := ctx()
			_, err = cli.MoveLeader(c, id0)
			cancel()
			cli.Close()
			if err != nil {
				t.Logf("MoveLeader: %v", err)
			}
		}
		time.Sleep(500 * time.Millisecond)
	}
	t.Fatal("member 0 never became the leader")
}

func TestFaultStaleLeader(t *testing.T) {
	if os.Getenv("LT_FAULT") == "" {
		t.Skip("slow fault test: set LT_FAULT=1")
	}
	ps, eps := startProcs(t, testMembers)
	awaitLeader(t, eps)
	nodes := startNodes(t, eps[1:], faultCaches, faultWriters, faultMaxTTL)

	done := make(chan bool)
	go func() {
		h := RunPrefix(Prefix, nodes, faultCaches, faultOps, faultMaxTTL)
		t.Logf("history: %s", Tally(h, faultCaches))
		done <- true
	}()
	for cycle := 0; ; cycle++ {
		makeLeader(t, eps)
		select {
		case <-done:
			t.Logf("%d cycles; the workload found nothing", cycle)
			return
		case <-time.After(faultSettle):
		}
		t.Logf("cycle %d: SIGSTOP the leader (member 0) for %v", cycle, faultPause)
		if err := ps[0].Process.Signal(syscall.SIGSTOP); err != nil {
			t.Fatal(err)
		}
		time.Sleep(faultPause)
		if err := ps[0].Process.Signal(syscall.SIGCONT); err != nil {
			t.Fatal(err)
		}
		select {
		case <-done:
			t.Logf("%d cycles; the workload found nothing", cycle+1)
			return
		case <-time.After(faultSettle):
		}
	}
}
