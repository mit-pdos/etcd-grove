package gryff

// The upstream issues of TryPreAccept (issues/gryff-epaxos-trypreaccept-*), each a schedule of the
// in-memory cluster (star_cluster_test.go) that ends in a crash or a violation on the copy.

import (
	"fmt"
	"testing"
)

// From issues/gryff-epaxos-trypreaccept-wrong-buffer:
// TestGWrongBuffer: TestGTryPreAccept's schedule (../gryff-epaxos-trypreaccept-crash/recovery_test.go)
// at N = 4: replica 0's PreAccept for a CAS reaches replica 1 only; replica 1 recovers it with
// replicas 2 and 3, which never heard of it, and sends TryPreAccepts. With the registration fixed
// (F1) and the scan fixed (F3), each TryPreAccept still carries replica 1's PreAccept buffer, all
// zeros since replica 1 never proposed: the receivers index its empty command and panic.
//
//	FIXES=F1,F3 RUN=TestGWrongBuffer ../gryff-epaxos-trypreaccept-crash/run.sh upstream GRYFF_CHECKOUT -v


func TestGWrongBuffer(t *testing.T) {
	c := newCluster(t, 4)
	c.propose(0, cas(1, 0, 7))
	c.settle(kind("PreAccept"), to(1))
	c.isolate(0)
	c.recover(1, 0, 0)
	c.settle(kind("Prepare"), toAny(2, 3))
	c.settle(kind("PrepareReply"), fromAny(2, 3))
	// gryff-star: no TryPreAccept any more; the recovery decides (here: Nop, l. 80, as |R| = 1 is
	// below |Q| - e)
	c.finish()
	if !committed(c.inst(1, 0, 0)) {
		t.Fatalf("the recovery did not decide 0.0:\n%s", c.summary())
	}
}

// From issues/gryff-epaxos-trypreaccept-base-refusal:
// TestGBaseRefusalSeed (a TryPreAccept refused for a newer base crashes the refusing replica): the schedule explorer's run N = 4, seed 1, replayed
// with the harness of ../gryff-epaxos-trypreaccept-crash (run.sh overlays this file too). It fails on
// matthelb/gryff@faea8bf with FIXES=F1,F2,F3 (fixes.py) and passes once the defect is fixed; with other
// fix sets the schedule may end otherwise.
//
//	FIXES=F1,F2,F3 RUN=TestGBaseRefusalSeed ../gryff-epaxos-trypreaccept-crash/run.sh upstream GRYFF_CHECKOUT -v


func TestGBaseRefusalSeed(t *testing.T) {
	old := testThrifty
	testThrifty = false
	defer func() { testThrifty = old }()
	c := explore(t, 4, 1, 300)
	c.check()
}

// From issues/gryff-epaxos-trypreaccept-nil-instance:
// TestGNilInstanceSeed (a TryPreAccept for an unknown instance crashes its receiver): the schedule explorer's run N = 5, seed 1, thrifty replicas, replayed
// with the harness of ../gryff-epaxos-trypreaccept-crash (run.sh overlays this file too). It fails on
// matthelb/gryff@faea8bf with FIXES=F1,F2,F3,F7,F9 (fixes.py) and passes once the defect is fixed; with other
// fix sets the schedule may end otherwise.
//
//	FIXES=F1,F2,F3,F7,F9 RUN=TestGNilInstanceSeed ../gryff-epaxos-trypreaccept-crash/run.sh upstream GRYFF_CHECKOUT -v


func TestGNilInstanceSeed(t *testing.T) {
	old := testThrifty
	testThrifty = true
	defer func() { testThrifty = old }()
	c := explore(t, 5, 1, 300)
	c.check()
}

// From issues/gryff-epaxos-trypreaccept-stale-attributes:
// TestGStaleAttributesSeed (a TryPreAccept carrying the recovering replica's empty copy crashes its receivers): the schedule explorer's run N = 5, seed 5, replayed
// with the harness of ../gryff-epaxos-trypreaccept-crash (run.sh overlays this file too). It fails on
// matthelb/gryff@faea8bf with FIXES=F1,F2,F3,F7,F9 (fixes.py) and passes once the defect is fixed; with other
// fix sets the schedule may end otherwise.
//
//	FIXES=F1,F2,F3,F7,F9 RUN=TestGStaleAttributesSeed ../gryff-epaxos-trypreaccept-crash/run.sh upstream GRYFF_CHECKOUT -v


func TestGStaleAttributesSeed(t *testing.T) {
	old := testThrifty
	testThrifty = false
	defer func() { testThrifty = old }()
	c := explore(t, 5, 5, 300)
	c.check()
}

// From issues/gryff-epaxos-trypreaccept-scan-below-row:
// TestGTryPreAcceptAfterDependency: as TestGTryPreAccept, but the recovered CAS depends on an
// earlier committed CAS on the same key (of replica 2) that the recovering replica has not
// executed yet: its conflict scan starts below the row's first instance.
func TestGTryPreAcceptAfterDependency(t *testing.T) {
	for _, n := range []int{4, 5} {
		t.Run(fmt.Sprintf("N=%d", n), func(t *testing.T) {
			c := newCluster(t, n)
			c.propose(2, cas(1, 0, 6))
			c.settle()
			c.propose(0, cas(1, 6, 7))
			c.settle(kind("PreAccept"), to(1))
			c.isolate(0)
			c.recover(1, 0, 0)
			c.settle(kind("Prepare"), toAny(2, 3))
			c.settle(kind("PrepareReply"), fromAny(2, 3))
			c.finish()
		})
	}
}
