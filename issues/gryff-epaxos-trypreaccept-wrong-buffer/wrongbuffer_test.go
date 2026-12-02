package gryff

// TestGWrongBuffer: TestGTryPreAccept's schedule (../gryff-epaxos-trypreaccept-crash/recovery_test.go)
// at N = 4: replica 0's PreAccept for a CAS reaches replica 1 only; replica 1 recovers it with
// replicas 2 and 3, which never heard of it, and sends TryPreAccepts. With the registration fixed
// (F1) and the scan fixed (F3), each TryPreAccept still carries replica 1's PreAccept buffer, all
// zeros since replica 1 never proposed: the receivers index its empty command and panic.
//
//	FIXES=F1,F3 RUN=TestGWrongBuffer ../gryff-epaxos-trypreaccept-crash/run.sh upstream GRYFF_CHECKOUT -v

import "testing"

func TestGWrongBuffer(t *testing.T) {
	c := newCluster(t, 4)
	c.propose(0, cas(1, 0, 7))
	c.settle(kind("PreAccept"), to(1))
	c.isolate(0)
	c.recover(1, 0, 0)
	c.settle(kind("Prepare"), toAny(2, 3))
	c.settle(kind("PrepareReply"), fromAny(2, 3))
	if k := c.count(kind("TryPreAccept")); k == 0 {
		t.Fatalf("no TryPreAccept sent:\n%s", c.summary())
	}
	c.settle(kind("TryPreAccept"))
	c.finish()
}
