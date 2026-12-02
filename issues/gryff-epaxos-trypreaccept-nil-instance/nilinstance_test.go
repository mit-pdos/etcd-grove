package gryff

// TestGNilInstanceSeed (a TryPreAccept for an unknown instance crashes its receiver): the schedule explorer's run N = 5, seed 1, thrifty replicas, replayed
// with the harness of ../gryff-epaxos-trypreaccept-crash (run.sh overlays this file too). It fails on
// matthelb/gryff@faea8bf with FIXES=F1,F2,F3,F7,F9 (fixes.py) and passes once the defect is fixed; with other
// fix sets the schedule may end otherwise.
//
//	FIXES=F1,F2,F3,F7,F9 RUN=TestGNilInstanceSeed ../gryff-epaxos-trypreaccept-crash/run.sh upstream GRYFF_CHECKOUT -v

import "testing"

func TestGNilInstanceSeed(t *testing.T) {
	old := testThrifty
	testThrifty = true
	defer func() { testThrifty = old }()
	c := explore(t, 5, 1, 300)
	c.check()
}
