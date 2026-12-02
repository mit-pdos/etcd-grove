package gryff

// TestGBaseRefusalSeed (a TryPreAccept refused for a newer base crashes the refusing replica): the schedule explorer's run N = 4, seed 1, replayed
// with the harness of ../gryff-epaxos-trypreaccept-crash (run.sh overlays this file too). It fails on
// matthelb/gryff@faea8bf with FIXES=F1,F2,F3 (fixes.py) and passes once the defect is fixed; with other
// fix sets the schedule may end otherwise.
//
//	FIXES=F1,F2,F3 RUN=TestGBaseRefusalSeed ../gryff-epaxos-trypreaccept-crash/run.sh upstream GRYFF_CHECKOUT -v

import "testing"

func TestGBaseRefusalSeed(t *testing.T) {
	old := testThrifty
	testThrifty = false
	defer func() { testThrifty = old }()
	c := explore(t, 4, 1, 300)
	c.check()
}
