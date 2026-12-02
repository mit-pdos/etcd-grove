package gryff

// TestGStaleAttributesSeed (a TryPreAccept carrying the recovering replica's empty copy crashes its receivers): the schedule explorer's run N = 5, seed 5, replayed
// with the harness of ../gryff-epaxos-trypreaccept-crash (run.sh overlays this file too). It fails on
// matthelb/gryff@faea8bf with FIXES=F1,F2,F3,F7,F9 (fixes.py) and passes once the defect is fixed; with other
// fix sets the schedule may end otherwise.
//
//	FIXES=F1,F2,F3,F7,F9 RUN=TestGStaleAttributesSeed ../gryff-epaxos-trypreaccept-crash/run.sh upstream GRYFF_CHECKOUT -v

import "testing"

func TestGStaleAttributesSeed(t *testing.T) {
	old := testThrifty
	testThrifty = false
	defer func() { testThrifty = old }()
	c := explore(t, 5, 5, 300)
	c.check()
}
