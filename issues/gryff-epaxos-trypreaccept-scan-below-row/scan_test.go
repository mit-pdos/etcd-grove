package gryff

// Copy into the fork's src/gryff (examples/dsverify/gryff/src/gryff, module gryff) with the
// in-memory cluster of ../gryff-epaxos-trypreaccept-crash/cluster_test.go and recovery_test.go
// (whose TestGTryPreAccept is the same schedule without the earlier CAS), and run
//   go test ./src/gryff -run TestGTryPreAcceptAfterDependency -count=1 -v

import (
	"fmt"
	"testing"
)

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
