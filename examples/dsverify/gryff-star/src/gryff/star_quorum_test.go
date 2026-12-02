package gryff

// The quorums per replica count (configureQuorums; notes/epaxos-optimized-quorum-plan.md §9.5):
// f = floor((n-1)/2), e = EPaxos*'s optimum lowered to Gryff's base condition, thrifty or not.

import "testing"

func TestStarQuorumSizes(t *testing.T) {
	want := map[int][3]int{ // n: f, e, fast quorum
		2: {0, 0, 2},
		3: {1, 1, 2},
		4: {1, 1, 3},
		5: {2, 1, 4},
	}
	for _, thrifty := range []bool{false, true} {
		for n := 2; n <= 5; n++ {
			old := testThrifty
			testThrifty = thrifty
			e, _ := newTestReplica(0, n, newCluster(t, n).stream[0])
			testThrifty = old
			got := [3]int{e.quorumF, e.fastE, e.fastPathQuorum()}
			if got != want[n] {
				t.Errorf("N = %d, thrifty %v: (f, e, fast quorum) = %v, want %v", n, thrifty, got, want[n])
			}
			// the conditions: EPaxos*'s, n >= max(2e+f-1, 2f+1), and Gryff's base condition
			f, fe := e.quorumF, e.fastE
			if n < 2*fe+f-1 || n < 2*f+1 || (n-f-fe+1)+(n/2+1) <= n {
				t.Errorf("N = %d: (f, e) = (%d, %d) is not valid", n, f, fe)
			}
		}
	}
}
