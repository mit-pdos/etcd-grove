package epaxos

import "testing"

// TestStarQuorumSizes: the fast quorum n - e by default is EPaxos's optimized F + floor((F+1)/2)
// at n = 2F+1 (Theorem 14 with e = ceil((F+1)/2)), and a requested size is taken when it is valid
// (0 <= e <= f, n >= max(2e+f-1, 2f+1)), the default otherwise.
func TestStarQuorumSizes(t *testing.T) {
	for _, tc := range []struct{ n, f, req, want int }{
		{3, 1, 0, 2}, {5, 2, 0, 3}, {7, 3, 0, 5}, {9, 4, 0, 6}, {11, 5, 0, 8},
		{5, 2, 4, 4}, {5, 2, 5, 5}, {5, 2, 2, 3}, {7, 3, 6, 6}, {7, 3, 4, 5}, {3, 1, 3, 3},
	} {
		if got := tc.n - fastFailuresFor(tc.n, tc.f, tc.req); got != tc.want {
			t.Errorf("n %d f %d requested %d: fast quorum %d, want %d", tc.n, tc.f, tc.req, got, tc.want)
		}
		f := (tc.n - 1) / 2
		if opt := f + (f+1)/2; tc.req == 0 && tc.want != opt {
			t.Errorf("n %d: default %d is not F + floor((F+1)/2) = %d", tc.n, tc.want, opt)
		}
	}
}
