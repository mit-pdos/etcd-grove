package ipv4port

import (
	"sort"
	"testing"
)

func parse(t *testing.T, s string) IPv4Port {
	t.Helper()
	var p IPv4Port
	if err := p.FromHostPort(s); err != nil {
		t.Fatalf("FromHostPort(%q): %v", s, err)
	}
	return p
}

func sorted(t *testing.T, members []string) []string {
	t.Helper()
	ps := make([]IPv4Port, len(members))
	for i, m := range members {
		ps[i] = parse(t, m)
	}
	sort.Slice(ps, func(i, j int) bool {
		return ps[i].Less(ps[j])
	})
	out := make([]string, len(ps))
	for i, p := range ps {
		out[i] = p.String()
	}
	return out
}

func index(l []string, s string) int {
	for i, x := range l {
		if x == s {
			return i
		}
	}
	return -1
}

// TestLessStrictWeakOrder checks that Less is a strict weak order, as sort.Interface requires:
// if a and b are incomparable (neither is less than the other) and so are b and c, then so are a
// and c.
func TestLessStrictWeakOrder(t *testing.T) {
	a := parse(t, "10.77.1.1:2")
	b := parse(t, "10.77.2.1:1")
	c := parse(t, "10.77.1.1:1")
	inc := func(x, y IPv4Port) bool { return !x.Less(y) && !y.Less(x) }
	if inc(a, b) && inc(b, c) && !inc(a, c) {
		t.Errorf("Less is not a strict weak order: %v and %v are incomparable, %v and %v are "+
			"incomparable, but %v.Less(%v) = %v and %v.Less(%v) = %v",
			a, b, b, c, c, a, c.Less(a), a, c, a.Less(c))
	}
	// Two different hosts in one /16 are never ordered.
	x := parse(t, "10.77.1.1:7000")
	y := parse(t, "10.77.2.1:7000")
	if !x.Less(y) && !y.Less(x) {
		t.Errorf("Less orders neither %v before %v nor after it", x, y)
	}
}

// TestSortedMembersDependOnInputOrder sorts the same members, given in two orders, as
// replica.New and client.New do (sort.Slice with Less): the sorted list, and so a replica's
// position in it (its ID, replica.go: "the index of the replica in the ClusterMembers list"),
// should not depend on the order they were given in.
func TestSortedMembersDependOnInputOrder(t *testing.T) {
	cases := [][2][]string{
		// three hosts in one /16, one port
		{{"10.77.1.1:7000", "10.77.2.1:7000", "10.77.3.1:7000"},
			{"10.77.3.1:7000", "10.77.2.1:7000", "10.77.1.1:7000"}},
		// the three addresses of TestLessStrictWeakOrder
		{{"10.77.1.1:2", "10.77.2.1:1", "10.77.1.1:1"},
			{"10.77.2.1:1", "10.77.1.1:2", "10.77.1.1:1"}},
	}
	for _, tc := range cases {
		s0, s1 := sorted(t, tc[0]), sorted(t, tc[1])
		for _, m := range tc[0] {
			if i, j := index(s0, m), index(s1, m); i != j {
				t.Errorf("members %v sort to %v, members %v to %v: %s is at position %d in one and %d in the other",
					tc[0], s0, tc[1], s1, m, i, j)
				break
			}
		}
	}
}
