package etcdapi

import (
	"strings"
	"testing"
)

// TestWellFormedDir: WellFormed rejects exactly the directories d.Dir for which d.Dir/db.tmp is
// longer than Linux accepts: a component of more than 255 bytes, or 4096 bytes in all.
func TestWellFormedDir(t *testing.T) {
	const addr = "127.0.0.1:2379"
	c255, c256 := strings.Repeat("a", 255), strings.Repeat("a", 256)
	// a directory of n bytes, components of at most 200 bytes
	long := func(n int) string {
		var b strings.Builder
		for b.Len() < n {
			b.WriteByte('/')
			k := n - b.Len()
			if k > 200 {
				k = 200
			}
			b.WriteString(strings.Repeat("x", k))
		}
		return b.String()
	}
	for _, c := range []struct {
		dir  string
		want bool
	}{
		{"/tmp/x", true},
		{"", true},
		{"/" + c255, true},
		{"/tmp/" + c255 + "/y", true},
		{c255, true},
		{"/" + c256, false},
		{"/tmp/" + c256 + "/y", false},
		{c256, false},
		{long(4096 - 8), true},  // dir + "/db.tmp" of 4095 bytes
		{long(4096 - 7), false}, // 4096 bytes
		{long(5000), false},
	} {
		if got := WellFormed(Deployment{Server: addr, Dir: c.dir}); got != c.want {
			t.Errorf("WellFormed(dir of %d bytes) = %v, want %v", len(c.dir), got, c.want)
		}
		if got := pathFits(c.dir + "/db.tmp"); got != c.want {
			t.Errorf("pathFits(%d bytes) = %v, want %v", len(c.dir)+7, got, c.want)
		}
	}
	if WellFormed(Deployment{Server: "bad", Dir: "/tmp/x"}) {
		t.Errorf("WellFormed of an invalid address")
	}
}
