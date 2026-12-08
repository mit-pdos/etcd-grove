package restlaw

import (
	"context"
	"fmt"
	"path/filepath"
	"reflect"
	"testing"
	"time"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.uber.org/zap"
)

func cluster3(base string) string {
	s := ""
	for i := 1; i <= 3; i++ {
		if i > 1 {
			s += ","
		}
		s += fmt.Sprintf("n%d=http://127.0.0.1:%d", i, portBase+10*i+1)
	}
	return s
}

// TestFirstBootWindowCluster (suspicion 3, multi-member): member n1 of a new
// 3-member cluster crashes at its first start right after backend commit n
// (n=0: lessor.initAndRecover's ForceCommit; n=1: mvcc.New's), so its
// backend has the lease bucket and no auth buckets, consistent index unset.
// n2 and n3 go on: a put, then auth is enabled. n1 restarts, catches up from
// the leader, and must agree on auth; after a clean stop of all three, the
// rest buckets of n1 and n2 must hold the same bytes.
func TestFirstBootWindowCluster(t *testing.T) {
	bin := etcdBin(t)
	for _, n := range []int{0, 1} {
		t.Run(fmt.Sprintf("crashAfterCommit%d", n), func(t *testing.T) {
			base := keepDir(t, fmt.Sprintf("firstboot-cluster-%d", n))
			ic := cluster3(base)
			dirs := map[int]string{}
			for i := 1; i <= 3; i++ {
				dirs[i] = filepath.Join(base, fmt.Sprintf("n%d", i))
			}
			fp := `panic("fp-crash")`
			if n > 0 {
				fp = fmt.Sprintf(`%d*off->panic("fp-crash")`, n)
			}
			p1 := start(t, bin, dirs[1], "n1", 1, ic, "new", "afterCommit="+fp)
			if ok, _ := p1.waitExit(15 * time.Second); !ok {
				t.Fatal("n1 did not crash")
			}
			d := dumpDB(t, dirs[1])
			t.Logf("n1 crash state:\n%s", d)
			if !(d.has("lease") && !d.has("auth")) {
				t.Fatalf("not in the window")
			}
			p2 := start(t, bin, dirs[2], "n2", 2, ic, "new", "")
			p3 := start(t, bin, dirs[3], "n3", 3, ic, "new", "")
			c2 := p2.clientOrFail(t)
			if err := p2.waitReady(t, c2, 30*time.Second); err != nil {
				t.Fatal(err)
			}
			ctx, cancel := context.WithTimeout(context.Background(), 20*time.Second)
			defer cancel()
			if _, err := c2.Put(ctx, "k", "v"); err != nil {
				t.Fatal(err)
			}
			for _, step := range []func() error{
				func() error { _, e := c2.RoleAdd(ctx, "r"); return e },
				func() error { _, e := c2.UserAdd(ctx, "u", "pw"); return e },
				func() error { _, e := c2.UserGrantRole(ctx, "u", "r"); return e },
				func() error { _, e := c2.UserAdd(ctx, "root", "pw"); return e },
				func() error { _, e := c2.UserGrantRole(ctx, "root", "root"); return e },
				func() error { _, e := c2.AuthEnable(ctx); return e },
			} {
				if err := step(); err != nil {
					t.Fatal(err)
				}
			}
			// Restart n1.
			p1b := start(t, bin, dirs[1], "n1", 1, ic, "new", "")
			c1, err := clientv3.New(clientv3.Config{Endpoints: []string{p1b.client}, DialTimeout: 5 * time.Second,
				Username: "root", Password: "pw", Logger: zap.NewNop()})
			if err != nil {
				t.Fatal(err)
			}
			defer c1.Close()
			var as1 *clientv3.AuthStatusResponse
			deadline := time.Now().Add(30 * time.Second)
			for time.Now().Before(deadline) {
				cctx, ccancel := context.WithTimeout(context.Background(), 2*time.Second)
				as1, err = c1.AuthStatus(cctx)
				ccancel()
				if err == nil && as1.Enabled {
					break
				}
				time.Sleep(300 * time.Millisecond)
			}
			if err != nil || as1 == nil || !as1.Enabled {
				t.Fatalf("n1 after restart: %v %v\nlog %s\n%s", as1, err, p1b.logPath, p1b.logTail(15))
			}
			cg, cgcancel := context.WithTimeout(context.Background(), 5*time.Second)
			g, err := c1.Get(cg, "k", clientv3.WithSerializable())
			cgcancel()
			if err != nil || len(g.Kvs) != 1 {
				t.Fatalf("n1 get: %v %v", g, err)
			}
			t.Logf("n1 after restart: auth enabled=%v rev=%d", as1.Enabled, as1.AuthRevision)
			time.Sleep(2 * time.Second)
			for _, p := range []*proc{p1b, p2, p3} {
				p.cmd.Process.Signal(sigterm)
				p.waitExit(10 * time.Second)
			}
			d1, d2 := dumpDB(t, dirs[1]), dumpDB(t, dirs[2])
			t.Logf("n1 after stop:\n%s\nn2 after stop:\n%s", d1, d2)
			for _, b := range []string{"auth", "authUsers", "authRoles", "lease", "alarm", "members", "members_removed", "cluster"} {
				if !reflect.DeepEqual(d1.Rest[b], d2.Rest[b]) {
					t.Errorf("bucket %s differs: n1 %v n2 %v", b, d1.Rest[b], d2.Rest[b])
				}
			}
			if p1b.logHas(`"level":"panic"`) || p1b.logHas("goroutine ") {
				t.Errorf("n1 restart log has a panic: %s", p1b.logPath)
			}
		})
	}
}
