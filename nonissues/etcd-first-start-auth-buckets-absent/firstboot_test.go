package restlaw

import (
	"context"
	"fmt"
	"path/filepath"
	"testing"
	"time"
)

// TestFirstBootWindow (suspicion 3): on a first start, crash right after the
// N-th backend commit (gofail afterCommit), for each N, and keep the crash
// states where the lease bucket is committed but the auth buckets are not
// (between lessor.initAndRecover's ForceCommit and NewAuthStore's). Restart
// without failpoints and check the server: it comes up, auth is disabled with
// a non-zero auth revision, the auth buckets exist, and writes work; then
// enable auth and restart again.
func TestFirstBootWindow(t *testing.T) {
	bin := etcdBin(t)
	found := 0
	for n := 0; n < 6; n++ {
		t.Run(fmt.Sprintf("crashAfterCommit%d", n), func(t *testing.T) {
			base := keepDir(t, fmt.Sprintf("firstboot-%d", n))
			dir := filepath.Join(base, "n1")
			fp := `panic("fp-crash")`
			if n > 0 {
				fp = fmt.Sprintf(`%d*off->panic("fp-crash")`, n)
			}
			p := start(t, bin, dir, "n1", 1, "", "new", "afterCommit="+fp)
			exited, _ := p.waitExit(15 * time.Second)
			if !exited {
				t.Logf("n=%d: no crash within 15s", n)
				p.kill()
			}
			d := dumpDB(t, dir)
			window := d.has("lease") && !d.has("auth")
			t.Logf("n=%d exited=%v window=%v\n%s", n, exited, window, d)
			if window {
				found++
			}
			if !exited {
				return
			}
			// Restart without failpoints.
			p2 := start(t, bin, dir, "n1", 1, "", "new", "")
			c := p2.clientOrFail(t)
			if err := p2.waitReady(t, c, 20*time.Second); err != nil {
				t.Fatalf("restart after crash at commit %d (window=%v) failed: %v\nlog: %s", n, window, err, p2.logPath)
			}
			ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
			defer cancel()
			as, err := c.AuthStatus(ctx)
			if err != nil {
				t.Fatal(err)
			}
			t.Logf("after restart: auth enabled=%v revision=%d", as.Enabled, as.AuthRevision)
			if as.Enabled || as.AuthRevision == 0 {
				t.Errorf("unexpected auth state: enabled=%v rev=%d", as.Enabled, as.AuthRevision)
			}
			if _, err := c.Put(ctx, "k", "v"); err != nil {
				t.Fatal(err)
			}
			ml, err := c.MemberList(ctx)
			if err != nil || len(ml.Members) != 1 {
				t.Fatalf("member list: %v %v", ml, err)
			}
			// Enable auth (root user + role) and restart: auth must stay on.
			if _, err := c.UserAdd(ctx, "root", "pw"); err != nil {
				t.Fatal(err)
			}
			if _, err := c.UserGrantRole(ctx, "root", "root"); err != nil {
				t.Fatal(err)
			}
			if _, err := c.AuthEnable(ctx); err != nil {
				t.Fatal(err)
			}
			p2.cmd.Process.Signal(sigterm)
			p2.waitExit(10 * time.Second)
			d2 := dumpDB(t, dir)
			t.Logf("after clean stop:\n%s", d2)
			p3 := start(t, bin, dir, "n1", 1, "", "new", "")
			c3 := p3.clientOrFail(t)
			c3.Username, c3.Password = "", ""
			time.Sleep(3 * time.Second)
			ctx3, cancel3 := context.WithTimeout(context.Background(), 5*time.Second)
			defer cancel3()
			as3, err := c3.AuthStatus(ctx3)
			if err != nil {
				t.Fatalf("auth status after second restart: %v\n%s", err, p3.logTail(20))
			}
			t.Logf("after second restart: auth enabled=%v revision=%d", as3.Enabled, as3.AuthRevision)
			if !as3.Enabled {
				t.Errorf("auth not enabled after restart")
			}
			if p2.logHas("panic") || p3.logHas("panic") {
				t.Errorf("panic in restart log")
			}
		})
	}
	t.Logf("window crash states found: %d", found)
	if found == 0 {
		t.Errorf("no crash state in the first-boot window")
	}
}
