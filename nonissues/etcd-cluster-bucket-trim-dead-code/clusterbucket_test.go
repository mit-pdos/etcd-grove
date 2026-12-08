package restlaw

import (
	"context"
	"encoding/json"
	"fmt"
	"path/filepath"
	"testing"
	"time"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/etcd/server/v3/storage/wal/walpb"
	"go.uber.org/zap"
	"google.golang.org/protobuf/proto"
)

// expectedCluster replays the WAL's entries up to index ci and returns the
// cluster bucket the log implies: clusterVersion and downgrade.
func expectedCluster(t *testing.T, dir string, ci uint64) (ver string, downgrade string) {
	w, err := wal.OpenForRead(zap.NewNop(), filepath.Join(dir, "member", "wal"), &walpb.Snapshot{})
	if err != nil {
		t.Fatal(err)
	}
	defer w.Close()
	_, _, ents, err := w.ReadAll()
	if err != nil {
		t.Logf("wal ReadAll: %v (entries read: %d)", err, len(ents))
	}
	for _, e := range ents {
		if e.GetIndex() > ci || len(e.Data) == 0 {
			continue
		}
		var r pb.InternalRaftRequest
		if proto.Unmarshal(e.Data, &r) != nil {
			continue
		}
		if cv := r.GetClusterVersionSet(); cv != nil {
			ver = cv.GetVer()
		}
		if d := r.GetDowngradeInfoSet(); d != nil {
			type di struct {
				TargetVersion string `json:"target-version"`
				Enabled       bool   `json:"enabled"`
			}
			x := di{Enabled: d.GetEnabled()}
			if x.Enabled {
				x.TargetVersion = d.GetVer()
			}
			b, _ := json.Marshal(x)
			downgrade = string(b)
		}
	}
	return
}

// TestClusterBucketCrashSweep (suspicion 6): a single member enables a
// downgrade to 3.7 (a DowngradeInfoSet entry, then the leader's
// monitorClusterVersions proposes ClusterVersionSet 3.7). Crash right after
// the n-th backend commit from that point, for each n; compare the cluster
// bucket with the log's entries up to the stored consistent index, restart,
// and check the member comes up.
func TestClusterBucketCrashSweep(t *testing.T) {
	bin := etcdBin(t)
	for n := 0; n < 6; n++ {
		t.Run(fmt.Sprintf("crashAfterCommit%d", n), func(t *testing.T) {
			base := keepDir(t, fmt.Sprintf("cluster-%d", n))
			dir := filepath.Join(base, "n1")
			fpAddr := fmt.Sprintf("127.0.0.1:%d", portBase+90)
			p := startE(t, bin, dir, "n1", 1, "", "new", "", []string{"GOFAIL_HTTP=" + fpAddr})
			c := p.clientOrFail(t)
			if err := p.waitReady(t, c, 20*time.Second); err != nil {
				t.Fatal(err)
			}
			time.Sleep(2 * time.Second)
			term := `panic("fp-crash")`
			if n > 0 {
				term = fmt.Sprintf(`%d*off->panic("fp-crash")`, n)
			}
			gofailPut(t, fpAddr, "afterCommit", term)
			ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
			_, err := c.Downgrade(ctx, clientv3.DowngradeEnable, "3.7")
			cancel()
			t.Logf("downgrade enable: %v", err)
			exited, _ := p.waitExit(20 * time.Second)
			if !exited {
				t.Logf("n=%d: no crash within 20s", n)
				p.kill()
			}
			d := dumpDB(t, dir)
			ver, dg := expectedCluster(t, dir, d.CI)
			t.Logf("n=%d ci=%d cluster bucket=%v; log up to ci: clusterVersion=%q downgrade=%q", n, d.CI, d.Rest["cluster"], ver, dg)
			want := []string{}
			if ver != "" {
				want = append(want, fmt.Sprintf("%q=%q", "clusterVersion", ver))
			}
			if dg != "" {
				want = append(want, fmt.Sprintf("%q=%q", "downgrade", dg))
			}
			got := d.Rest["cluster"]
			if fmt.Sprint(got) != fmt.Sprint(want) && !(len(got) == 0 && len(want) == 0) {
				t.Errorf("cluster bucket %v differs from the log at ci %d: %v", got, d.CI, want)
			}
			p2 := start(t, bin, dir, "n1", 1, "", "new", "")
			c2 := p2.clientOrFail(t)
			if err := p2.waitReady(t, c2, 20*time.Second); err != nil {
				t.Fatalf("restart: %v (log %s)", err, p2.logPath)
			}
			if p2.logHas("goroutine ") {
				t.Errorf("panic on restart: %s", p2.logPath)
			}
			p2.cmd.Process.Signal(sigterm)
			p2.waitExit(10 * time.Second)
			t.Logf("after restart+stop: cluster bucket %v", dumpDB(t, dir).Rest["cluster"])
		})
	}
}
