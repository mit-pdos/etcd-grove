package embed

import (
	"context"
	"os"
	"path/filepath"
	"testing"
	"time"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
)

// A first start's member/snap holding, besides .touch, the files a snapshot receive
// (SaveDBFrom's "tmp*" and a linked "<index>.snap.db") or an interrupted defragmentation
// ("db.tmp.*") would leave, with no WAL. (Before the first Save none of them can be
// written: see the classification; this checks the next boot handles them anyway.)
func TestBootFreshSnapDirLeftovers(t *testing.T) {
	dir := t.TempDir()
	snapDir := filepath.Join(dir, "member", "snap")
	if err := os.MkdirAll(snapDir, 0o700); err != nil {
		t.Fatal(err)
	}
	for _, n := range []string{".touch", "tmp123456", "db.tmp.789", "0000000000000005.snap.db"} {
		if err := os.WriteFile(filepath.Join(snapDir, n), []byte("x"), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	cfg := NewConfig()
	cfg.Dir = dir
	cfg.Logger = "zap"
	cfg.LogOutputs = []string{"stderr"}
	applyTestURLConfig(cfg, newConfigTestURLs())
	e, err := StartEtcd(cfg)
	if err != nil {
		t.Fatalf("boot over member/snap leftovers failed: %v", err)
	}
	defer e.Close()
	select {
	case <-e.Server.ReadyNotify():
	case <-time.After(20 * time.Second):
		t.Fatal("server not ready")
	}
	for _, n := range []string{"tmp123456", "db.tmp.789"} {
		if _, err := os.Stat(filepath.Join(snapDir, n)); !os.IsNotExist(err) {
			t.Errorf("%s not removed at boot: %v", n, err)
		}
	}
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	if _, err := e.Server.Put(ctx, &pb.PutRequest{Key: []byte("k"), Value: []byte("v")}); err != nil {
		t.Fatalf("put: %v", err)
	}
	rr, err := e.Server.Range(ctx, &pb.RangeRequest{Key: []byte("k")})
	if err != nil || len(rr.Kvs) != 1 || string(rr.Kvs[0].Value) != "v" {
		t.Fatalf("range: %v %v", rr, err)
	}
	ents, _ := os.ReadDir(snapDir)
	for _, en := range ents {
		t.Logf("member/snap after boot: %s", en.Name())
	}
}
