// Package bootfresh_meta checks the first start's window before wal.Create (hKBnone, coordinator-E
// #84 7589932522, approved 7589978449; written by etcd-grove-d4 in the fork's server/embed, moved
// here with embed's unexported URL helpers inlined): while there is no WAL the backend holds only what
// bootstrapBackend's CreateMetaBucket commits (server/etcdserver/bootstrap.go:319, at the pinned
// fork), a pre-image (DataCl.KBpre, phaseOk .none), and a crash there reboots as a first start over it.
package bootfresh_meta

import (
	"context"
	"fmt"
	"net/url"
	"os"
	"path/filepath"
	"testing"
	"time"

	"go.uber.org/zap/zaptest"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"

	"go.etcd.io/etcd/server/v3/embed"
	"go.etcd.io/etcd/server/v3/storage/backend"
	"go.etcd.io/etcd/server/v3/storage/schema"
)

// applyTestURLConfig is server/embed's util_test.go helper: unix sockets named by the pid.
func applyTestURLConfig(cfg *embed.Config) {
	var urls []url.URL
	for i := 0; i < 2; i++ {
		u, _ := url.Parse(fmt.Sprintf("unix://localhost:%d%06d", os.Getpid(), i))
		urls = append(urls, *u)
	}
	cfg.ListenClientUrls, cfg.AdvertiseClientUrls = urls[:1], urls[:1]
	cfg.ListenPeerUrls, cfg.AdvertisePeerUrls = urls[1:], urls[1:]
	cfg.InitialCluster = "default=" + urls[1].String()
}

// A crash of a first start after bootstrapBackend's CreateMetaBucket was committed and before
// bootstrapNewWAL's wal.Create leaves member/snap/db holding the meta bucket alone and no WAL.
// The next start must boot as a first start over it.
func TestBootFreshMetaOnlyBackend(t *testing.T) {
	dir := t.TempDir()
	snapDir := filepath.Join(dir, "member", "snap")
	if err := os.MkdirAll(snapDir, 0o700); err != nil {
		t.Fatal(err)
	}
	// The state the crash leaves: the backend at the meta bucket alone, durable.
	be := backend.NewDefaultBackend(zaptest.NewLogger(t), filepath.Join(snapDir, "db"))
	schema.CreateMetaBucket(be.BatchTx())
	be.ForceCommit()
	if err := be.Close(); err != nil {
		t.Fatal(err)
	}
	if _, err := os.Stat(filepath.Join(dir, "member", "wal")); !os.IsNotExist(err) {
		t.Fatalf("expected no WAL, got %v", err)
	}

	cfg := embed.NewConfig()
	cfg.Dir = dir
	cfg.Logger = "zap"
	cfg.LogOutputs = []string{"stderr"}
	applyTestURLConfig(cfg)
	e, err := embed.StartEtcd(cfg)
	if err != nil {
		t.Fatalf("restart over a meta-only backend failed: %v", err)
	}
	defer e.Close()
	select {
	case <-e.Server.ReadyNotify():
	case <-time.After(20 * time.Second):
		t.Fatal("server not ready")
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
	if rr.Header.Revision < 2 {
		t.Fatalf("revision did not advance: %d", rr.Header.Revision)
	}
}
