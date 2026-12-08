// Copyright 2026 The etcd Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

// Copy into server/embed of etcd-io/etcd, with raft-before-save-hook.patch applied: a test hook
// at raft.go's existing raftBeforeSave failpoint, standing in for a gofail build. The hook only
// pauses the first Save; it writes nothing. The data directory copied while it is paused is the
// crash image: what a crash at that point (after wal.Create, before the first Save) leaves on disk.

package embed

import (
	"io"
	"net"
	"net/url"
	"os"
	"path/filepath"
	"sync"
	"testing"
	"time"

	"go.uber.org/zap"

	"go.etcd.io/etcd/server/v3/etcdserver"
	"go.etcd.io/etcd/server/v3/storage/backend"
	"go.etcd.io/etcd/server/v3/storage/datadir"
	"go.etcd.io/etcd/server/v3/storage/schema"
)

func freeURL(t *testing.T) url.URL {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	u, _ := url.Parse("http://" + l.Addr().String())
	return *u
}

func singleMemberConfig(dir string, pu, cu url.URL) *Config {
	cfg := NewConfig()
	cfg.Name = "m1"
	cfg.Dir = dir
	cfg.ListenPeerUrls, cfg.AdvertisePeerUrls = []url.URL{pu}, []url.URL{pu}
	cfg.ListenClientUrls, cfg.AdvertiseClientUrls = []url.URL{cu}, []url.URL{cu}
	cfg.InitialCluster = "m1=" + pu.String()
	return cfg
}

func copyTree(t *testing.T, src, dst string) {
	err := filepath.Walk(src, func(p string, fi os.FileInfo, err error) error {
		if err != nil {
			return err
		}
		rel, _ := filepath.Rel(src, p)
		d := filepath.Join(dst, rel)
		if fi.IsDir() {
			return os.MkdirAll(d, 0o700)
		}
		in, err := os.Open(p)
		if err != nil {
			return err
		}
		defer in.Close()
		out, err := os.OpenFile(d, os.O_CREATE|os.O_WRONLY|os.O_TRUNC, fi.Mode())
		if err != nil {
			return err
		}
		defer out.Close()
		_, err = io.Copy(out, in)
		return err
	})
	if err != nil {
		t.Fatal(err)
	}
}

// TestRestartAfterCrashBeforeFirstSave: a new single-member cluster crashes after creating its
// WAL and before its first WAL Save (and before the backend committed the bootstrap entry). The
// crash image is the data directory copied while the hook pauses the first Save: the files a crash
// there leaves. Restarted on that image, the member must become ready.
func TestRestartAfterCrashBeforeFirstSave(t *testing.T) {
	dir, image := t.TempDir(), t.TempDir()
	pu, cu := freeURL(t), freeURL(t)

	reached, release := make(chan struct{}), make(chan struct{})
	var once sync.Once
	etcdserver.RaftBeforeSaveHookForTest = func() {
		first := false
		once.Do(func() { first = true })
		if first {
			close(reached)
			<-release
		}
	}
	e, err := StartEtcd(singleMemberConfig(dir, pu, cu))
	if err != nil {
		t.Fatal(err)
	}
	<-reached
	copyTree(t, dir, image) // the crash image
	close(release)
	etcdserver.RaftBeforeSaveHookForTest = nil
	e.Close()

	be := backend.NewDefaultBackend(zap.NewNop(), datadir.ToBackendFileName(image))
	ci, _ := schema.ReadConsistentIndex(be.ReadTx())
	be.Close()
	if ci != 0 {
		t.Skipf("the backend committed the bootstrap entry (consistent index %d) before the copy; rerun", ci)
	}

	e, err = StartEtcd(singleMemberConfig(image, pu, cu))
	if err != nil {
		t.Fatalf("restart: %v", err)
	}
	select {
	case <-e.Server.ReadyNotify():
		e.Close()
	case <-time.After(20 * time.Second):
		// not closed: Close waits for the server, which never becomes ready
		t.Fatalf("restarted member not ready after 20s: leader %x, committed %d", e.Server.Lead(), e.Server.CommittedIndex())
	}
}
