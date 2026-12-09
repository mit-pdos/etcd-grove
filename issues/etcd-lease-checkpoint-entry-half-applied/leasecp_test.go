package restlaw

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/lease/leasepb"
	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/etcd/server/v3/storage/wal/walpb"
	"go.uber.org/zap"
	"google.golang.org/protobuf/proto"

	bolt "go.etcd.io/bbolt"
)

func readLeases(t *testing.T, dir string) map[int64]*leasepb.Lease {
	path := filepath.Join(dir, "member", "snap", "db")
	db, err := bolt.Open(path, 0o600, &bolt.Options{ReadOnly: true, Timeout: 5 * time.Second})
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()
	out := map[int64]*leasepb.Lease{}
	db.View(func(tx *bolt.Tx) error {
		b := tx.Bucket([]byte("lease"))
		if b == nil {
			return nil
		}
		return b.ForEach(func(k, v []byte) error {
			l := &leasepb.Lease{}
			if err := proto.Unmarshal(v, l); err != nil {
				t.Fatal(err)
			}
			out[l.ID] = l
			return nil
		})
	})
	return out
}

// walEntry returns the decoded request of the WAL entry at index i.
func walEntry(t *testing.T, dir string, i uint64) string {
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
		if e.GetIndex() == i {
			var r pb.InternalRaftRequest
			if err := proto.Unmarshal(e.Data, &r); err != nil {
				return fmt.Sprintf("type=%v undecodable: %v", e.GetType(), err)
			}
			return r.String()
		}
	}
	return "not found"
}

// TestLeaseCheckpointSplitEntry (suspicion 2): one LeaseCheckpoint entry
// carrying two checkpoints is applied as two lock sections (one persistTo
// each: apply/backend.go:99-107, lessor.go:367-376, lease.go:55-60). A backend
// commit between them stores the entry's index with only the first lease's
// remainingTTL. To make the commit happen there, the member runs with
// --backend-batch-limit=1 (every section commits at its Unlock); a gofail panic
// right after the first commit is the crash. Lease checkpointing at the
// default interval (5 minutes) means the test waits about five minutes.
func TestLeaseCheckpointSplitEntry(t *testing.T) {
	bin := etcdBin(t)
	if os.Getenv("RESTLAW_SLOW") == "" {
		t.Skip("set RESTLAW_SLOW=1 (takes ~6 minutes)")
	}
	base := keepDir(t, "leasecp")
	dir := filepath.Join(base, "n1")
	fpAddr := fmt.Sprintf("127.0.0.1:%d", portBase+90)
	p := startE(t, bin, dir, "n1", 1, "", "new", "", []string{"GOFAIL_HTTP=" + fpAddr},
		"--feature-gates=LeaseCheckpoint=true", "--backend-batch-limit=1")
	c := p.clientOrFail(t)
	if err := p.waitReady(t, c, 20*time.Second); err != nil {
		t.Fatal(err)
	}
	time.Sleep(3 * time.Second)
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	l1, err := c.Grant(ctx, 900)
	if err != nil {
		t.Fatal(err)
	}
	l2, err := c.Grant(ctx, 900)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := c.Put(ctx, "k1", "v", clientv3.WithLease(l1.ID)); err != nil {
		t.Fatal(err)
	}
	if _, err := c.Put(ctx, "k2", "v", clientv3.WithLease(l2.ID)); err != nil {
		t.Fatal(err)
	}
	cancel()
	granted := time.Now()
	t.Logf("granted leases %x and %x; waiting for the checkpoint", l1.ID, l2.ID)
	time.Sleep(5*time.Minute - 15*time.Second - time.Since(granted))
	gofailPut(t, fpAddr, "afterCommit", `panic("fp-crash")`)
	exited, _ := p.waitExit(60 * time.Second)
	if !exited {
		t.Fatalf("no commit within 60s of the checkpoint time")
	}
	d := dumpDB(t, dir)
	ls := readLeases(t, dir)
	t.Logf("crash state: ci=%d", d.CI)
	for id, l := range ls {
		t.Logf("  lease %x: TTL=%d RemainingTTL=%d", id, l.TTL, l.RemainingTTL)
	}
	ent := walEntry(t, dir, d.CI)
	t.Logf("WAL entry at the stored consistent index %d: %s", d.CI, ent)
	cp1, cp2 := ls[int64(l1.ID)].RemainingTTL, ls[int64(l2.ID)].RemainingTTL
	split := strings.Contains(ent, "lease_checkpoint") && strings.Count(ent, "remaining_TTL") >= 2 && (cp1 > 0) != (cp2 > 0)
	if !split {
		t.Fatalf("crash state is not a split checkpoint entry")
	}
	t.Logf("REPRODUCED: the backend stores consistent index %d (a LeaseCheckpoint of both leases) with only one lease checkpointed", d.CI)

	// Restart and look at the leases' TTLs.
	p2 := start(t, bin, dir, "n1", 1, "", "new", "", "--feature-gates=LeaseCheckpoint=true")
	c2 := p2.clientOrFail(t)
	if err := p2.waitReady(t, c2, 20*time.Second); err != nil {
		t.Fatal(err)
	}
	time.Sleep(2 * time.Second)
	ctx2, cancel2 := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel2()
	for _, id := range []clientv3.LeaseID{l1.ID, l2.ID} {
		r, err := c2.TimeToLive(ctx2, id)
		if err != nil {
			t.Fatal(err)
		}
		t.Logf("after restart: lease %x TTL=%d granted=%d", id, r.TTL, r.GrantedTTL)
	}
	p2.cmd.Process.Signal(sigterm)
	p2.waitExit(10 * time.Second)
	after := readLeases(t, dir)
	for id, l := range after {
		t.Logf("after restart+stop: lease %x TTL=%d RemainingTTL=%d", id, l.TTL, l.RemainingTTL)
	}
	// Entry d.CI checkpointed both leases and the member records it as
	// applied: both must keep their checkpointed remaining TTL.
	for _, id := range []clientv3.LeaseID{l1.ID, l2.ID} {
		if after[int64(id)].RemainingTTL == 0 {
			t.Errorf("lease %x lost the checkpoint of applied entry %d: remaining TTL reset to the full %ds", id, d.CI, after[int64(id)].TTL)
		}
	}
}
