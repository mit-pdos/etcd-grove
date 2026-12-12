//go:build hservechecks

// S18 (`backendUnderQuota` coverage) tests against the pinned etcd fork (`etc/goose.py`):
//
//  1. TestQuotaS18StrictThresholdAlarmAndNoWrite:
//     - size + cost == quota (Put): returns ErrNoSpace, explicitly asserts NOSPACE alarm is
//       raised, and explicitly asserts no write occurred (revision unchanged, key absent).
//     - Unused larger Txn branch (Then(small) / Else(at-quota) with empty If): returns ErrNoSpace,
//       explicitly asserts NOSPACE alarm is raised, and asserts neither branch wrote.
//     - Put with IgnoreValue=true and large Value: proves costPut charges len(Value) even when
//       IgnoreValue is set, returning ErrNoSpace with alarm raised and prior value intact.
//     - size + cost == quota - 1: accepted and persisted with no NOSPACE alarm.
//     - Zero-cost Txn (no puts): accepted even when backend is close to/at quota.
//  2. TestQuotaS18ApplyNoSpaceAfterWrite:
//     - Exercises the apply-side quotaApplierV3 path independently of the gRPC quotaKVServer check
//       (via EtcdServer.Put directly at size + cost == quota): proves quotaApplierV3 returns
//       ErrNoSpace AFTER committing the write (subsequent Get observes the written key/value),
//       raises the NOSPACE alarm, and a subsequent write under cappedApplierV3 fails with
//       ErrNoSpace without writing.
//  3. TestQuotaS18ControlledSwapStaleHandle:
//     - Exercises a controlled backend swap + Close() between handle capture (`NewBackendQuota`)
//       and `Available` (`Size()`): proves the captured stale handle still reads the closed old
//       backend's size and rejects a LeaseGrant, while a fresh handle on the new smaller backend
//       accepts the same request; also checks negative (passthrough) and zero (2 GiB default)
//       quota configurations.
package hservechecks

import (
	"bytes"
	"context"
	"errors"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	clientv3 "go.etcd.io/etcd/client/v3"
	servererrors "go.etcd.io/etcd/server/v3/etcdserver/errors"
	"go.etcd.io/etcd/server/v3/storage"
	"go.etcd.io/etcd/server/v3/storage/backend"
	"go.etcd.io/etcd/server/v3/storage/schema"
	"go.etcd.io/etcd/tests/v3/framework/integration"
	"go.uber.org/zap"
)

func waitNoSpaceAlarm(t *testing.T, c *clientv3.Client, wantPresent bool) []*pb.AlarmMember {
	t.Helper()
	ctx := context.Background()
	deadline := time.Now().Add(5 * time.Second)
	for {
		resp, err := c.AlarmList(ctx)
		if err != nil {
			t.Fatal(err)
		}
		found := false
		for _, a := range resp.Alarms {
			if a.Alarm == pb.AlarmType_NOSPACE {
				found = true
				break
			}
		}
		if found == wantPresent {
			return resp.Alarms
		}
		if time.Now().After(deadline) {
			t.Fatalf("NOSPACE alarm presence: want %v, got alarms=%v", wantPresent, resp.Alarms)
		}
		time.Sleep(50 * time.Millisecond)
	}
}

func TestQuotaS18StrictThresholdAlarmAndNoWrite(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 1, QuotaBackendBytes: quota})
	defer clus.Terminate(t)
	ctx := context.Background()
	c := clus.Client(0)
	ep := clus.Members[0].GRPCURL
	const kvOverhead = 256

	// 1. Exact boundary: size + cost == quota => ErrNoSpace, NOSPACE alarm raised, no write.
	const keyEq = "q-eq"
	sz := stableSize(t, c, ep)
	revBefore := rev(t, c)
	valLen := int(quota - sz - kvOverhead - int64(len(keyEq)))
	_, err := c.Put(ctx, keyEq, strings.Repeat("x", valLen))
	t.Logf("equal: size=%d cost=%d quota=%d err=%v", sz, kvOverhead+len(keyEq)+valLen, quota, err)
	if !errors.Is(err, rpctypes.ErrNoSpace) {
		t.Fatalf("size+cost == quota: want ErrNoSpace, got %v", err)
	}
	alarms := waitNoSpaceAlarm(t, c, true)
	t.Logf("equal alarms: %v", alarms)
	if gotRev := rev(t, c); gotRev != revBefore {
		t.Fatalf("size+cost == quota wrote to store: rev moved %d -> %d", revBefore, gotRev)
	}
	if g, err := c.Get(ctx, keyEq); err != nil {
		t.Fatal(err)
	} else if len(g.Kvs) != 0 {
		t.Fatalf("size+cost == quota persisted key %q", keyEq)
	}
	disarm(t, c)
	waitNoSpaceAlarm(t, c, false)

	// 2. Unused larger Txn branch: empty If (so Then would execute), small Then, at-quota Else.
	sz = stableSize(t, c, ep)
	revBefore = rev(t, c)
	const keyTxnBig = "q-txn-big"
	valLen = int(quota - sz - kvOverhead - int64(len(keyTxnBig)))
	_, err = c.Txn(ctx).
		Then(clientv3.OpPut("q-txn-small", "s")).
		Else(clientv3.OpPut(keyTxnBig, strings.Repeat("x", valLen))).
		Commit()
	t.Logf("txn max-branch: size=%d elseCost=%d err=%v", sz, kvOverhead+len(keyTxnBig)+valLen, err)
	if !errors.Is(err, rpctypes.ErrNoSpace) {
		t.Fatalf("Txn unused larger branch: want ErrNoSpace, got %v", err)
	}
	waitNoSpaceAlarm(t, c, true)
	if gotRev := rev(t, c); gotRev != revBefore {
		t.Fatalf("Txn refusal moved rev %d -> %d", revBefore, gotRev)
	}
	for _, k := range []string{"q-txn-small", keyTxnBig} {
		if g, err := c.Get(ctx, k); err != nil {
			t.Fatal(err)
		} else if len(g.Kvs) != 0 {
			t.Fatalf("Txn refusal persisted key %q", k)
		}
	}
	disarm(t, c)
	waitNoSpaceAlarm(t, c, false)

	// 3. Put with IgnoreValue=true and large Value: wire costPut still charges len(Value).
	const keyIgn = "q-ign"
	if _, err := c.Put(ctx, keyIgn, "v0"); err != nil {
		t.Fatal(err)
	}
	sz = stableSize(t, c, ep)
	revBefore = rev(t, c)
	valLen = int(quota - sz - kvOverhead - int64(len(keyIgn)))
	kvClient := pb.NewKVClient(c.ActiveConnection())
	_, err = kvClient.Put(ctx, &pb.PutRequest{
		Key:         []byte(keyIgn),
		Value:       bytes.Repeat([]byte("y"), valLen),
		IgnoreValue: true,
	})
	t.Logf("ignoreValue large wire val: size=%d cost=%d err=%v", sz, kvOverhead+len(keyIgn)+valLen, err)
	if !errors.Is(rpctypes.Error(err), rpctypes.ErrNoSpace) {
		t.Fatalf("Put with IgnoreValue and large Value: want ErrNoSpace, got %v", err)
	}
	waitNoSpaceAlarm(t, c, true)
	if gotRev := rev(t, c); gotRev != revBefore {
		t.Fatalf("IgnoreValue refusal moved rev %d -> %d", revBefore, gotRev)
	}
	if g, err := c.Get(ctx, keyIgn); err != nil {
		t.Fatal(err)
	} else if len(g.Kvs) != 1 || string(g.Kvs[0].Value) != "v0" {
		t.Fatalf("IgnoreValue refusal altered key %q: got %v", keyIgn, g.Kvs)
	}
	disarm(t, c)
	waitNoSpaceAlarm(t, c, false)

	// 4. One byte below: size + cost == quota - 1 => accepted and persisted, no alarm.
	const keyBelow = "q-below"
	sz = stableSize(t, c, ep)
	valLen = int(quota-sz-kvOverhead-int64(len(keyBelow))) - 1
	wantVal := strings.Repeat("z", valLen)
	_, err = c.Put(ctx, keyBelow, wantVal)
	t.Logf("below: size=%d cost=%d quota=%d err=%v", sz, kvOverhead+len(keyBelow)+valLen, quota, err)
	if err != nil {
		t.Fatalf("size+cost == quota-1: want success, got %v", err)
	}
	waitNoSpaceAlarm(t, c, false)
	if g, err := c.Get(ctx, keyBelow); err != nil {
		t.Fatal(err)
	} else if len(g.Kvs) != 1 || string(g.Kvs[0].Value) != wantVal {
		t.Fatalf("accepted Put did not persist expected value (len=%d)", len(wantVal))
	}

	// 5. Zero-cost Txn (no puts): passes even after backend grew near/over quota.
	szAfter := stableSize(t, c, ep)
	t.Logf("zero-cost txn at size=%d (quota=%d)", szAfter, quota)
	tresp, err := c.Txn(ctx).Then(clientv3.OpGet(keyBelow)).Commit()
	if err != nil {
		t.Fatalf("zero-cost Txn failed at size=%d: %v", szAfter, err)
	}
	if !tresp.Succeeded || len(tresp.Responses) != 1 {
		t.Fatalf("zero-cost Txn unexpected response: %+v", tresp)
	}
}

func TestQuotaS18ApplyNoSpaceAfterWrite(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 1, QuotaBackendBytes: quota})
	defer clus.Terminate(t)
	ctx := context.Background()
	c := clus.Client(0)
	ep := clus.Members[0].GRPCURL
	srv := clus.Members[0].Server
	const kvOverhead = 256
	const keyApply = "apply-nospace-committed"

	sz := stableSize(t, c, ep)
	revBefore := rev(t, c)
	valLen := int(quota - sz - kvOverhead - int64(len(keyApply)))
	wantVal := bytes.Repeat([]byte("a"), valLen)

	// Invoke EtcdServer.Put directly (bypassing gRPC quotaKVServer check) so the request enters
	// Raft and hits apply.quotaApplierV3.Put with Available(p) == false.
	_, err := srv.Put(ctx, &pb.PutRequest{
		Key:   []byte(keyApply),
		Value: wantVal,
	})
	t.Logf("apply-side Put at size=%d cost=%d quota=%d err=%v", sz, kvOverhead+len(keyApply)+valLen, quota, err)
	if !errors.Is(err, servererrors.ErrNoSpace) {
		t.Fatalf("apply-side quotaApplierV3.Put: want servererrors.ErrNoSpace, got %v", err)
	}

	// Despite ErrNoSpace, quotaApplierV3 committed the write before replacing err == nil!
	revAfter := rev(t, c)
	if revAfter <= revBefore {
		t.Fatalf("apply-side NOSPACE-after-write: expected revision to advance from %d, got %d", revBefore, revAfter)
	}
	g, err := c.Get(ctx, keyApply)
	if err != nil {
		t.Fatal(err)
	}
	if len(g.Kvs) != 1 || !bytes.Equal(g.Kvs[0].Value, wantVal) {
		t.Fatalf("apply-side NOSPACE-after-write: expected committed key %q (len=%d), got %d kvs", keyApply, len(wantVal), len(g.Kvs))
	}

	// applyEntryNormal raises the NOSPACE alarm and installs cappedApplierV3.
	waitNoSpaceAlarm(t, c, true)

	// A subsequent write under cappedApplierV3 is rejected with ErrNoSpace and writes NOTHING.
	const keyCapped = "capped-no-write"
	revBeforeCapped := rev(t, c)
	_, err = srv.Put(ctx, &pb.PutRequest{
		Key:   []byte(keyCapped),
		Value: []byte("should-not-commit"),
	})
	if !errors.Is(err, servererrors.ErrNoSpace) {
		t.Fatalf("capped applier Put: want servererrors.ErrNoSpace, got %v", err)
	}
	if gotRev := rev(t, c); gotRev != revBeforeCapped {
		t.Fatalf("capped applier wrote to store: rev moved %d -> %d", revBeforeCapped, gotRev)
	}
	if g2, err := c.Get(ctx, keyCapped); err != nil {
		t.Fatal(err)
	} else if len(g2.Kvs) != 0 {
		t.Fatalf("capped applier persisted key %q", keyCapped)
	}
}

func TestQuotaS18ControlledSwapStaleHandle(t *testing.T) {
	dir := t.TempDir()
	lg := zap.NewNop()

	// Create two real bbolt backends: beOld (grown larger) and beNew (fresh, smaller).
	beOld := backend.NewDefaultBackend(lg, filepath.Join(dir, "old.db"))
	btx := beOld.BatchTx()
	btx.Lock()
	btx.UnsafeCreateBucket(schema.Key)
	payload := bytes.Repeat([]byte("v"), 4096)
	for i := 0; i < 32; i++ {
		k := []byte(strings.Repeat("k", 16) + string(rune('a'+i/26)) + string(rune('a'+i%26)))
		btx.UnsafePut(schema.Key, k, payload)
	}
	btx.Unlock()
	beOld.ForceCommit()

	beNew := backend.NewDefaultBackend(lg, filepath.Join(dir, "new.db"))
	defer beNew.Close()
	beNew.ForceCommit()

	oldSz := beOld.Size()
	newSz := beNew.Size()
	t.Logf("backends: oldSz=%d newSz=%d", oldSz, newSz)
	if oldSz <= newSz+64 {
		t.Fatalf("expected oldSz (%d) > newSz+64 (%d)", oldSz, newSz+64)
	}

	// Quota set to oldSz: old backend + LeaseGrant (64) >= quota, new backend + LeaseGrant (64) < quota.
	quotaSwap := oldSz

	// Simulate EtcdServer's bemu-guarded backend pointer.
	var bemu sync.RWMutex
	activeBe := beOld
	getBackend := func() backend.Backend {
		bemu.RLock()
		defer bemu.RUnlock()
		return activeBe
	}

	// Step 1: quota check captures beOld before the snapshot swap (as v3rpc.newBackendQuota does).
	captured := getBackend()
	qStale := storage.NewBackendQuota(lg, quotaSwap, captured, "kv-stale")

	// Step 2: intervening snapshot swap replaces activeBe with beNew and closes beOld
	// BEFORE qStale.Available calls Size().
	bemu.Lock()
	activeBe = beNew
	bemu.Unlock()
	if err := beOld.Close(); err != nil {
		t.Fatalf("beOld.Close(): %v", err)
	}

	// Step 3: closed beOld still reports its last atomic size; qStale samples the closed handle
	// and rejects LeaseGrant even though activeBe (beNew) is well under quota.
	if closedSz := beOld.Size(); closedSz != oldSz {
		t.Fatalf("closed beOld.Size(): want %d, got %d", oldSz, closedSz)
	}
	leaseReq := &pb.LeaseGrantRequest{TTL: 10}
	if ok := qStale.Available(leaseReq); ok {
		t.Fatalf("stale handle after swap+Close: want Available=false (oldSz=%d + 64 >= quota=%d), got true", oldSz, quotaSwap)
	}

	// A fresh check sampling the swapped active backend succeeds.
	qFresh := storage.NewBackendQuota(lg, quotaSwap, getBackend(), "kv-fresh")
	if ok := qFresh.Available(leaseReq); !ok {
		t.Fatalf("fresh handle on new backend: want Available=true (newSz=%d + 64 < quota=%d), got false", newSz, quotaSwap)
	}

	// Also verify NewBackendQuota's negative (passthrough) and zero (2 GiB default) branches.
	qNeg := storage.NewBackendQuota(lg, -1, beOld, "kv-disabled")
	if !qNeg.Available(leaseReq) {
		t.Fatalf("negative quota (passthrough): want Available=true, got false")
	}
	qZero := storage.NewBackendQuota(lg, 0, beOld, "kv-default")
	if !qZero.Available(leaseReq) {
		t.Fatalf("zero quota (DefaultQuotaBytes=2GiB): want Available=true, got false")
	}
}
