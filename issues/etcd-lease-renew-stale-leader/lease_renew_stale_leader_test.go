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

//go:build !cluster_proxy

package e2e

import (
	"context"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/tests/v3/framework/e2e"
)

// TestLeaseRenewAcknowledgedByStaleLeader: the leader and one follower of a
// five-member cluster stall in their raft loops (a slow WAL write, here the
// existing failpoint raftBeforeSave sleeping), and the other three elect a new
// leader. A keep-alive sent to the stalled follower after the election is
// forwarded to the member it still believes to be the leader. That member's
// lease handler renews the lease in its own lessor, which is still primary
// because its raft loop has not processed the election, and acknowledges the
// lease's full TTL. The new leader never sees the renewal and revokes the lease
// when the expiry it set at its election passes: the key disappears before
// sendTime + TTL*(1-margin), sendTime read before the keep-alive was sent.
func TestLeaseRenewAcknowledgedByStaleLeader(t *testing.T) {
	const (
		ttl    = 20 // seconds
		stall  = `sleep("15s")`
		margin = 0.001
	)

	e2e.BeforeTest(t)
	ctx := t.Context()

	epc, err := e2e.NewEtcdProcessCluster(ctx, t, e2e.WithClusterSize(5), e2e.WithGoFailEnabled(true))
	require.NoError(t, err)
	defer func() { require.NoError(t, epc.Close()) }()

	lead := epc.WaitLeader(t)
	fol := (lead + 1) % len(epc.Procs)
	var others []string
	for i, p := range epc.Procs {
		if i != lead && i != fol {
			others = append(others, p.EndpointsGRPC()...)
		}
	}
	folc := newClient(t, epc.Procs[fol].EndpointsGRPC(), e2e.ClientConfig{})
	newc := newClient(t, others, e2e.ClientConfig{})

	g, err := newc.Grant(ctx, ttl)
	require.NoError(t, err)
	key := "lt/renew"
	_, err = newc.Put(ctx, key, "v", clientv3.WithLease(g.ID))
	require.NoError(t, err)

	p := time.Now()
	t.Logf("stall the raft loops of the leader %s and the follower %s",
		epc.Procs[lead].Config().Name, epc.Procs[fol].Config().Name)
	for _, i := range []int{lead, fol} {
		require.NoError(t, epc.Procs[i].Failpoints().SetupHTTP(ctx, "raftBeforeSave", stall))
	}

	// Wait for a new leader among the other three (a linearizable read succeeds).
	for {
		cctx, cancel := context.WithTimeout(ctx, time.Second)
		_, gerr := newc.Get(cctx, key)
		cancel()
		if gerr == nil {
			break
		}
		require.Less(t, time.Since(p), 10*time.Second, "no new leader")
	}
	t.Logf("new leader elected after %v", time.Since(p))
	time.Sleep(time.Until(p.Add(8 * time.Second)))

	t0 := time.Now()
	cctx, cancel := context.WithTimeout(ctx, 5*time.Second)
	resp, err := folc.KeepAliveOnce(cctx, g.ID)
	cancel()
	for _, i := range []int{lead, fol} {
		require.NoError(t, epc.Procs[i].Failpoints().DeactivateHTTP(ctx, "raftBeforeSave"))
	}
	if err != nil {
		// Not acknowledged: the client was promised nothing.
		t.Logf("keep-alive sent at +%v not acknowledged: %v", t0.Sub(p), err)
		return
	}
	require.Positive(t, resp.TTL)
	dl := t0.Add(time.Duration(float64(resp.TTL) * (1 - margin) * float64(time.Second)))
	t.Logf("keep-alive sent at +%v acknowledged with TTL %d; deadline %s",
		t0.Sub(p), resp.TTL, dl.Format(time.StampMilli))

	for time.Now().Before(dl) {
		cctx, cancel := context.WithTimeout(ctx, time.Second)
		gresp, gerr := newc.Get(cctx, key)
		cancel()
		now := time.Now()
		if gerr == nil && len(gresp.Kvs) == 0 && now.Before(dl) {
			t.Fatalf("key %s seen gone at %s, %v before its lease's deadline %s",
				key, now.Format(time.StampMilli), dl.Sub(now), dl.Format(time.StampMilli))
		}
		time.Sleep(100 * time.Millisecond)
	}
}
