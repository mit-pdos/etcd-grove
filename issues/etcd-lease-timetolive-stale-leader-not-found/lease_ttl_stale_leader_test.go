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

	"go.etcd.io/etcd/tests/v3/framework/e2e"
)

// TestLeaseTimeToLiveNotFoundAtStaleLeader: the leader stalls in its raft
// loop (a slow WAL write, here the existing failpoint raftBeforeSave sleeping)
// and the other members elect a new leader. A lease granted through the new
// leader is reported as not found by the stalled member, which still answers
// TimeToLive as the leader from its own lessor, although the lease was granted,
// is not expired, and the new leader reports its full TTL.
func TestLeaseTimeToLiveNotFoundAtStaleLeader(t *testing.T) {
	const (
		ttl    = 20 // seconds
		stall  = `sleep("10s")`
		margin = 0.001
	)

	e2e.BeforeTest(t)
	ctx := t.Context()

	epc, err := e2e.NewEtcdProcessCluster(ctx, t, e2e.WithClusterSize(3), e2e.WithGoFailEnabled(true))
	require.NoError(t, err)
	defer func() { require.NoError(t, epc.Close()) }()

	lead := epc.WaitLeader(t)
	var others []string
	for i, p := range epc.Procs {
		if i != lead {
			others = append(others, p.EndpointsGRPC()...)
		}
	}
	oldc := newClient(t, epc.Procs[lead].EndpointsGRPC(), e2e.ClientConfig{})
	newc := newClient(t, others, e2e.ClientConfig{})

	p := time.Now()
	t.Logf("stall the raft loop of the leader %s", epc.Procs[lead].Config().Name)
	require.NoError(t, epc.Procs[lead].Failpoints().SetupHTTP(ctx, "raftBeforeSave", stall))
	defer func() {
		require.NoError(t, epc.Procs[lead].Failpoints().DeactivateHTTP(ctx, "raftBeforeSave"))
	}()

	// Wait for a new leader among the others (a linearizable read succeeds).
	for {
		cctx, cancel := context.WithTimeout(ctx, time.Second)
		_, gerr := newc.Get(cctx, "lt/")
		cancel()
		if gerr == nil {
			break
		}
		require.Less(t, time.Since(p), 8*time.Second, "no new leader")
	}
	t.Logf("new leader elected after %v", time.Since(p))

	t0 := time.Now()
	g, err := newc.Grant(ctx, ttl)
	require.NoError(t, err)
	dl := t0.Add(time.Duration(float64(g.TTL) * (1 - margin) * float64(time.Second)))
	t.Logf("lease %x granted with TTL %d; deadline %s", g.ID, g.TTL, dl.Format(time.StampMilli))

	cctx, cancel := context.WithTimeout(ctx, 5*time.Second)
	resp, err := oldc.TimeToLive(cctx, g.ID)
	cancel()
	now := time.Now()
	if err != nil {
		// No answer from the stalled member: it reported nothing about the lease.
		t.Logf("TimeToLive at the stalled member failed: %v", err)
		return
	}
	nresp, err := newc.TimeToLive(ctx, g.ID)
	require.NoError(t, err)
	t.Logf("TimeToLive at the stalled member: TTL %d, GrantedTTL %d; at the new leader: TTL %d, GrantedTTL %d",
		resp.TTL, resp.GrantedTTL, nresp.TTL, nresp.GrantedTTL)
	if resp.GrantedTTL == 0 && now.Before(dl) {
		t.Fatalf("granted lease %x reported as not found at %s, %v before its deadline %s",
			g.ID, now.Format(time.StampMilli), dl.Sub(now), dl.Format(time.StampMilli))
	}
}
