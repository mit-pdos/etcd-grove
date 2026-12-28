package memberupdatereplay

import (
	"context"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

// A rejected URL update must stay rejected after restarting from the same disk.
func TestRejectedMemberUpdateAfterRestart(t *testing.T) {
	integration.BeforeTest(t)
	cl := integration.NewCluster(t, &integration.ClusterConfig{Size: 1, UseTCP: true})
	defer cl.Terminate(t)
	cl.WaitLeader(t)
	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()

	c := cl.Client(0)
	list, err := c.MemberList(ctx)
	require.NoError(t, err)
	require.Len(t, list.Members, 1)
	taken := list.Members[0].PeerURLs
	want := []string{"http://127.0.0.1:2342"}
	add, err := c.MemberAddAsLearner(ctx, want)
	require.NoError(t, err)
	id := add.Member.ID
	_, err = c.MemberUpdate(ctx, id, taken)
	require.ErrorIs(t, err, rpctypes.ErrPeerURLExist)

	check := func(when string) {
		t.Helper()
		ml, err := cl.Client(0).MemberList(ctx)
		require.NoError(t, err)
		for _, m := range ml.Members {
			if m.ID == id {
				require.Equalf(t, want, m.PeerURLs, "%s: learner should not have the rejected URLs %v", when, taken)
				return
			}
		}
		t.Fatalf("%s: learner missing", when)
	}
	check("before restart")
	_, err = c.Put(ctx, "k", "v")
	require.NoError(t, err)
	cl.Members[0].Stop(t)
	require.NoError(t, cl.Members[0].Restart(t))
	cl.WaitLeader(t)
	check("after restart")
}
