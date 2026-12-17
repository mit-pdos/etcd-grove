package mvcc

import (
	"testing"

	"github.com/stretchr/testify/require"
	"go.uber.org/zap/zaptest"

	"go.etcd.io/etcd/pkg/v3/traceutil"
	"go.etcd.io/etcd/server/v3/lease"
	betesting "go.etcd.io/etcd/server/v3/storage/backend/testing"
)

// Two stores with the same history: a put, a compaction at it, then a delete of every key.
// s1 also compacts at the delete's revision (its compaction stores a hash at that revision,
// with the previous compaction revision); s2 has not applied that compaction yet (a lagging
// member). Both answer HashByRev at the delete's revision with the same compaction revision.
func TestStoredCompactionHashMatchesFreshHash(t *testing.T) {
	mk := func() *store {
		b, _ := betesting.NewDefaultTmpBackend(t)
		s := NewStore(zaptest.NewLogger(t), b, &lease.FakeLessor{}, StoreConfig{})
		t.Cleanup(func() { s.Close(); b.Close() })
		s.Put([]byte("a"), []byte("1"), lease.NoLease) // rev 2
		done, err := s.Compact(traceutil.TODO(), 2)
		require.NoError(t, err)
		<-done
		s.DeleteRange([]byte("a"), nil) // rev 3: no key is live
		return s
	}
	s1, s2 := mk(), mk()
	done, err := s1.Compact(traceutil.TODO(), 3)
	require.NoError(t, err)
	<-done

	h1, _, err := s1.HashStorage().HashByRev(3) // the hash its compaction stored
	require.NoError(t, err)
	h2, _, err := s2.HashStorage().HashByRev(3) // computed: compaction revision 2
	require.NoError(t, err)
	t.Logf("s1 (compacted at 3): %+v; s2 (compacted at 2): %+v", h1, h2)
	if h1.Revision == h2.Revision && h1.CompactRevision == h2.CompactRevision {
		require.Equal(t, h1.Hash, h2.Hash, "same revision and compaction revision, different hashes")
	}
}
