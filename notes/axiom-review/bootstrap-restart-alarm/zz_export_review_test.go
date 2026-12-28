package etcdserver

import (
	"sort"

	"go.etcd.io/etcd/server/v3/config"
	"go.etcd.io/etcd/server/v3/storage/backend"
	"go.etcd.io/etcd/server/v3/storage/schema"
	"go.etcd.io/raft/v3/raftpb"
)

// ReviewBoot is what the review reads of bootstrap's result.
type ReviewBoot struct {
	CI, Applying, Commit, Term, SnapIdx uint64
	NEnts                               int
	Members                             []string
	Version                             string
	Alarm                               map[string]string
	Peers                               int
	be                                  backend.Backend
	close                               func()
}

func (r *ReviewBoot) Close() { r.close() }

func ReviewBootstrap(cfg config.ServerConfig) (*ReviewBoot, error) {
	b, err := bootstrap(cfg)
	if err != nil {
		return nil, err
	}
	r := &ReviewBoot{Alarm: map[string]string{}}
	r.CI = b.storage.backend.ci.ConsistentIndex()
	r.Applying, _ = b.storage.backend.ci.ConsistentApplyingIndex()
	r.Commit, r.Term = b.storage.wal.st.GetCommit(), b.storage.wal.st.GetTerm()
	r.SnapIdx = b.storage.wal.snapshot.GetMetadata().GetIndex()
	r.NEnts = len(b.storage.wal.ents)
	r.Peers = len(b.raft.peers)
	for _, m := range b.cluster.cl.Members() {
		r.Members = append(r.Members, m.ID.String()+" "+m.Name+" "+m.PeerURLs[0])
	}
	sort.Strings(r.Members)
	if v := b.cluster.cl.Version(); v != nil {
		r.Version = v.String()
	}
	tx := b.storage.backend.be.ReadTx()
	tx.RLock()
	tx.UnsafeForEach(schema.Alarm, func(k, v []byte) error { r.Alarm[string(k)] = string(v); return nil })
	tx.RUnlock()
	r.close = func() { b.storage.wal.w.Close(); b.storage.backend.be.Close() }
	return r, nil
}

var _ raftpb.Entry
