package storagedowngrade

import (
	"strings"
	"testing"

	"github.com/Masterminds/semver/v3"
	"go.uber.org/zap"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/pkg/v3/pbutil"
	betesting "go.etcd.io/etcd/server/v3/storage/backend/testing"
	"go.etcd.io/etcd/server/v3/storage/schema"
	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/etcd/server/v3/storage/wal/walpb"
	"go.etcd.io/raft/v3/raftpb"
)

// migrate calls schema.UnsafeMigrate as the storage version's monitor does for the cluster version 3.0.1 (the target
// is its major and minor with patch 0), on a backend that stores the storage version `stored` and a WAL whose one
// entry lists the alarms of a type this etcd does not know. It returns the panic, or nil, and the error.
func migrate(t *testing.T, stored string) (panicked any, err error) {
	lg := zap.NewNop()
	w, err := wal.Create(lg, t.TempDir()+"/wal", nil)
	if err != nil {
		t.Fatal(err)
	}
	defer w.Close()
	req := &pb.InternalRaftRequest{
		Header: &pb.RequestHeader{ID: 1},
		Alarm:  &pb.AlarmRequest{Action: pb.AlarmRequest_GET, Alarm: pb.AlarmType(99)},
	}
	index, term := uint64(1), uint64(1)
	ent := &raftpb.Entry{Type: raftpb.EntryNormal.Enum(), Index: &index, Term: &term, Data: pbutil.MustMarshalMessage(req)}
	if err := w.Save(&raftpb.HardState{Term: &term, Commit: &index}, []*raftpb.Entry{ent}); err != nil {
		t.Fatal(err)
	}
	r, err := w.Reopen(lg, &walpb.Snapshot{})
	if err != nil {
		t.Fatal(err)
	}
	defer r.Close()
	ver, err := wal.ReadWALVersion(r)
	if err != nil {
		t.Fatal(err)
	}

	be, _ := betesting.NewDefaultTmpBackend(t)
	defer betesting.Close(t, be)
	tx := be.BatchTx()
	tx.Lock()
	defer tx.Unlock()
	schema.UnsafeCreateMetaBucket(tx)
	// A raw put: schema.UnsafeSetStorageVersion, the only writer in etcd (etcdutl's migrate included), drops the patch.
	tx.UnsafePut(schema.Meta, schema.MetaStorageVersionName, []byte(stored))
	if got := schema.UnsafeReadStorageVersion(tx); got == nil || got.String() != stored {
		t.Fatalf("stored %v, not %s", got, stored)
	}

	cv := semver.MustParse("3.0.1")
	target := *semver.New(cv.Major(), cv.Minor(), 0, "", "")
	defer func() { panicked = recover() }()
	return nil, schema.UnsafeMigrate(lg, tx, ver, target)
}

// TestStoredPatchReachesWAL: why the bound on the stored storage version (`storageVersionOk`) covers every version and
// not only this server's own: a stored (hand-written) 3.0.5 is above the target 3.0.0 although the plan between them is empty, so
// UnsafeMigrate reads the WAL and panics on the unknown enum value.
func TestStoredPatchReachesWAL(t *testing.T) {
	p, err := migrate(t, "3.0.5")
	if p == nil {
		t.Fatalf("no panic; error %v", err)
	}
	e, ok := p.(error)
	s, _ := p.(string)
	if ok {
		s = e.Error()
	}
	if !strings.Contains(s, "could not visit EnumNumber [99]") {
		t.Fatalf("another panic: %v", p)
	}
}

// TestStoredPatchZeroSkipsWAL is the control: with patch 0 stored, the same WAL is not read.
func TestStoredPatchZeroSkipsWAL(t *testing.T) {
	if p, err := migrate(t, "3.0.0"); p != nil || err != nil {
		t.Fatalf("panic %v, error %v", p, err)
	}
}
