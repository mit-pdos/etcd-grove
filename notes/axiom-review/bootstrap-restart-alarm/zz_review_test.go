package etcdserver_test

import (
	"bytes"
	"context"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"maps"
	"net"
	"net/url"
	"os"
	"path/filepath"
	"testing"
	"time"

	"go.uber.org/zap"
	"google.golang.org/protobuf/proto"

	bolt "go.etcd.io/bbolt"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/mvccpb"
	"go.etcd.io/etcd/server/v3/embed"
	"go.etcd.io/etcd/server/v3/etcdserver"
	"go.etcd.io/etcd/server/v3/lease/leasepb"
	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/etcd/server/v3/storage/wal/walpb"
	"go.etcd.io/raft/v3/raftpb"
)

// --- the Lean model, transcribed by hand from kvFold / kvMask / restModel ---

type pair struct {
	id uint64
	at int32
}
type model struct {
	alarms map[pair]bool
	kv     map[string]string
	lk     map[string]int64 // key -> lease
	leases map[int64]bool
	rev    int64
	masked int // entries the capped mask dropped
	claim  uint64
	nAl    int
}

func newModel() *model {
	return &model{alarms: map[pair]bool{}, kv: map[string]string{}, lk: map[string]int64{}, leases: map[int64]bool{}, rev: 1}
}
func hasPut(ops []*pb.RequestOp) bool {
	for _, o := range ops {
		if o.GetRequestPut() != nil {
			return true
		}
		if t := o.GetRequestTxn(); t != nil && (hasPut(t.Success) || hasPut(t.Failure)) {
			return true
		}
	}
	return false
}
func (m *model) put(p *pb.PutRequest) bool {
	if p.Lease != 0 && !m.leases[p.Lease] {
		return false
	}
	m.kv[string(p.Key)], m.lk[string(p.Key)] = string(p.Value), p.Lease
	return true
}
func (m *model) del(k string) bool {
	_, ok := m.kv[k]
	delete(m.kv, k)
	delete(m.lk, k)
	return ok
}
// all transactions of the test have no compares (Success runs) or one always false compare (Failure runs)
func (m *model) ops(t *pb.TxnRequest) bool {
	ops, ch := t.Success, false
	if len(t.Compare) > 0 {
		ops = t.Failure
	}
	for _, o := range ops {
		if p := o.GetRequestPut(); p != nil {
			ch = m.put(p) || ch
		} else if d := o.GetRequestDeleteRange(); d != nil {
			ch = m.del(string(d.Key)) || ch
		} else if x := o.GetRequestTxn(); x != nil {
			ch = m.ops(x) || ch
		}
	}
	return ch
}
func (m *model) step(e *raftpb.Entry) {
	if e.GetType() != raftpb.EntryNormal || len(e.Data) == 0 {
		return
	}
	var r pb.InternalRaftRequest
	if err := proto.Unmarshal(e.Data, &r); err != nil {
		panic(err)
	}
	capped := false
	for p := range m.alarms {
		capped = capped || p.at == 1
	}
	refused := r.Put != nil || r.LeaseGrant != nil || (r.Txn != nil && (hasPut(r.Txn.Success) || hasPut(r.Txn.Failure)))
	if capped && refused && os.Getenv("REVIEW_NOMASK") == "" {
		m.masked++
		return
	}
	ch := false
	switch {
	case r.ClusterVersionSet != nil, r.ClusterMemberAttrSet != nil:
	case r.Put != nil:
		ch = m.put(r.Put)
	case r.DeleteRange != nil:
		ch = m.del(string(r.DeleteRange.Key))
	case r.Txn != nil:
		ch = m.ops(r.Txn)
	case r.LeaseGrant != nil:
		m.leases[r.LeaseGrant.ID] = true
	case r.LeasePrimary != nil:
		m.claim++
	case r.LeaseRevoke != nil:
		id := r.LeaseRevoke.ID
		if m.leases[id] && (r.LeaseRevokeClaim == 0 || r.LeaseRevokeClaim == m.claim) {
			delete(m.leases, id)
			for k, l := range maps.Clone(m.lk) {
				if l == id {
					ch = m.del(k) || ch
				}
			}
		}
	case r.Alarm != nil:
		a := r.Alarm
		m.nAl++
		p := pair{a.MemberID, int32(a.Alarm)}
		if a.Action == pb.AlarmRequest_ACTIVATE && a.Alarm != pb.AlarmType_NONE {
			m.alarms[p] = true
		} else if a.Action == pb.AlarmRequest_DEACTIVATE {
			delete(m.alarms, p)
		}
	}
	if ch {
		m.rev++
	}
}
// alarmBk S: the keys of the bucket, encoded by hand as alarmMemEnc does (varints of the nonzero fields)
func (m *model) alarmBk() map[string]string {
	b := map[string]string{}
	for p := range m.alarms {
		var k []byte
		if p.id != 0 {
			k = binary.AppendUvarint(append(k, 8), p.id)
		}
		k = binary.AppendUvarint(append(k, 16), uint64(int64(p.at)))
		b[string(k)] = ""
	}
	return b
}

// --- the image ---

type image struct {
	ci     uint64
	alarm  map[string]string
	hasAl  bool
	kv     map[string]string
	leases map[int64]bool
	rev    int64
	raw    map[string]map[string]string
}

func readImage(t *testing.T, path string) *image {
	db, err := bolt.Open(path, 0o600, &bolt.Options{ReadOnly: true, Timeout: time.Second})
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()
	im := &image{alarm: map[string]string{}, kv: map[string]string{}, leases: map[int64]bool{}, raw: map[string]map[string]string{}, rev: 1}
	db.View(func(tx *bolt.Tx) error {
		tx.ForEach(func(n []byte, b *bolt.Bucket) error {
			c := map[string]string{}
			b.ForEach(func(k, v []byte) error { c[string(k)] = string(v); return nil })
			im.raw[string(n)] = c
			return nil
		})
		im.ci = binary.BigEndian.Uint64(tx.Bucket([]byte("meta")).Get([]byte("consistent_index")))
		b := tx.Bucket([]byte("alarm"))
		im.hasAl = b != nil
		b.ForEach(func(k, v []byte) error { im.alarm[string(k)] = string(v); return nil })
		tx.Bucket([]byte("lease")).ForEach(func(k, v []byte) error {
			var l leasepb.Lease
			if err := proto.Unmarshal(v, &l); err != nil {
				return err
			}
			im.leases[l.ID] = true
			return nil
		})
		return tx.Bucket([]byte("key")).ForEach(func(k, v []byte) error {
			if r := int64(binary.BigEndian.Uint64(k[:8])); r > im.rev {
				im.rev = r
			}
			var kv mvccpb.KeyValue
			if err := proto.Unmarshal(v, &kv); err != nil {
				return err
			}
			if len(k) == 18 {
				delete(im.kv, string(kv.Key))
			} else {
				im.kv[string(kv.Key)] = string(kv.Value)
			}
			return nil
		})
	})
	return im
}

func readLog(t *testing.T, dir string) ([]*raftpb.Entry, *raftpb.HardState) {
	w, err := wal.OpenForRead(zap.NewNop(), filepath.Join(dir, "member", "wal"), &walpb.Snapshot{Index: new(uint64(0)), Term: new(uint64(0))})
	if err != nil {
		t.Fatal(err)
	}
	defer w.Close()
	_, st, ents, err := w.ReadAll()
	if err != nil && !errors.Is(err, io.ErrUnexpectedEOF) {
		t.Fatal(err)
	}
	return ents, st
}
func modelAt(ents []*raftpb.Entry, i uint64) *model {
	m := newModel()
	for _, e := range ents {
		if e.GetIndex() <= i {
			m.step(e)
		}
	}
	return m
}
func eq(t *testing.T, what string, got, want any) {
	g, _ := json.Marshal(got)
	w, _ := json.Marshal(want)
	if !bytes.Equal(g, w) {
		if len(g) > 400 { g = g[:400] }
		if len(w) > 400 { w = w[:400] }
		t.Errorf("%s: got %s, model %s", what, g, w)
	}
}
func check(t *testing.T, name string, im *image, m *model) {
	eq(t, name+" alarm bucket", im.alarm, m.alarmBk())
	eq(t, name+" kv", im.kv, m.kv)
	eq(t, name+" rev", im.rev, m.rev)
	eq(t, name+" leases", im.leases, m.leases)
	if !im.hasAl {
		t.Errorf("%s: no alarm bucket", name)
	}
}

func ln(t *testing.T) url.URL {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	return url.URL{Scheme: "http", Host: l.Addr().String()}
}
func start(t *testing.T, dir string, peer url.URL) *embed.Etcd {
	c := embed.NewConfig()
	c.Name, c.Dir, c.LogLevel = "m", dir, "fatal"
	c.ListenPeerUrls, c.AdvertisePeerUrls = []url.URL{peer}, []url.URL{peer}
	cl := ln(t)
	c.ListenClientUrls, c.AdvertiseClientUrls = []url.URL{cl}, []url.URL{cl}
	c.InitialCluster = "m=" + peer.String()
	c.BackendBatchInterval, c.BackendBatchLimit = time.Hour, 1<<30
	c.QuotaBackendBytes = 400 << 10
	c.TickMs, c.ElectionMs = 20, 200
	e, err := embed.StartEtcd(c)
	if err != nil {
		t.Fatal(err)
	}
	select {
	case <-e.Server.ReadyNotify():
	case <-time.After(20 * time.Second):
		t.Fatal("not ready")
	}
	time.Sleep(400 * time.Millisecond) // publish, cluster version, lease-primary
	return e
}

func op(x any) *pb.RequestOp {
	switch r := x.(type) {
	case *pb.PutRequest:
		return &pb.RequestOp{Request: &pb.RequestOp_RequestPut{RequestPut: r}}
	case *pb.DeleteRangeRequest:
		return &pb.RequestOp{Request: &pb.RequestOp_RequestDeleteRange{RequestDeleteRange: r}}
	case *pb.RangeRequest:
		return &pb.RequestOp{Request: &pb.RequestOp_RequestRange{RequestRange: r}}
	case *pb.TxnRequest:
		return &pb.RequestOp{Request: &pb.RequestOp_RequestTxn{RequestTxn: r}}
	}
	panic("op")
}

func TestReviewRestartAlarm(t *testing.T) {
	root := t.TempDir()
	dir := filepath.Join(root, "live")
	peer := ln(t)
	e := start(t, dir, peer)
	s := e.Server
	ctx := context.Background()
	put := func(k, v string, l int64) func() error {
		return func() error { _, err := s.Put(ctx, &pb.PutRequest{Key: []byte(k), Value: []byte(v), Lease: l}); return err }
	}
	txn := func(r *pb.TxnRequest) func() error { return func() error { _, err := s.Txn(ctx, r); return err } }
	al := func(a pb.AlarmRequest_AlarmAction, id uint64, at pb.AlarmType) func() error {
		return func() error { _, err := s.Alarm(ctx, &pb.AlarmRequest{Action: a, MemberID: id, Alarm: at}); return err }
	}
	grant := func(id int64) func() error {
		return func() error { _, err := s.LeaseGrant(ctx, &pb.LeaseGrantRequest{ID: id, TTL: 3600}); return err }
	}
	const on, off, get = pb.AlarmRequest_ACTIVATE, pb.AlarmRequest_DEACTIVATE, pb.AlarmRequest_GET
	const none, nospace, corrupt = pb.AlarmType_NONE, pb.AlarmType_NOSPACE, pb.AlarmType_CORRUPT
	P := func(k, v string) *pb.PutRequest { return &pb.PutRequest{Key: []byte(k), Value: []byte(v)} }
	D := func(k string) *pb.DeleteRangeRequest { return &pb.DeleteRangeRequest{Key: []byte(k)} }
	R := func(k string) *pb.RangeRequest { return &pb.RangeRequest{Key: []byte(k)} }
	never := []*pb.Compare{{Result: pb.Compare_EQUAL, Target: pb.Compare_VERSION, Key: []byte("nokey"), TargetUnion: &pb.Compare_Version{Version: 99}}}
	big := string(bytes.Repeat([]byte("x"), 600<<10))
	self := uint64(s.MemberID())
	steps := []struct {
		n    string
		f    func() error
		want string // substring of the error, "" none
	}{
		{"put a", put("a", "1", 0), ""},
		{"put b", put("b", "1", 0), ""},
		{"put c", put("c", "1", 0), ""},
		{"grant 10", grant(10), ""},
		{"put leased", put("l", "1", 10), ""},
		{"activate id 0", al(on, 0, nospace), ""},
		{"refused put", put("a", "2", 0), "space"},
		{"refused grant", grant(11), "space"},
		{"txn put", txn(&pb.TxnRequest{Success: []*pb.RequestOp{op(P("a", "3"))}}), "space"},
		{"txn: put only in the branch not taken", txn(&pb.TxnRequest{Success: []*pb.RequestOp{op(D("b"))}, Failure: []*pb.RequestOp{op(P("a", "4"))}}), "space"},
		{"txn: nested put", txn(&pb.TxnRequest{Success: []*pb.RequestOp{op(D("b")), op(&pb.TxnRequest{Compare: never, Success: []*pb.RequestOp{op(P("a", "5"))}, Failure: []*pb.RequestOp{op(R("a"))}})}}), "space"},
		{"txn: deletes only, nested", txn(&pb.TxnRequest{Success: []*pb.RequestOp{op(&pb.TxnRequest{Success: []*pb.RequestOp{op(D("b"))}}), op(R("a"))}}), ""},
		{"txn: ranges only", txn(&pb.TxnRequest{Success: []*pb.RequestOp{op(R("a"))}}), ""},
		{"activate again", al(on, 0, nospace), ""},
		{"activate 7", al(on, 7, nospace), ""},
		{"activate NONE", al(on, 9, none), ""},
		{"deactivate NONE of a raised id", al(off, 7, none), ""},
		{"deactivate CORRUPT not raised", al(off, 7, corrupt), ""},
		{"deactivate 0", al(off, 0, nospace), ""},
		{"still refused put", put("a", "6", 0), "space"},
		{"delete c", func() error { _, err := s.DeleteRange(ctx, D("c")); return err }, ""},
		{"revoke 10", func() error { _, err := s.LeaseRevoke(ctx, &pb.LeaseRevokeRequest{ID: 10}); return err }, ""},
		{"max id", al(on, 1<<64-1, nospace), ""},
		{"get", al(get, 0, none), ""},
		{"deactivate max", al(off, 1<<64-1, nospace), ""},
		{"deactivate 7", al(off, 7, nospace), ""},
		{"deactivate 7 again", al(off, 7, nospace), ""},
		{"put d", put("d", "1", 0), ""},
		{"big put: applied, ErrNoSpace, alarm raised", put("big", big, 0), "space"},
		{"refused under the raised alarm", put("e", "1", 0), "space"},
		{"defrag", func() error { return s.Backend().Defrag() }, ""},
		{"deactivate self", al(off, self, nospace), ""},
		{"grant 12 over quota: applied", grant(12), "space"},
		{"refused put under it", put("e", "2", 0), "space"},
		{"deactivate self", al(off, self, nospace), ""},
		{"txn over quota: applied", txn(&pb.TxnRequest{Compare: never, Failure: []*pb.RequestOp{op(P("f", "1")), op(D("a"))}}), "space"},
	}
	copyDir := func(k int) string {
		d := filepath.Join(root, fmt.Sprintf("c%02d", k))
		if err := os.CopyFS(d, os.DirFS(dir)); err != nil {
			t.Fatal(err)
		}
		return d
	}
	var copies []string
	names := map[string]string{}
	for i, st := range steps {
		err := st.f()
		if (err == nil) != (st.want == "") || (err != nil && !bytes.Contains([]byte(err.Error()), []byte(st.want))) {
			t.Fatalf("step %d %s: %v, want %q", i, st.n, err, st.want)
		}
		if i%3 != 1 {
			s.KV().Commit() // an image at this index; the others leave the image behind the log
		}
		d := copyDir(i)
		copies = append(copies, d)
		names[d] = st.n
	}
	cfg := s.Cfg
	e.Close()
	fin, fst := readLog(t, dir)
	mf := modelAt(fin, fst.GetCommit())
	t.Logf("log of %d entries, %d alarm entries, %d masked; final alarms %v kv keys %d rev %d leases %v", len(fin), mf.nAl, mf.masked, mf.alarms, len(mf.kv), mf.rev, mf.leases)
	check(t, "stopped", readImage(t, filepath.Join(dir, "member", "snap", "db")), modelAt(fin, readImage(t, filepath.Join(dir, "member", "snap", "db")).ci))
	copies = append(copies, dir)
	names[dir] = "graceful stop"

	boot := func(name, d string, wantCI, wantSnap uint64, want map[string]string) {
		c := cfg
		c.DataDir = d
		c.Logger = zap.NewNop()
		dbf := filepath.Join(d, "member", "snap", "db")
		b, err := etcdserver.ReviewBootstrap(c)
		if err != nil {
			t.Fatalf("%s: bootstrap: %v", name, err)
		}
		eq(t, name+" bootstrap ci", b.CI, wantCI)
		eq(t, name+" bootstrap wal snapshot", b.SnapIdx, wantSnap)
		eq(t, name+" bootstrap alarm bucket", b.Alarm, want)
		if len(b.Members) != 1 || b.Peers != 0 || b.Applying != 0 {
			t.Errorf("%s: members %v peers %d applying %d", name, b.Members, b.Peers, b.Applying)
		}
		b.Close()
		_ = dbf
	}
	nb, lag := 0, 0
	for _, d := range copies {
		name := names[d]
		dbf := filepath.Join(d, "member", "snap", "db")
		im := readImage(t, dbf)
		ents, st := readLog(t, d)
		m := modelAt(ents, im.ci)
		check(t, name+" image", im, m)
		commit := st.GetCommit()
		if im.ci > commit {
			// the pre's i <= commit fails (the commit index is saved lazily): Go catches up; not this contract's
			// Pair the image with the final log instead: the crash came at the log's end, the backend's last commit at im.ci.
			wd := filepath.Join(d, "member", "wal")
			os.RemoveAll(wd)
			if err := os.CopyFS(wd, os.DirFS(filepath.Join(dir, "member", "wal"))); err != nil {
				t.Fatal(err)
			}
			lag++
		}
		boot(name, d, im.ci, 0, m.alarmBk())
		im2 := readImage(t, dbf)
		for n := range im.raw {
			if n != "meta" {
				eq(t, name+" bucket "+n+" after bootstrap", im2.raw[n], im.raw[n])
			}
		}
		nb++
		// a whole restart: the replay reaches the model of the log
		e2 := start(t, d, peer)
		e2.Server.KV().Commit()
		alarms := map[pair]bool{}
		for _, a := range e2.Server.Alarms() {
			alarms[pair{a.MemberID, int32(a.Alarm)}] = true
		}
		e2.Close()
		im3 := readImage(t, dbf)
		ents3, _ := readLog(t, d)
		m3 := modelAt(ents3, im3.ci)
		check(t, name+" after the replay", im3, m3)
		if !maps.Equal(alarms, m3.alarms) {
			t.Errorf("%s: store %v model %v", name, alarms, m3.alarms)
		}
	}
	t.Logf("%d images bootstrapped and restarted, %d of them under the final log", nb, lag)
}

// The contract's second case: the backend behind the WAL's snapshot record, the received file at it.
func TestReviewRecoverSnapDB(t *testing.T) {
	root := t.TempDir()
	dir := filepath.Join(root, "live")
	peer := ln(t)
	e := start(t, dir, peer)
	s := e.Server
	ctx := context.Background()
	s.Put(ctx, &pb.PutRequest{Key: []byte("a"), Value: []byte("1")})
	s.KV().Commit()
	old := filepath.Join(root, "old.db")
	b, _ := os.ReadFile(filepath.Join(dir, "member", "snap", "db"))
	os.WriteFile(old, b, 0o600)
	s.Alarm(ctx, &pb.AlarmRequest{Action: pb.AlarmRequest_ACTIVATE, MemberID: 5, Alarm: pb.AlarmType_NOSPACE})
	s.Put(ctx, &pb.PutRequest{Key: []byte("a"), Value: []byte("2")})
	s.KV().Commit()
	b, _ = os.ReadFile(filepath.Join(dir, "member", "snap", "db"))
	s.Alarm(ctx, &pb.AlarmRequest{Action: pb.AlarmRequest_DEACTIVATE, MemberID: 5, Alarm: pb.AlarmType_NOSPACE})
	s.Put(ctx, &pb.PutRequest{Key: []byte("a"), Value: []byte("3")})
	cfg := s.Cfg
	cfg.Logger = zap.NewNop()
	e.Close()
	snapd := filepath.Join(dir, "member", "snap")
	tmp := filepath.Join(root, "new.db")
	os.WriteFile(tmp, b, 0o600)
	im := readImage(t, tmp)
	ents, st := readLog(t, dir)
	check(t, "received image", im, modelAt(ents, im.ci))
	os.WriteFile(filepath.Join(snapd, fmt.Sprintf("%016x.snap.db", im.ci)), b, 0o600)
	o, _ := os.ReadFile(old)
	os.WriteFile(filepath.Join(snapd, "db"), o, 0o600)
	oi := readImage(t, filepath.Join(snapd, "db"))
	var term uint64
	for _, x := range ents {
		if x.GetIndex() == im.ci {
			term = x.GetTerm()
		}
	}
	w, err := wal.Open(zap.NewNop(), filepath.Join(dir, "member", "wal"), &walpb.Snapshot{Index: new(uint64(0)), Term: new(uint64(0))})
	if err != nil {
		t.Fatal(err)
	}
	if _, _, _, err = w.ReadAll(); err != nil {
		t.Fatal(err)
	}
	if err = w.SaveSnapshot(&walpb.Snapshot{Index: new(im.ci), Term: new(term), ConfState: &raftpb.ConfState{Voters: []uint64{uint64(s.MemberID())}}}); err != nil {
		t.Fatal(err)
	}
	w.Save(st, nil)
	w.Close()
	r, err := etcdserver.ReviewBootstrap(cfg)
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("old db at %d alarms %v; recovered ci %d wal snapshot %d alarms %x commit %d", oi.ci, oi.alarm, r.CI, r.SnapIdx, r.Alarm, r.Commit)
	eq(t, "ci", r.CI, im.ci)
	eq(t, "snap", r.SnapIdx, im.ci)
	eq(t, "alarm", r.Alarm, modelAt(ents, im.ci).alarmBk())
	r.Close()
	e = start(t, dir, peer)
	if n := len(e.Server.Alarms()); n != 0 {
		t.Errorf("%d alarms after the replay of the deactivation", n)
	}
	e.Server.KV().Commit()
	e.Close()
	im = readImage(t, filepath.Join(snapd, "db"))
	eq(t, "a", im.kv["a"], "3")
}
