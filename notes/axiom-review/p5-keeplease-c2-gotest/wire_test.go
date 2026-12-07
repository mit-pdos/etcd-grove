// Package wirecheck: non-author Go check of P5's wire fact (kvscw c2rev, 2026-12-06).
//
// Claim under review: every txn op applied with IgnoreLease carries wire Lease == 0,
// whatever path the request took (gRPC, the in-process v3client adapter, the gRPC
// gateway, a follower forwarding to the leader, WAL replay after a restart).
package wirecheck

import (
	"bytes"
	"context"
	"encoding/base64"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/url"

	"path/filepath"
	"strings"
	"testing"
	"time"

	"go.uber.org/zap"
	"google.golang.org/protobuf/proto"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/embed"
	"go.etcd.io/etcd/server/v3/etcdserver"
	"go.etcd.io/etcd/server/v3/etcdserver/api/v3client"
	"go.etcd.io/etcd/server/v3/etcdserver/api/v3rpc"
	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/etcd/server/v3/storage/wal/walpb"
	"go.etcd.io/etcd/tests/v3/framework/integration"
	"go.etcd.io/raft/v3/raftpb"
)

const key = "k"

// badPut: IgnoreLease with a non-zero lease.
func badPut(l int64) *pb.RequestOp {
	return &pb.RequestOp{Request: &pb.RequestOp_RequestPut{RequestPut: &pb.PutRequest{
		Key: []byte(key), Value: []byte("bad"), Lease: l, IgnoreLease: true}}}
}

func nested(op *pb.RequestOp, depth int) *pb.RequestOp {
	for i := 0; i < depth; i++ {
		op = &pb.RequestOp{Request: &pb.RequestOp_RequestTxn{RequestTxn: &pb.TxnRequest{Success: []*pb.RequestOp{op}}}}
	}
	return op
}

// shapes: the bad put at the top of Success, at the top of Failure (compare false),
// nested 1 and 3 deep, nested in the Failure branch of a nested txn, and after a good op.
func shapes(l int64) map[string]*pb.TxnRequest {
	falseCmp := []*pb.Compare{{Key: []byte(key), Target: pb.Compare_VERSION, Result: pb.Compare_EQUAL,
		TargetUnion: &pb.Compare_Version{Version: 1 << 40}}}
	good := &pb.RequestOp{Request: &pb.RequestOp_RequestRange{RequestRange: &pb.RangeRequest{Key: []byte(key)}}}
	return map[string]*pb.TxnRequest{
		"success":       {Success: []*pb.RequestOp{badPut(l)}},
		"failure":       {Compare: falseCmp, Failure: []*pb.RequestOp{badPut(l)}},
		"nested1":       {Success: []*pb.RequestOp{nested(badPut(l), 1)}},
		"nested3":       {Success: []*pb.RequestOp{nested(badPut(l), 3)}},
		"nestedFailure": {Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestTxn{RequestTxn: &pb.TxnRequest{Compare: falseCmp, Failure: []*pb.RequestOp{badPut(l)}}}}}},
		"afterGood":     {Success: []*pb.RequestOp{good, badPut(l)}},
	}
}

// clientOps: the same shapes built with clientv3's public Op API.
func clientOps(l clientv3.LeaseID) map[string]func(clientv3.KV) error {
	bad := clientv3.OpPut(key, "bad", clientv3.WithLease(l), clientv3.WithIgnoreLease())
	falseCmp := clientv3.Compare(clientv3.Version(key), "=", 1<<40)
	return map[string]func(clientv3.KV) error{
		"success": func(kv clientv3.KV) error { _, err := kv.Txn(context.TODO()).Then(bad).Commit(); return err },
		"failure": func(kv clientv3.KV) error {
			_, err := kv.Txn(context.TODO()).If(falseCmp).Else(bad).Commit()
			return err
		},
		"nested1": func(kv clientv3.KV) error {
			_, err := kv.Txn(context.TODO()).Then(clientv3.OpTxn(nil, []clientv3.Op{bad}, nil)).Commit()
			return err
		},
		"nested3": func(kv clientv3.KV) error {
			op := clientv3.OpTxn(nil, []clientv3.Op{clientv3.OpTxn(nil, []clientv3.Op{clientv3.OpTxn(nil, []clientv3.Op{bad}, nil)}, nil)}, nil)
			_, err := kv.Txn(context.TODO()).Then(op).Commit()
			return err
		},
		"nestedFailure": func(kv clientv3.KV) error {
			_, err := kv.Txn(context.TODO()).Then(clientv3.OpTxn([]clientv3.Cmp{falseCmp}, nil, []clientv3.Op{bad})).Commit()
			return err
		},
		// kv.Do(OpPut) is a plain Put, not a Txn: covered for completeness (rqOk's put arm).
		"plainPut": func(kv clientv3.KV) error { _, err := kv.Do(context.TODO(), bad); return err },
	}
}

func isLeaseProvided(err error) bool {
	return err != nil && strings.Contains(err.Error(), rpctypes.ErrLeaseProvided.Error())
}

// --- WAL scan -----------------------------------------------------------------

type walStats struct {
	normal, txns, keepPuts, keepPutsLease0, badPuts int
}

func scanOps(ops []*pb.RequestOp, s *walStats) {
	for _, op := range ops {
		if p := op.GetRequestPut(); p != nil && p.IgnoreLease {
			s.keepPuts++
			if p.Lease != 0 {
				s.badPuts++
			} else {
				s.keepPutsLease0++
			}
		}
		if t := op.GetRequestTxn(); t != nil {
			scanOps(t.Success, s)
			scanOps(t.Failure, s)
		}
	}
}

func scanWAL(t *testing.T, dataDir string) walStats {
	walDir := filepath.Join(dataDir, "member", "wal")
	w, err := wal.OpenForRead(zap.NewNop(), walDir, &walpb.Snapshot{})
	if err != nil {
		t.Fatalf("OpenForRead %s: %v", walDir, err)
	}
	defer w.Close()
	_, _, ents, err := w.ReadAll()
	if err != nil {
		t.Fatalf("ReadAll: %v", err)
	}
	var s walStats
	for _, e := range ents {
		if e.GetType() != raftpb.EntryNormal || len(e.GetData()) == 0 {
			continue
		}
		s.normal++
		var r pb.InternalRaftRequest
		if err := proto.Unmarshal(e.GetData(), &r); err != nil {
			t.Fatalf("unmarshal entry %d: %v", e.GetIndex(), err)
		}
		if r.Put != nil && r.Put.IgnoreLease {
			s.keepPuts++
			if r.Put.Lease != 0 {
				s.badPuts++
			} else {
				s.keepPutsLease0++
			}
		}
		if r.Txn != nil {
			s.txns++
			scanOps(r.Txn.Success, &s)
			scanOps(r.Txn.Failure, &s)
		}
	}
	return s
}

// --- test 1: a 3-member cluster, every client path at every member ------------

func TestClientPathsRefuseBeforeProposal(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 3})
	for _, m := range clus.Members {
		m.KeepDataDirTerminate = true
	}
	defer clus.Terminate(t)
	lead := clus.WaitLeader(t)
	cli := clus.Client(lead)
	ctx := context.Background()

	lg, err := cli.Grant(ctx, 600)
	if err != nil {
		t.Fatal(err)
	}
	L := lg.ID
	if _, err := cli.Put(ctx, key, "v0", clientv3.WithLease(L)); err != nil {
		t.Fatal(err)
	}
	// let every member apply it
	for i := range clus.Members {
		if _, err := clus.Client(i).Get(ctx, key); err != nil {
			t.Fatal(err)
		}
	}
	revBefore := clus.Members[lead].Server.KV().Rev()

	refused := 0
	for i, m := range clus.Members {
		role := "follower"
		if i == lead {
			role = "leader"
		}
		for _, l := range []int64{int64(L), 0x7fff_0000_1234} { // an existing lease and a missing one
			// (1) clientv3 over gRPC, (2) the in-process v3client adapter (v3lock/v3election/gateway-in-proc users)
			inproc := v3client.New(m.Server)
			for pname, kv := range map[string]clientv3.KV{"grpc-clientv3": clus.Client(i).KV, "v3client-inproc": inproc.KV} {
				for sname, f := range clientOps(clientv3.LeaseID(l)) {
					err := f(kv)
					if !isLeaseProvided(err) {
						t.Errorf("%s %s %s lease=%x: want ErrLeaseProvided, got %v", role, pname, sname, l, err)
					} else {
						refused++
					}
				}
			}
			inproc.Close()
			// (3) raw gRPC KVClient (no clientv3 Op construction), (4) the handler v3rpc registers, called directly
			raw := pb.NewKVClient(clus.Client(i).ActiveConnection())
			qkv := v3rpc.NewQuotaKVServer(m.Server)
			for sname, req := range shapes(l) {
				_, err := raw.Txn(ctx, req)
				if !isLeaseProvided(err) {
					t.Errorf("%s raw-grpc %s lease=%x: want ErrLeaseProvided, got %v", role, sname, l, err)
				} else {
					refused++
				}
				_, err = qkv.Txn(ctx, proto.Clone(req).(*pb.TxnRequest))
				if !isLeaseProvided(err) {
					t.Errorf("%s quotaKVServer %s lease=%x: want ErrLeaseProvided, got %v", role, sname, l, err)
				} else {
					refused++
				}
			}
		}
	}
	t.Logf("refused before proposal: %d requests", refused)

	// The admitted op: keep-lease put at wire lease 0, proposed at a follower, inside a nested txn.
	fol := (lead + 1) % 3
	keep := clientv3.OpPut(key, "kept", clientv3.WithIgnoreLease())
	if _, err := clus.Client(fol).Txn(ctx).Then(clientv3.OpTxn(nil, []clientv3.Op{keep}, nil)).Commit(); err != nil {
		t.Fatalf("keep-lease put at lease 0 from a follower: %v", err)
	}
	gr, err := clus.Client(lead).Get(ctx, key)
	if err != nil || len(gr.Kvs) != 1 || string(gr.Kvs[0].Value) != "kept" || gr.Kvs[0].Lease != int64(L) {
		t.Fatalf("after keep-lease put: %+v %v", gr, err)
	}
	if rev := clus.Members[lead].Server.KV().Rev(); rev != revBefore+1 {
		t.Fatalf("revision moved by %d, want 1 (only the admitted put)", rev-revBefore)
	}

	// Restart a follower: it replays its WAL (entries proposed at all three members).
	m := clus.Members[fol]
	m.Stop(t)
	st := scanWAL(t, m.DataDir)
	t.Logf("follower WAL before restart: %+v", st)
	if err := m.Restart(t); err != nil {
		t.Fatal(err)
	}
	clus.WaitLeader(t)
	gr, err = clus.Client(fol).Get(ctx, key, clientv3.WithSerializable())
	if err != nil || len(gr.Kvs) != 1 || string(gr.Kvs[0].Value) != "kept" || gr.Kvs[0].Lease != int64(L) {
		t.Fatalf("after replay at the follower: %+v %v", gr, err)
	}

	for i, mm := range clus.Members {
		mm.Stop(t)
		s := scanWAL(t, mm.DataDir)
		t.Logf("member %d WAL: %+v", i, s)
		if s.badPuts != 0 {
			t.Errorf("member %d WAL holds %d keep-lease puts with a non-zero lease", i, s.badPuts)
		}
		if s.keepPutsLease0 != 1 {
			t.Errorf("member %d WAL: %d keep-lease puts at lease 0, want 1", i, s.keepPutsLease0)
		}
	}
}

// --- test 2: the gRPC gateway (HTTP/JSON) of an embedded member ------------------

func TestGatewayRefuses(t *testing.T) {
	cfg := embed.NewConfig()
	cfg.Dir = t.TempDir()
	cfg.Logger = "zap"
	cfg.LogLevel = "error"
	cu, _ := url.Parse("http://127.0.0.1:23791")
	pu, _ := url.Parse("http://127.0.0.1:23801")
	cfg.ListenClientUrls, cfg.AdvertiseClientUrls = []url.URL{*cu}, []url.URL{*cu}
	cfg.ListenPeerUrls, cfg.AdvertisePeerUrls = []url.URL{*pu}, []url.URL{*pu}
	cfg.InitialCluster = cfg.Name + "=" + pu.String()
	e, err := embed.StartEtcd(cfg)
	if err != nil {
		t.Fatal(err)
	}
	defer e.Close()
	select {
	case <-e.Server.ReadyNotify():
	case <-time.After(20 * time.Second):
		t.Fatal("not ready")
	}
	ctx := context.Background()
	cli := v3client.New(e.Server)
	defer cli.Close()
	lg, err := cli.Grant(ctx, 600)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := cli.Put(ctx, key, "v0", clientv3.WithLease(lg.ID)); err != nil {
		t.Fatal(err)
	}
	rev0 := e.Server.KV().Rev()
	b64 := func(s string) string { return base64.StdEncoding.EncodeToString([]byte(s)) }
	put := map[string]any{"request_put": map[string]any{"key": b64(key), "value": b64("bad"),
		"lease": fmt.Sprint(int64(lg.ID)), "ignore_lease": true}}
	bodies := map[string]any{
		"success": map[string]any{"success": []any{put}},
		"nested":  map[string]any{"success": []any{map[string]any{"request_txn": map[string]any{"success": []any{put}}}}},
	}
	for name, b := range bodies {
		js, _ := json.Marshal(b)
		resp, err := http.Post(cu.String()+"/v3/kv/txn", "application/json", bytes.NewReader(js))
		if err != nil {
			t.Fatal(err)
		}
		out, _ := io.ReadAll(resp.Body)
		resp.Body.Close()
		t.Logf("gateway %s: HTTP %d %s", name, resp.StatusCode, out)
		if resp.StatusCode == 200 || !strings.Contains(string(out), "lease is provided") {
			t.Errorf("gateway %s: not refused: %d %s", name, resp.StatusCode, out)
		}
	}
	// control: the gateway does carry the fields (lease 0 keep-lease put succeeds)
	okPut := map[string]any{"success": []any{map[string]any{"request_put": map[string]any{"key": b64(key), "value": b64("kept"), "ignore_lease": true}}}}
	js, _ := json.Marshal(okPut)
	resp, err := http.Post(cu.String()+"/v3/kv/txn", "application/json", bytes.NewReader(js))
	if err != nil {
		t.Fatal(err)
	}
	out, _ := io.ReadAll(resp.Body)
	resp.Body.Close()
	if resp.StatusCode != 200 {
		t.Fatalf("gateway control: %d %s", resp.StatusCode, out)
	}
	if rev := e.Server.KV().Rev(); rev != rev0+1 {
		t.Fatalf("revision moved by %d, want 1", rev-rev0)
	}
}

// --- test 3: positive control. Bypassing the v3rpc check (calling the exported
// (*EtcdServer).Txn, which etcd itself calls only from kvServer.Txn) does propose and
// apply such a put, and Go's apply then looks the wire lease up: the scanner sees it,
// and the outcome depends on the wire lease (the model's divergence if it got there).

func TestBypassControl(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 1})
	m := clus.Members[0]
	m.KeepDataDirTerminate = true
	defer clus.Terminate(t)
	ctx := context.Background()
	cli := clus.Client(0)
	lg, err := cli.Grant(ctx, 600)
	if err != nil {
		t.Fatal(err)
	}
	lg2, err := cli.Grant(ctx, 600)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := cli.Put(ctx, key, "v0", clientv3.WithLease(lg.ID)); err != nil {
		t.Fatal(err)
	}
	var s *etcdserver.EtcdServer = m.Server
	// existing other lease: applied, and the key keeps its OWN lease (lg), not lg2
	_, err = s.Txn(ctx, &pb.TxnRequest{Success: []*pb.RequestOp{badPut(int64(lg2.ID))}})
	t.Logf("bypass, existing lease: err=%v", err)
	gr, _ := cli.Get(ctx, key)
	t.Logf("bypass, existing lease: key %+v (own lease %d, wire lease %d)", gr.Kvs[0], lg.ID, lg2.ID)
	if gr.Kvs[0].Lease != int64(lg.ID) {
		t.Errorf("bypass: key did not keep its own lease")
	}
	// missing lease: Go's apply refuses with ErrLeaseNotFound, though the same keep-lease
	// put at wire lease 0 succeeds: the outcome is not a function of the state alone.
	_, err = s.Txn(ctx, &pb.TxnRequest{Success: []*pb.RequestOp{badPut(0x7fff_0000_1234)}})
	t.Logf("bypass, missing lease: err=%v", err)
	if err == nil || !strings.Contains(err.Error(), "lease not found") {
		t.Errorf("bypass, missing lease: want lease not found, got %v", err)
	}
	m.Stop(t)
	st := scanWAL(t, m.DataDir)
	t.Logf("bypass WAL: %+v", st)
	if st.badPuts != 2 {
		t.Errorf("scanner sees %d bad puts in the WAL, want 2 (it must detect them)", st.badPuts)
	}

}

// --- test 4: the admitted ops' Go step (what the widened txnPlainK claims) -------

func TestAdmittedStep(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 1})
	defer clus.Terminate(t)
	ctx := context.Background()
	cli := clus.Client(0)
	lg, err := cli.Grant(ctx, 600)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := cli.Put(ctx, key, "v0", clientv3.WithLease(lg.ID)); err != nil {
		t.Fatal(err)
	}
	rev0 := clus.Members[0].Server.KV().Rev()
	// keep value and lease (putIgnVal _ none with IgnoreLease): a new revision, same value and lease
	if _, err := cli.Txn(ctx).Then(clientv3.OpPut(key, "", clientv3.WithIgnoreValue(), clientv3.WithIgnoreLease())).Commit(); err != nil {
		t.Fatal(err)
	}
	gr, _ := cli.Get(ctx, key)
	if string(gr.Kvs[0].Value) != "v0" || gr.Kvs[0].Lease != int64(lg.ID) || gr.Header.Revision != rev0+1 {
		t.Fatalf("ignore value+lease: %+v", gr.Kvs[0])
	}
	// IgnoreValue at lease 0 (putIgnVal _ (some 0)): detaches the lease
	if _, err := cli.Txn(ctx).Then(clientv3.OpPut(key, "", clientv3.WithIgnoreValue())).Commit(); err != nil {
		t.Fatal(err)
	}
	gr, _ = cli.Get(ctx, key)
	if string(gr.Kvs[0].Value) != "v0" || gr.Kvs[0].Lease != 0 {
		t.Fatalf("ignore value, lease 0: %+v", gr.Kvs[0])
	}
	// keep-lease on a missing key, after a good put in the same txn: whole txn refused, nothing written
	rev1 := clus.Members[0].Server.KV().Rev()
	_, err = cli.Txn(ctx).Then(clientv3.OpPut("other", "x"), clientv3.OpPut("missing", "x", clientv3.WithIgnoreLease())).Commit()
	t.Logf("keep-lease on a missing key: %v", err)
	if err == nil || !strings.Contains(err.Error(), "key not found") {
		t.Fatalf("want key not found, got %v", err)
	}
	if rev := clus.Members[0].Server.KV().Rev(); rev != rev1 {
		t.Fatalf("refused txn moved the revision")
	}
}
