package readproxy

import (
	"context"
	"fmt"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
	"time"

	"github.com/anishathalye/porcupine"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/etcdserver/api/v3rpc"
	"go.etcd.io/etcd/server/v3/proxy/grpcproxy"
	"go.uber.org/zap"
	"google.golang.org/grpc"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/client"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/kvremote"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/txnwork"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

func testMember(t *testing.T) (net.Listener, net.Listener, func(*grpc.Server, net.Listener)) {
	t.Helper()
	listen := func() net.Listener {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { l.Close() })
		return l
	}
	member, proxy := listen(), listen()
	name := fmt.Sprintf("kvproxy%d", os.Getpid())
	// Keep the preallocated WAL and backend on the test filesystem.
	// Cleanup runs after the member stops. Never replace an existing area.
	for _, dir := range []string{walarea.Area(name), walarea.DataDir(name)} {
		if err := os.MkdirAll(filepath.Dir(dir), 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.Symlink(t.TempDir(), dir); err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() {
			if err := os.Remove(dir); err != nil {
				t.Error(err)
			}
		})
	}
	s, err := etcdstart.StartServer(name, listen().Addr().String(), member.Addr().String(), zap.NewNop())
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(s.Stop)
	serve := func(gs *grpc.Server, l net.Listener) {
		t.Cleanup(gs.Stop)
		go gs.Serve(l)
	}
	serve(v3rpc.Server(s, nil, nil), member)
	return member, proxy, serve
}

// TestKVProxy runs a direct client and a proxied one against the same member.
// A serializable control read probes the cache outside the checked history.
func TestKVProxy(t *testing.T) {
	member, proxy, serve := testMember(t)
	client := func(l net.Listener) *clientv3.Client {
		c, err := etcdstart.NewClient(l.Addr().String(), zap.NewNop())
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { c.Close() })
		return c
	}
	kv, _ := grpcproxy.NewKvProxy(client(member))
	gs := grpc.NewServer()
	pb.RegisterKVServer(gs, kv)
	serve(gs, proxy)
	raw := client(proxy)
	clients := []*clientv3.Client{client(member), client(member)}
	clients[1].KV = &readProxy{KV: clients[1].KV, reads: raw.KV}
	for i, c := range clients {
		c.KV = kvremote.Ordered(i, c.KV)
	}
	var history []porcupine.Operation
	call := func(i int, in txnwork.Input, fail int) txnwork.Output {
		t.Helper()
		out := txnwork.Call(clients[i], in).(txnwork.Output)
		if out.Err || out.Fail != fail {
			t.Fatalf("client %d input %+v returned %+v, expected refusal %d", i, in, out, fail)
		}
		n := int64(len(history)) * 2
		history = append(history, porcupine.Operation{ClientId: i, Input: in, Call: n, Output: out, Return: n + 1})
		return out
	}
	key := txnwork.Keys()[0]
	put := txnwork.Input{Kind: txnwork.KPut, Key: key, Val: "first"}
	get := txnwork.Input{Kind: txnwork.KRange, Key: key}
	call(1, put, 0)
	before := call(1, get, 0)
	put.Val, put.Prev = "second", true
	call(0, put, 0)
	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
	defer cancel()
	cached, err := raw.Get(ctx, kvremote.Namespace+key, clientv3.WithSerializable())
	if err != nil {
		t.Fatal(err)
	}
	if len(cached.Kvs) != 1 || string(cached.Kvs[0].Value) != "first" || cached.Header.Revision != before.Rev {
		t.Fatalf("cache control did not return the primed revision %d: %v", before.Rev, cached)
	}
	// The same range, both inside a nested transaction and on its own,
	// must reach the newer state despite the cache hit above.
	tx := txnwork.Input{Kind: txnwork.KTxn,
		Cmps: []txnwork.Cmp{{Kind: txnwork.CValue, Key: key, Val: "second"}},
		Then: []txnwork.TOp{{Kind: txnwork.TTxn, Sub: 0}},
		Subs: []txnwork.Node{{Then: []txnwork.TOp{{Kind: txnwork.TRange, Key: key}}}}}
	call(1, tx, 0)
	rangeIndex := len(history)
	call(1, get, 0)
	call(1, txnwork.Input{Kind: txnwork.KDel, Key: key, Prev: true}, 0)
	call(1, txnwork.Input{Kind: txnwork.KPut, Key: key, Ign: txnwork.IgnValue}, txnwork.FKeyNotFound)
	call(0, get, 0)
	if !porcupine.CheckOperations(txnwork.Model(), history) {
		t.Fatalf("illegal history: %+v", history)
	}
	// Substituting the stale answer for the default read must fail the same checker.
	history[rangeIndex].Output = before
	if porcupine.CheckOperations(txnwork.Model(), history) {
		t.Fatal("checker accepted the cached answer as a linearizable read")
	}
}

func TestProxyDispatch(t *testing.T) {
	for c := range 2 {
		member := &revKV{revs: []int64{3, 4}}
		proxy := &revKV{revs: []int64{2}}
		kv := kvremote.Ordered(c, &readProxy{KV: member, reads: proxy})
		if _, err := kv.Get(t.Context(), "linear"); err != nil {
			t.Fatal(err)
		}
		if _, err := kv.Get(t.Context(), "serial", clientv3.WithSerializable()); err != nil {
			t.Fatal(err)
		}
		_, err := kv.Txn(t.Context()).If(clientv3.Compare(clientv3.Version("txn"), "=", 0)).Then(clientv3.OpGet("inside")).Commit()
		if err != nil {
			t.Fatal(err)
		}
		if len(proxy.keys) != 1 || proxy.keys[0] != kvremote.Namespace+"linear" || len(member.keys) != 2 ||
			member.keys[0] != kvremote.Namespace+"serial" || member.keys[1] != kvremote.Namespace+"txn" {
			t.Fatalf("client %d member %v proxy %v", c, member.keys, proxy.keys)
		}
	}
}

// revKV is a clientv3.KV whose Do answers the next of revs as a get's or a transaction's header
// revision, and records the keys it was sent (a transaction's: its first comparison's): a stand-in
// for a cluster whose answers go back in revision, which etcd's linearizable reads never do.
type revKV struct {
	clientv3.KV
	revs []int64
	keys []string
}

func (kv *revKV) Do(ctx context.Context, op clientv3.Op) (clientv3.OpResponse, error) {
	h := &pb.ResponseHeader{Revision: kv.revs[0]}
	kv.revs = kv.revs[1:]
	if op.IsTxn() {
		cmps, _, _ := op.Txn()
		kv.keys = append(kv.keys, string(cmps[0].KeyBytes()))
		return (&clientv3.TxnResponse{Header: h}).OpResponse(), nil
	}
	kv.keys = append(kv.keys, string(op.KeyBytes()))
	return (&clientv3.GetResponse{Header: h}).OpResponse(), nil
}

func (kv *revKV) Txn(ctx context.Context) clientv3.Txn { return &nopTxn{} }

// nopTxn is a transaction builder that records nothing (the ordering wrapper commits through Do).
type nopTxn struct{ clientv3.Txn }

func (t *nopTxn) If(cs ...clientv3.Cmp) clientv3.Txn   { return t }
func (t *nopTxn) Then(ops ...clientv3.Op) clientv3.Txn { return t }
func (t *nopTxn) Else(ops ...clientv3.Op) clientv3.Txn { return t }

// TestReadProxyMachines runs the actual proxy, two routed clients and a
// direct client under the ordinary workload checker. The long-lived
// listeners have no shutdown API, so keep them in a test subprocess.
func TestReadProxyMachines(t *testing.T) {
	if os.Getenv("KV_READ_PROXY_CHILD") == "" {
		cmd := exec.CommandContext(t.Context(), os.Args[0], "-test.run=^TestReadProxyMachines$", "-test.timeout=80s")
		cmd.Env = append(os.Environ(), "KV_READ_PROXY_CHILD=1")
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("%v\n%s", err, out)
		}
		return
	}
	member, proxy, _ := testMember(t)
	eps := []string{member.Addr().String()}
	addr := proxy.Addr().String()
	if err := proxy.Close(); err != nil {
		t.Fatal(err)
	}
	wait := func(a string) {
		t.Helper()
		for deadline := time.Now().Add(10 * time.Second); time.Now().Before(deadline); {
			conn, err := net.DialTimeout("tcp", a, 200*time.Millisecond)
			if err == nil {
				conn.Close()
				return
			}
			time.Sleep(25 * time.Millisecond)
		}
		t.Fatalf("listener %s did not start", a)
	}
	go Serve(addr, eps)
	wait(addr)
	var nodes []string
	for c := range 3 {
		lis, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		a := lis.Addr().String()
		lis.Close()
		nodes = append(nodes, a)
		if c == 2 {
			go kvremote.NodeNS(c, a, eps)
		} else {
			go Node(c, a, eps, addr)
		}
		wait(a)
	}
	if r := client.RunKV(eps, nodes, 30, func() {}); !r.Checked {
		t.Fatal(r)
	}
}
