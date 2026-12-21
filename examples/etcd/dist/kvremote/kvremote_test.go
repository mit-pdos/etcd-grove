package kvremote

import (
	"bytes"
	"context"
	"fmt"
	"math/rand/v2"
	"os"
	"testing"
	"time"

	"github.com/anishathalye/porcupine"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/txnwork"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

func randStr() string {
	return []string{"", "a", "k0", "a longer value", "\x00\xff"}[rand.IntN(5)]
}

func randVR() txnwork.VR {
	return txnwork.VR{Val: randStr(), Mod: rand.Int64() - rand.Int64(), Ver: rand.Int64N(10), Create: rand.Int64N(5)}
}

func randKVs() []txnwork.KV {
	out := []txnwork.KV{}
	for i := rand.IntN(4); i > 0; i-- {
		out = append(out, txnwork.KV{Key: randStr(), R: randVR()})
	}
	return out
}

func randTRes() txnwork.TRes {
	return txnwork.TRes{Kind: rand.IntN(4), N: rand.Int64N(4) - 1,
		Ok: rand.IntN(2) == 0, KVs: randKVs(), Count: rand.Int64N(4), More: rand.IntN(2) == 0}
}

func randOutput() txnwork.Output {
	res := []txnwork.TRes{}
	for i := rand.IntN(5); i > 0; i-- {
		res = append(res, randTRes())
	}
	return txnwork.Output{Err: rand.IntN(2) == 0, Fail: rand.IntN(4), Rev: rand.Int64(),
		N: rand.Int64N(3), Ok: rand.IntN(2) == 0, Res: res, KVs: randKVs(),
		Count: rand.Int64N(4), More: rand.IntN(2) == 0}
}

// TestCodec: every input txnwork.Gen makes, and random outputs, decode to themselves (encode to
// the same bytes); a truncated or
// extended encoding, and a bad bool byte, are refused.
func TestCodec(t *testing.T) {
	c := Codec()
	for n := 0; n < 2000; n++ {
		in := txnwork.Gen(0).(txnwork.Input)
		b := c.EncIn(in)
		got, ok := c.DecIn(b)
		if !ok || !bytes.Equal(c.EncIn(got), b) {
			t.Fatalf("input %+v: decoded %+v, %v", in, got, ok)
		}
		if _, ok := c.DecIn(b[:rand.IntN(len(b))]); ok {
			t.Fatalf("a truncated input decoded")
		}
		if _, ok := c.DecIn(append(append([]byte(nil), b...), 0)); ok {
			t.Fatalf("an extended input decoded")
		}
		o := randOutput()
		ob := c.EncOut(o)
		got, ok = c.DecOut(ob)
		if !ok || !bytes.Equal(c.EncOut(got), ob) {
			t.Fatalf("output %+v: decoded %+v, %v", o, got, ok)
		}
		if _, ok := c.DecOut(ob[:rand.IntN(len(ob))]); ok {
			t.Fatalf("a truncated output decoded")
		}
		bad := append([]byte(nil), ob...)
		bad[0] = 2 // Err's byte
		if _, ok := c.DecOut(bad); ok {
			t.Fatalf("a bad bool decoded")
		}
		if c.IsUnknown(o) != o.Err || !c.IsUnknown(c.Unknown(in)) {
			t.Fatalf("IsUnknown")
		}
	}
}

// TestOneMember: an in-process member, three client nodes on loopback addresses (goroutines here;
// machines of their own in examples/etcd/dist (its test)) and the orchestrator; porcupine says Ok.
func TestOneMember(t *testing.T) {
	name := fmt.Sprintf("kvremote%d", os.Getpid()%100000)
	walarea.Reset(t, name)
	base := 21000 + 10*rand.IntN(1000)
	peer, cl := fmt.Sprintf("127.0.0.1:%d", base), fmt.Sprintf("127.0.0.1:%d", base+1)
	s, err := etcdstart.StartServer(name, peer, cl, zap.NewNop())
	if err != nil {
		t.Fatal(err)
	}
	defer s.Stop()
	if err := etcdstart.Serve(s, cl); err != nil {
		t.Fatal(err)
	}
	var nodes []string
	for c := 0; c < 3; c++ {
		a := fmt.Sprintf("127.0.0.1:%d", base+2+c)
		nodes = append(nodes, a)
		go Node(c, a, []string{cl})
	}
	time.Sleep(200 * time.Millisecond)
	if r := Orch(nodes, oneMemberOps(t), time.Minute); r != porcupine.Ok {
		t.Fatalf("porcupine: %v", r)
	}
}

// TestOneMemberNS is TestOneMember with the kv workload's client machines (NodeNS: two of each kind
// of wrapper, Namespaced): porcupine says Ok, and a client without the wrapper finds every key under
// Namespace (none outside; how many inside is logged).
func TestOneMemberNS(t *testing.T) {
	name := fmt.Sprintf("kvremotens%d", os.Getpid()%100000)
	walarea.Reset(t, name)
	base := 21000 + 10*rand.IntN(1000)
	peer, cl := fmt.Sprintf("127.0.0.1:%d", base), fmt.Sprintf("127.0.0.1:%d", base+1)
	s, err := etcdstart.StartServer(name, peer, cl, zap.NewNop())
	if err != nil {
		t.Fatal(err)
	}
	defer s.Stop()
	if err := etcdstart.Serve(s, cl); err != nil {
		t.Fatal(err)
	}
	var nodes []string
	for c := 0; c < 4; c++ {
		a := fmt.Sprintf("127.0.0.1:%d", base+2+c)
		nodes = append(nodes, a)
		go NodeNS(c, a, []string{cl})
	}
	time.Sleep(200 * time.Millisecond)
	if r := Orch(nodes, oneMemberOps(t), time.Minute); r != porcupine.Ok {
		t.Fatalf("porcupine: %v", r)
	}
	cli, err := etcdstart.NewClients([]string{cl}, zap.NewNop())
	if err != nil {
		t.Fatal(err)
	}
	defer cli.Close()
	count := func(key, end string) int64 {
		resp, err := cli.Get(context.Background(), key, clientv3.WithRange(end), clientv3.WithCountOnly())
		if err != nil {
			t.Fatal(err)
		}
		return resp.Count
	}
	if n := count("\x00", Namespace) + count(NamespaceEnd, "\x00"); n != 0 {
		t.Fatalf("%d keys outside the namespace", n)
	}
	// Informational only: a random workload may delete every key by its end, so 0 is not a failure.
	t.Logf("%d keys under %q", count(Namespace, NamespaceEnd), Namespace)
}

// oneMemberOps is TestOneMember's operations per client: $KVREMOTE_OPS, default 30.
func oneMemberOps(t *testing.T) int {
	n := 30
	if s := os.Getenv("KVREMOTE_OPS"); s != "" {
		if _, err := fmt.Sscan(s, &n); err != nil {
			t.Fatal(err)
		}
	}
	return n
}
