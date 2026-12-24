package client

import (
	"context"
	"fmt"
	"math/rand/v2"
	"os"
	"strconv"
	"strings"
	"testing"
	"time"

	"go.uber.org/zap"

	clientv3 "go.etcd.io/etcd/client/v3"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

// TestSTMThreeMembers: the stm workload against three in-process members: two runs at once on the same
// accounts, then a third on the accounts they left, beside the compact workload. Every run is checked, with
// transfers that committed and transactions that ran again after a conflict. Then each check of stmAudit is live:
// it panics on a changed total, on a value that is not a balance and on a missing transfer.
func TestSTMThreeMembers(t *testing.T) {
	pfx := fmt.Sprintf("stm%d", os.Getpid()%100000)
	base := uint64(24000 + 10*rand.IntN(700))
	ms := etcdstart.Members(pfx, 3, base, base+3)
	walarea.ResetMembers(t, ms)
	t.Cleanup(func() {
		for _, m := range ms {
			os.RemoveAll(walarea.Area(m.Name))
			os.RemoveAll(walarea.DataDir(m.Name))
		}
	})
	srvs, err := etcdstart.StartMembers(ms, pfx, etcdstart.NoSnapCount, etcdstart.NoSnapCatchUp, zap.NewNop())
	if err != nil {
		t.Fatal(err)
	}
	var eps []string
	for i, m := range ms {
		defer srvs[i].Stop()
		if err := etcdstart.Serve(srvs[i], m.Client); err != nil {
			t.Fatal(err)
		}
		eps = append(eps, m.Client)
	}
	if !AwaitCluster(eps) {
		t.Fatal("the cluster never served a read")
	}
	ran := func(r Result) {
		var puts, retries, audits int
		if _, err := fmt.Sscanf(r.Note, "puts %d, retries %d, audits %d", &puts, &retries, &audits); err != nil ||
			!r.Checked || puts == 0 || retries == 0 || audits == 0 {
			t.Errorf("a check never ran, or no transaction met a conflict: %v", r)
		}
		t.Logf("stm: %v", r)
	}
	const loops, rounds = 4, 60
	done := make(chan Result)
	go func() { done <- RunSTM(eps, loops, rounds) }()
	ran(RunSTM(eps, loops, rounds))
	ran(<-done)
	compact := make(chan Result)
	go func() { compact <- RunCompact(eps) }()
	ran(RunSTM(eps, loops, rounds))
	t.Logf("compact: %v", <-compact)

	cli, err := newClient(eps)
	if err != nil {
		t.Fatal(err)
	}
	defer cli.Close()
	ctx, cancel := context.WithTimeout(context.Background(), time.Minute)
	defer cancel()
	resp, err := cli.Get(ctx, stmPrefix, clientv3.WithPrefix())
	if err != nil || len(resp.Kvs) != stmAccounts {
		t.Fatalf("the accounts: %v, %v", resp, err)
	}
	var puts int64
	for _, kv := range resp.Kvs {
		puts += kv.Version
	}
	audit := func(acked int64) string {
		cnt := &stmCount{puts: acked}
		m := panicOf(func() { stmAudit(cli, cnt) })
		if m == "" && cnt.audits != 1 {
			t.Error("the audit read nothing")
		}
		return m
	}
	if m := audit(puts); m != "" {
		t.Errorf("a right state: panic %q", m)
	}
	if m := audit(puts + 1); !strings.HasSuffix(m, "a committed transfer is missing") {
		t.Errorf("a missing transfer: panic %q", m)
	}
	k := string(resp.Kvs[0].Key)
	n, err := stmBalance(string(resp.Kvs[0].Value))
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct{ val, want string }{
		{strconv.Itoa((n + 1) % stmInitial), "transfers changed the accounts' total"},
		{"x", "an account's value is not a balance"},
		{"-1", "an account's value is not a balance"},
	} {
		if _, err := cli.Put(ctx, k, c.val); err != nil {
			t.Fatal(err)
		}
		if m := audit(0); !strings.HasSuffix(m, c.want) {
			t.Errorf("the value %q: panic %q, not %q", c.val, m, c.want)
		}
	}
}

// panicOf is the message f panics with ("" if it returns).
func panicOf(f func()) (m string) {
	defer func() {
		if e := recover(); e != nil {
			m = fmt.Sprint(e)
		}
	}()
	f()
	return ""
}
