package client

import (
	"context"
	"fmt"
	"math/rand/v2"
	"os"
	"strconv"
	"testing"

	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

// TestStreamOneMember: checkStream against an in-process member compares (the stream completes, in
// more than one chunk: the server's first chunk holds 10 keys; under random limits), at an old revision after a compaction
// below it, and the compact workload is checked.
func TestStreamOneMember(t *testing.T) {
	name := fmt.Sprintf("stream%d", os.Getpid()%100000)
	walarea.Reset(t, name)
	base := 23000 + 10*rand.IntN(1000)
	peer, cl := fmt.Sprintf("127.0.0.1:%d", base), fmt.Sprintf("127.0.0.1:%d", base+1)
	s, err := etcdstart.StartServer(name, peer, cl, zap.NewNop())
	if err != nil {
		t.Fatal(err)
	}
	defer s.Stop()
	if err := etcdstart.Serve(s, cl); err != nil {
		t.Fatal(err)
	}
	cli, err := newClient([]string{cl})
	if err != nil {
		t.Fatal(err)
	}
	defer cli.Close()
	var rev int64
	for i := 0; i < 25; i++ {
		r, err := cli.Put(context.Background(), compactPrefix+"s"+strconv.Itoa(i), "v")
		if err != nil {
			t.Fatal(err)
		}
		rev = r.Header.Revision
	}
	if _, err := cli.Put(context.Background(), compactPrefix+"s0", "w"); err != nil {
		t.Fatal(err)
	}
	if _, err := cli.Compact(context.Background(), rev-1); err != nil {
		t.Fatal(err)
	}
	for i := 0; i < 50; i++ { // random limits, more and fewer than the range's 25 keys
		if !checkStream(cli, rev) || !checkStream(cli, 0) {
			t.Fatal("checkStream did not compare")
		}
	}
	if checkStream(cli, rev-2) {
		t.Fatal("checkStream compared below the compaction")
	}
	if r := RunCompact([]string{cl}); !r.Checked {
		t.Fatalf("compact: %v", r)
	}
}
