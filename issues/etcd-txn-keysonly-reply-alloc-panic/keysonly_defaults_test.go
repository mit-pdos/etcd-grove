// The defaults variant (TestKeysOnlyReplyDefaults) of
// issues/etcd-txn-keysonly-reply-alloc-panic.md; same package and directory as keysonly_reply_test.go.
//
// At etcd's defaults (embed.NewConfig(): --max-request-bytes 1.5 MiB, --max-txn-ops 128, the 2 GiB
// quota, a 1 s election timeout) the reply of the issue's nested keys-only transaction cannot pass
// 2^48 bytes (about 2^17 leaves x under 2^31 bytes of keys), so there is no makeslice panic. But
// the reply's encoding still reaches over a hundred GiB with a single 1.5 MiB key: every leaf
// re-references the index's key buffer, so the reply is built in a few MB and well within the
// request timeout, and the handler's codec (v3rpc/codec.go, proto.Marshal) then allocates the
// whole encoded size with make() before grpc's size checks. Above the memory the process can map,
// the Go runtime cannot allocate it ("fatal error: out of memory", measured under RLIMIT_AS; on a
// machine with less memory than the encoding, Linux's default heuristic overcommit refuses the
// mapping the same way, runtime/mem_linux.go), or with overcommit_memory=1 the kernel's OOM killer
// kills the member when the marshal touches the pages. Either way the member exits, at the
// defaults, from one 1.5 MiB put and one 1.2 MiB Txn.
//
//	KEYSONLY_DEFAULTS=1 go test -v -run TestKeysOnlyReplyDefaults -timeout 10m .
//
// KEYSONLY_ASLIMIT (bytes) sets the member's RLIMIT_AS, standing for a machine with that much
// memory (deterministic and cheap: the allocation fails at once); without it the test sizes the
// reply to twice MemTotal+SwapTotal of /proc/meminfo (the reply's heap stays a few hundred MB:
// leaves x keys x ~136 B).

package keysonlyreply

import (
	"bufio"
	"context"
	"fmt"
	"io"
	"math"
	"net/url"
	"os"
	"os/exec"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"

	"google.golang.org/protobuf/proto"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/embed"
	"go.uber.org/zap"
)

const (
	defPeerURL   = "http://127.0.0.1:23911"
	defClientURL = "http://127.0.0.1:23912"
	defClientEP  = "127.0.0.1:23912"
)

// TestKeysOnlyDefaultsServer is the member's process: embed with etcd's default configuration but
// for the data directory and the two URLs. It prints READY and serves until it dies.
func TestKeysOnlyDefaultsServer(t *testing.T) {
	if os.Getenv("KEYSONLY_DEFAULTS_SERVER") == "" {
		t.Skip("the member's process, run by TestKeysOnlyReplyDefaults")
	}
	if v := os.Getenv("KEYSONLY_ASLIMIT"); v != "" {
		n, err := strconv.ParseUint(v, 10, 64)
		if err != nil {
			t.Fatal(err)
		}
		if err := syscall.Setrlimit(syscall.RLIMIT_AS, &syscall.Rlimit{Cur: n, Max: n}); err != nil {
			t.Fatal(err)
		}
	}
	cfg := embed.NewConfig()
	cfg.Dir = os.Getenv("KEYSONLY_DATADIR")
	cfg.LogLevel = "error"
	pu, cu := mustURL(defPeerURL), mustURL(defClientURL)
	cfg.ListenPeerUrls, cfg.AdvertisePeerUrls = pu, pu
	cfg.ListenClientUrls, cfg.AdvertiseClientUrls = cu, cu
	cfg.InitialCluster = cfg.InitialClusterFromName(cfg.Name)
	e, err := embed.StartEtcd(cfg)
	if err != nil {
		t.Fatal(err)
	}
	<-e.Server.ReadyNotify()
	fmt.Println("READY")
	<-e.Err()
}

func mustURL(s string) []url.URL {
	u, err := url.Parse(s)
	if err != nil {
		panic(err)
	}
	return []url.URL{*u}
}

// defLeaf is the leaf read: every key ([\x00, from key)), keys only.
func defLeaf() *pb.RequestOp {
	return &pb.RequestOp{Request: &pb.RequestOp_RequestRange{RequestRange: &pb.RangeRequest{
		Key: []byte{0}, RangeEnd: []byte{0}, KeysOnly: true}}}
}

// defTree: fan-outs fs, the last level leaves; subtrees shared (encoded at every reference).
func defTree(fs []int) []*pb.RequestOp {
	if len(fs) == 1 {
		ops := make([]*pb.RequestOp, fs[0])
		for i := range ops {
			ops[i] = defLeaf()
		}
		return ops
	}
	sub := defTree(fs[1:])
	ops := make([]*pb.RequestOp, fs[0])
	for i := range ops {
		ops[i] = &pb.RequestOp{Request: &pb.RequestOp_RequestTxn{RequestTxn: &pb.TxnRequest{Success: sub}}}
	}
	return ops
}

func memBytes(t *testing.T) uint64 {
	if v := os.Getenv("KEYSONLY_ASLIMIT"); v != "" {
		n, _ := strconv.ParseUint(v, 10, 64)
		return n
	}
	b, err := os.ReadFile("/proc/meminfo")
	if err != nil {
		t.Fatal(err)
	}
	var total uint64
	for _, l := range strings.Split(string(b), "\n") {
		f := strings.Fields(l)
		if len(f) >= 2 && (f[0] == "MemTotal:" || f[0] == "SwapTotal:") {
			kb, _ := strconv.ParseUint(f[1], 10, 64)
			total += kb << 10
		}
	}
	return total
}

func TestKeysOnlyReplyDefaults(t *testing.T) {
	if os.Getenv("KEYSONLY_DEFAULTS") == "" {
		t.Skip("set KEYSONLY_DEFAULTS=1 (the member is expected to die of memory exhaustion)")
	}
	maxReq := int(embed.DefaultMaxRequestBytes) // 1.5 MiB
	keyLen := maxReq - 1024                     // a Put's InternalRaftRequest adds a few dozen bytes
	// the most leaves whose request fits --max-request-bytes (the InternalRaftRequest around the
	// TxnRequest adds a header and two tags: 1 KiB margin); fan-outs sum <= 128
	var fs []int
	var req *pb.TxnRequest
	for m := 1; m <= 88; m++ {
		cand := []int{m, 8, 8, 8, 8, 8}
		r := &pb.TxnRequest{Success: defTree(cand)}
		if proto.Size(r)+1024 > maxReq {
			break
		}
		fs, req = cand, r
	}
	leaves := 1
	for _, f := range fs {
		leaves *= f
	}
	mem := memBytes(t)
	perKey := uint64(leaves) * uint64(keyLen)
	nKeys := int((2*mem + perKey - 1) / perKey)
	if nKeys < 1 {
		nKeys = 1
	}
	// stay under the default 2 GiB quota (bbolt holds each key in its value too)
	if uint64(nKeys)*uint64(keyLen) > 900<<20 {
		t.Skipf("machine memory %d needs %d keys of %d bytes: past the quota", mem, nKeys, keyLen)
	}
	t.Logf("fan-outs %v: %d leaves, request %d bytes; %d keys of %d bytes; reply encodes to >= %d bytes (2^%.2f); memory %d",
		fs, leaves, proto.Size(req), nKeys, keyLen, uint64(leaves)*uint64(nKeys)*uint64(keyLen),
		math.Log2(float64(leaves)*float64(nKeys)*float64(keyLen)), mem)

	cmd := exec.Command(os.Args[0], "-test.run", "^TestKeysOnlyDefaultsServer$", "-test.v")
	cmd.Env = append(os.Environ(), "KEYSONLY_DEFAULTS_SERVER=1", "KEYSONLY_DATADIR="+t.TempDir()+"/m.etcd")
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	var mu sync.Mutex
	var stderr strings.Builder
	cmd.Stderr = writerFunc(func(p []byte) (int, error) {
		mu.Lock()
		defer mu.Unlock()
		return stderr.Write(p)
	})
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	ready, outDone := make(chan struct{}), make(chan struct{})
	go func() {
		sc := bufio.NewScanner(stdout)
		for sc.Scan() {
			if sc.Text() == "READY" {
				close(ready)
			}
		}
		io.Copy(io.Discard, stdout)
		close(outDone)
	}()
	select {
	case <-ready:
	case <-time.After(60 * time.Second):
		cmd.Process.Kill()
		t.Fatal("the member did not start")
	}

	cli, err := clientv3.New(clientv3.Config{Endpoints: []string{defClientEP}, DialTimeout: 5 * time.Second,
		Logger: zap.NewNop()})
	if err != nil {
		t.Fatal(err)
	}
	defer cli.Close()
	for i := 0; i < nKeys; i++ {
		key := make([]byte, keyLen)
		key[0] = byte('a' + i%26)
		key[1] = byte(i / 26)
		ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
		_, perr := cli.Put(ctx, string(key), "")
		cancel()
		if perr != nil {
			t.Fatalf("put %d: %v", i, perr)
		}
	}

	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	start := time.Now()
	_, terr := pb.NewKVClient(cli.ActiveConnection()).Txn(ctx, req)
	cancel()
	t.Logf("Txn returned after %v: err=%v", time.Since(start), terr)

	waitErr := make(chan error, 1)
	go func() { waitErr <- cmd.Wait() }()
	var werr error
	select {
	case werr = <-waitErr:
	case <-time.After(30 * time.Second):
		cmd.Process.Kill()
		werr = <-waitErr
		t.Logf("the member was still running; killed")
		<-outDone
		mu.Lock()
		t.Logf("member's stderr:\n%s", head(stderr.String(), 3000))
		mu.Unlock()
		return // no crash: the bug did not reproduce here
	}
	<-outDone
	mu.Lock()
	se := stderr.String()
	mu.Unlock()
	t.Logf("member exited: %v\n%s", werr, head(se, 3000))
	if strings.Contains(se, "out of memory") || strings.Contains(se, "makeslice") ||
		strings.Contains(fmt.Sprint(werr), "killed") {
		t.Fatalf("the member died marshalling an accepted request's reply at etcd's defaults; it should have refused the request or failed the call")
	}
}
