package etcdttl

// Review s11rb (grpc lead 11, #81), question 3: pbLeaseTimeToLiveResponse's `recv` now claims the decoded
// reply's keys are the model's keys `m.keys`, where the server's frozen `send` holds `m` (`leaseTTLRespToM c`,
// `c.keys` the reply's keys in order). Over a real 3-member embedded etcd at the fork pin (d60ae05), for the
// leader (keys from `s.lessor.Lookup(..).Keys()`) and a follower (the leader's reply relayed over
// leasehttp.TimeToLiveHTTP, decoded with proto.Unmarshal, then the follower's header filled and sent):
//   - the raw reply bytes the client receives (a recording codec) hold the keys as field-5 records, in order;
//   - the decoded resp.Keys (raw pb and clientv3) equal those records in order, and as a multiset the keys put
//     with the lease; without WithAttachedKeys, Keys is empty; no unknown fields at any level;
//   - not-found replies (leader and follower).

import (
	"bytes"
	"context"
	"fmt"
	"net/url"
	"sort"
	"sync"
	"testing"
	"time"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/embed"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
)

type recCodec struct {
	mu   sync.Mutex
	last []byte
}

func (c *recCodec) Marshal(v any) ([]byte, error) { return proto.Marshal(v.(proto.Message)) }
func (c *recCodec) Unmarshal(data []byte, v any) error {
	c.mu.Lock()
	c.last = append([]byte(nil), data...)
	c.mu.Unlock()
	return proto.Unmarshal(data, v.(proto.Message))
}
func (c *recCodec) Name() string { return "proto" }

func mustURL(s string) url.URL {
	u, err := url.Parse(s)
	if err != nil {
		panic(err)
	}
	return *u
}

func startCluster(t *testing.T) []*embed.Etcd {
	base := 23790
	var ic string
	for i := 0; i < 3; i++ {
		if i > 0 {
			ic += ","
		}
		ic += fmt.Sprintf("m%d=http://127.0.0.1:%d", i, base+2*i+1)
	}
	es := make([]*embed.Etcd, 3)
	var wg sync.WaitGroup
	errs := make([]error, 3)
	for i := 0; i < 3; i++ {
		cfg := embed.NewConfig()
		cfg.Name = fmt.Sprintf("m%d", i)
		cfg.Dir = t.TempDir()
		cu := mustURL(fmt.Sprintf("http://127.0.0.1:%d", base+2*i))
		pu := mustURL(fmt.Sprintf("http://127.0.0.1:%d", base+2*i+1))
		cfg.ListenClientUrls, cfg.AdvertiseClientUrls = []url.URL{cu}, []url.URL{cu}
		cfg.ListenPeerUrls, cfg.AdvertisePeerUrls = []url.URL{pu}, []url.URL{pu}
		cfg.InitialCluster = ic
		cfg.InitialClusterToken = "s11rb"
		cfg.LogLevel = "error"
		wg.Add(1)
		go func(i int, cfg *embed.Config) {
			defer wg.Done()
			e, err := embed.StartEtcd(cfg)
			es[i], errs[i] = e, err
			if err == nil {
				select {
				case <-e.Server.ReadyNotify():
				case <-time.After(60 * time.Second):
					errs[i] = fmt.Errorf("member %d not ready", i)
				}
			}
		}(i, cfg)
	}
	wg.Wait()
	for i, err := range errs {
		if err != nil {
			t.Fatalf("member %d: %v", i, err)
		}
	}
	t.Cleanup(func() {
		for _, e := range es {
			if e != nil {
				e.Close()
			}
		}
	})
	return es
}

// wireKeys: the field-5 records of the outer level, in order; and whether every level is well formed.
func wireKeys(t *testing.T, b []byte) [][]byte {
	var ks [][]byte
	for len(b) > 0 {
		num, wt, n := protowire.ConsumeTag(b)
		if n < 0 {
			t.Fatalf("bad tag")
		}
		b = b[n:]
		m := protowire.ConsumeFieldValue(num, wt, b)
		if m < 0 {
			t.Fatalf("bad value")
		}
		if num == 5 && wt == protowire.BytesType {
			v, _ := protowire.ConsumeBytes(b[:m])
			ks = append(ks, append([]byte{}, v...))
		}
		b = b[m:]
	}
	return ks
}

func sortedStrs(ks [][]byte) []string {
	out := make([]string, len(ks))
	for i, k := range ks {
		out[i] = string(k)
	}
	sort.Strings(out)
	return out
}

func TestTimeToLiveKeysLeaderAndFollower(t *testing.T) {
	es := startCluster(t)
	leader, follower := -1, -1
	deadline := time.Now().Add(30 * time.Second)
	for leader < 0 && time.Now().Before(deadline) {
		for i, e := range es {
			if e.Server.Leader() != 0 && e.Server.Leader() == e.Server.MemberID() {
				leader = i
			}
		}
		time.Sleep(100 * time.Millisecond)
	}
	if leader < 0 {
		t.Fatal("no leader")
	}
	follower = (leader + 1) % 3
	t.Logf("leader m%d, follower m%d", leader, follower)
	ep := func(i int) string { return es[i].Clients[0].Addr().String() }

	ctx := context.Background()
	cli, err := clientv3.New(clientv3.Config{Endpoints: []string{ep(leader)}, DialTimeout: 5 * time.Second})
	if err != nil {
		t.Fatal(err)
	}
	defer cli.Close()
	g, err := cli.Grant(ctx, 100)
	if err != nil {
		t.Fatal(err)
	}
	empty, err := cli.Grant(ctx, 100)
	if err != nil {
		t.Fatal(err)
	}
	var put [][]byte
	for i := 0; i < 200; i++ {
		put = append(put, []byte(fmt.Sprintf("key-%03d", i)))
	}
	put = append(put, []byte{0x00, 0xff, 0x80}, bytes.Repeat([]byte("L"), 1500), []byte("é"))
	for _, k := range put {
		if _, err := cli.Put(ctx, string(k), "v", clientv3.WithLease(g.ID)); err != nil {
			t.Fatal(err)
		}
	}
	want := sortedStrs(put)

	for _, who := range []int{leader, follower} {
		name := map[bool]string{true: "leader", false: "follower"}[who == leader]
		rc := &recCodec{}
		cc, err := grpc.NewClient(ep(who), grpc.WithTransportCredentials(insecure.NewCredentials()),
			grpc.WithDefaultCallOptions(grpc.ForceCodec(rc))) //nolint:staticcheck
		if err != nil {
			t.Fatal(err)
		}
		lc := pb.NewLeaseClient(cc)
		// with keys
		r, err := lc.LeaseTimeToLive(ctx, &pb.LeaseTimeToLiveRequest{ID: int64(g.ID), Keys: true})
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		rc.mu.Lock()
		raw := rc.last
		rc.mu.Unlock()
		wk := wireKeys(t, raw)
		if len(wk) != len(r.Keys) {
			t.Fatalf("%s: %d wire keys, %d decoded", name, len(wk), len(r.Keys))
		}
		for i := range wk {
			if !bytes.Equal(wk[i], r.Keys[i]) {
				t.Fatalf("%s: key %d differs from the wire's", name, i)
			}
		}
		got := sortedStrs(r.Keys)
		if fmt.Sprint(got) != fmt.Sprint(want) {
			t.Fatalf("%s: decoded keys %d differ from the lease's %d", name, len(got), len(want))
		}
		if len(r.ProtoReflect().GetUnknown()) != 0 || r.Header == nil || len(r.Header.ProtoReflect().GetUnknown()) != 0 {
			t.Fatalf("%s: unknown fields or nil header", name)
		}
		t.Logf("%s, WithAttachedKeys: ID=%d TTL=%d GrantedTTL=%d header{member=%x rev=%d leader=%x}; %d keys, decoded = wire order (first %q), = the lease's keys as a multiset; no unknown fields",
			name, r.ID, r.TTL, r.GrantedTTL, r.Header.MemberId, r.Header.Revision, r.Header.LeaderId, len(r.Keys), r.Keys[0])
		// without keys
		r2, err := lc.LeaseTimeToLive(ctx, &pb.LeaseTimeToLiveRequest{ID: int64(g.ID)})
		if err != nil || len(r2.Keys) != 0 || len(wireKeys(t, rc.last)) != 0 {
			t.Fatalf("%s no keys: %v %v", name, err, r2)
		}
		t.Logf("%s, no keys: Keys=%v (nil=%v)", name, r2.Keys, r2.Keys == nil)
		// lease without keys, keys asked
		r3, err := lc.LeaseTimeToLive(ctx, &pb.LeaseTimeToLiveRequest{ID: int64(empty.ID), Keys: true})
		if err != nil || len(r3.Keys) != 0 {
			t.Fatalf("%s empty lease: %v %v", name, err, r3)
		}
		t.Logf("%s, keyless lease with keys asked: Keys=%v (nil=%v)", name, r3.Keys, r3.Keys == nil)
		// not found
		r4, err := lc.LeaseTimeToLive(ctx, &pb.LeaseTimeToLiveRequest{ID: 424242, Keys: true})
		t.Logf("%s, not found: err=%v resp=%v", name, err, r4)
		cc.Close()

		// clientv3's TimeToLive (the verified client) against the same member
		c2, err := clientv3.New(clientv3.Config{Endpoints: []string{ep(who)}, DialTimeout: 5 * time.Second})
		if err != nil {
			t.Fatal(err)
		}
		tr, err := c2.TimeToLive(ctx, g.ID, clientv3.WithAttachedKeys())
		if err != nil {
			t.Fatal(err)
		}
		if fmt.Sprint(sortedStrs(tr.Keys)) != fmt.Sprint(want) {
			t.Fatalf("%s clientv3: keys differ", name)
		}
		tr2, err := c2.TimeToLive(ctx, g.ID)
		if err != nil || len(tr2.Keys) != 0 {
			t.Fatalf("%s clientv3 no keys: %v", name, err)
		}
		t.Logf("%s, clientv3.TimeToLive: %d keys with WithAttachedKeys (= the lease's), %d without", name, len(tr.Keys), len(tr2.Keys))
		c2.Close()
	}
}
