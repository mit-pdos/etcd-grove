// Package alarmmember holds the Go evidence for the MemberID a client reads in an AlarmList reply
// (maintAlarmRecv, Proof/.../examples/etcd/dist/MaintMsg.lean; notes/axiom-review/alarm-memberid.md, #102).
// Tests only, no Goose project.
//
// TestDecode: a reply of 100 alarms of distinct MemberIDs (0 and the largest among them), sent by a real grpc server over
// TCP and decoded by clientv3: each alarm read has the MemberID and Alarm sent, in the order sent. TestThreeAlarms: the
// same with a real cluster's reply: one member raised its alarm at its quota, and the test sends the ACTIVATE requests a
// member sends for its own (v3rpc/quota.go) for the other two. In both, several goroutines read
// each reply while others make more calls on the connection, so -race would report a write to a reply's fields after
// the call returned.
//
// TestMemberID: a cluster in which one member alone has a small quota is filled through that member until it answers
// "no space". Every member's AlarmList, through clientv3 over TCP, then lists one alarm, whose MemberID is the id of
// the member that raised it (its own Status header's: not zero, and not another member's). AlarmDisarm at another
// member's id leaves the alarm on; at the listed member's id it clears it. (AlarmDisarm with both fields zero would
// clear every alarm, whatever the field held; so the test never sends that.)
//
// Run (from examples/), TMPDIR on a disk with room for the WALs (64 MB a member):
//
//	GOTOOLCHAIN=go1.27.3 TMPDIR=<dir> go test -race -v ./axiomcx/alarmmember/
package alarmmember

import (
	"context"
	"errors"
	"fmt"
	"math"
	"net"
	"net/url"
	"path/filepath"
	"sync"
	"testing"
	"time"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/embed"
	"google.golang.org/grpc"
)

const quota = 2 << 20

func freeURL(t *testing.T) url.URL {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	return url.URL{Scheme: "http", Host: l.Addr().String()}
}

// startCluster starts n members, small alone with the small quota, and returns their client addresses.
func startCluster(t *testing.T, n, small int) []string {
	var peers, clients []url.URL
	cluster := ""
	for i := 0; i < n; i++ {
		peers, clients = append(peers, freeURL(t)), append(clients, freeURL(t))
		if i > 0 {
			cluster += ","
		}
		cluster += fmt.Sprintf("m%d=%s", i, peers[i].String())
	}
	var es []*embed.Etcd
	for i := 0; i < n; i++ {
		cfg := embed.NewConfig()
		cfg.Name = fmt.Sprintf("m%d", i)
		cfg.Dir = filepath.Join(t.TempDir(), cfg.Name)
		cfg.ListenClientUrls, cfg.AdvertiseClientUrls = clients[i:i+1], clients[i:i+1]
		cfg.ListenPeerUrls, cfg.AdvertisePeerUrls = peers[i:i+1], peers[i:i+1]
		cfg.InitialCluster = cluster
		if i == small {
			cfg.QuotaBackendBytes = quota
		}
		cfg.UnsafeNoFsync = true
		cfg.LogLevel = "panic"
		e, err := embed.StartEtcd(cfg)
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(e.Close)
		es = append(es, e)
	}
	var addrs []string
	for i, e := range es {
		select {
		case <-e.Server.ReadyNotify():
		case <-time.After(30 * time.Second):
			t.Fatalf("member %d is not ready", i)
		}
		addrs = append(addrs, clients[i].Host)
	}
	return addrs
}

// alarms is member i's AlarmList, at a store that has every earlier write (a linearizable read first).
func alarms(t *testing.T, ctx context.Context, cli *clientv3.Client) []*pb.AlarmMember {
	if _, err := cli.Get(ctx, "k"); err != nil {
		t.Fatal(err)
	}
	r, err := cli.AlarmList(ctx)
	if err != nil {
		t.Fatal(err)
	}
	return r.Alarms
}

// connect returns a client of each member alone, and the members' ids, each from its own Status header.
func connect(t *testing.T, ctx context.Context, addrs []string) ([]*clientv3.Client, []uint64) {
	var clis []*clientv3.Client
	var ids []uint64
	for _, a := range addrs {
		cli, err := clientv3.New(clientv3.Config{Endpoints: []string{a}, DialTimeout: 5 * time.Second})
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { cli.Close() })
		st, err := cli.Status(ctx, a)
		if err != nil {
			t.Fatal(err)
		}
		for _, id := range ids {
			if id == st.Header.MemberId {
				t.Fatal("two members of one id")
			}
		}
		if st.Header.MemberId == 0 {
			t.Fatal("a member of id 0")
		}
		clis, ids = append(clis, cli), append(ids, st.Header.MemberId)
	}
	return clis, ids
}

// fill puts through cli until the answer is "no space", and returns the number of puts done.
func fill(t *testing.T, ctx context.Context, cli *clientv3.Client) int {
	val := string(make([]byte, 64<<10))
	for puts := 0; puts <= 2*quota/len(val); puts++ {
		_, err := cli.Put(ctx, "k", val)
		if errors.Is(err, rpctypes.ErrNoSpace) {
			return puts
		}
		if err != nil {
			t.Fatal(err)
		}
	}
	t.Fatal("no alarm")
	return 0
}

func run(t *testing.T, n, small int) {
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()
	addrs := startCluster(t, n, small)
	clis, ids := connect(t, ctx, addrs)
	for i, cli := range clis {
		if as := alarms(t, ctx, cli); len(as) != 0 {
			t.Fatalf("member %d: alarms before the writes: %v", i, as)
		}
	}

	puts := fill(t, ctx, clis[small])

	listed := func(when string) *pb.AlarmMember {
		var am *pb.AlarmMember
		for i, cli := range clis {
			as := alarms(t, ctx, cli)
			if len(as) != 1 || as[0].Alarm != pb.AlarmType_NOSPACE || as[0].MemberID != ids[small] {
				t.Fatalf("%s: member %d lists %v; the raising member is %x", when, i, as, ids[small])
			}
			am = as[0]
		}
		return am
	}
	am := listed("raised")
	for i := range clis {
		if i != small {
			if _, err := clis[small].AlarmDisarm(ctx, &clientv3.AlarmMember{MemberID: ids[i], Alarm: am.Alarm}); err != nil {
				t.Fatal(err)
			}
		}
	}
	listed("disarmed at the other members' ids")
	if _, err := clis[(small+1)%n].AlarmDisarm(ctx, (*clientv3.AlarmMember)(am)); err != nil {
		t.Fatal(err)
	}
	for i, cli := range clis {
		if as := alarms(t, ctx, cli); len(as) != 0 {
			t.Fatalf("member %d: alarms after the disarm: %v", i, as)
		}
	}
	t.Logf("%d puts; members %x; every member listed MemberID %x", puts, ids, am.MemberID)
}

func TestMemberID(t *testing.T) {
	t.Run("1 member", func(t *testing.T) { run(t, 1, 0) })
	for small := 0; small < 3; small++ {
		t.Run(fmt.Sprintf("3 members, raised by %d", small), func(t *testing.T) { run(t, 3, small) })
	}
}

// readers makes calls to AlarmList from 8 goroutines at once, each reply read by 4 goroutines while the other calls go on.
func readers(t *testing.T, ctx context.Context, cli *clientv3.Client, check func([]*pb.AlarmMember) error) {
	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for n := 0; n < 25; n++ {
				r, err := cli.AlarmList(ctx)
				if err != nil {
					t.Error(err)
					return
				}
				for k := 0; k < 4; k++ {
					wg.Add(1)
					go func() {
						defer wg.Done()
						if err := check(r.Alarms); err != nil {
							t.Error(err)
						}
					}()
				}
			}
		}()
	}
	wg.Wait()
}

type alarmServer struct {
	pb.UnimplementedMaintenanceServer
	alarms []*pb.AlarmMember
}

func (s *alarmServer) Alarm(context.Context, *pb.AlarmRequest) (*pb.AlarmResponse, error) {
	return &pb.AlarmResponse{Alarms: s.alarms}, nil
}

func TestDecode(t *testing.T) {
	ctx, cancel := context.WithTimeout(context.Background(), time.Minute)
	defer cancel()
	id := func(i int) uint64 {
		if i == 99 {
			return math.MaxUint64
		}
		return uint64(i) * 0x0123456789abcdef // distinct: the factor is odd; 0 first
	}
	typ := func(i int) pb.AlarmType { return pb.AlarmType(i % 3) }
	srv := &alarmServer{}
	for i := 0; i < 100; i++ {
		srv.alarms = append(srv.alarms, &pb.AlarmMember{MemberID: id(i), Alarm: typ(i)})
	}
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	gs := grpc.NewServer()
	pb.RegisterMaintenanceServer(gs, srv)
	go gs.Serve(l)
	t.Cleanup(gs.Stop)
	cli, err := clientv3.New(clientv3.Config{Endpoints: []string{l.Addr().String()}, DialTimeout: 5 * time.Second})
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { cli.Close() })
	readers(t, ctx, cli, func(as []*pb.AlarmMember) error {
		if len(as) != 100 {
			return fmt.Errorf("%d alarms", len(as))
		}
		for i, am := range as {
			if am.MemberID != id(i) || am.Alarm != typ(i) {
				return fmt.Errorf("alarm %d: %v", i, am)
			}
		}
		return nil
	})
}

func TestThreeAlarms(t *testing.T) {
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()
	clis, ids := connect(t, ctx, startCluster(t, 3, 0))
	fill(t, ctx, clis[0])
	for i := 1; i < 3; i++ {
		req := &pb.AlarmRequest{MemberID: ids[i], Action: pb.AlarmRequest_ACTIVATE, Alarm: pb.AlarmType_NOSPACE}
		if _, err := pb.NewMaintenanceClient(clis[i].ActiveConnection()).Alarm(ctx, req); err != nil {
			t.Fatal(err)
		}
	}
	alarms(t, ctx, clis[0])
	readers(t, ctx, clis[0], func(as []*pb.AlarmMember) error {
		seen := map[uint64]bool{}
		for _, am := range as {
			if am.Alarm != pb.AlarmType_NOSPACE {
				return fmt.Errorf("alarm %v", am)
			}
			seen[am.MemberID] = true
		}
		if len(as) != 3 || !seen[ids[0]] || !seen[ids[1]] || !seen[ids[2]] {
			return fmt.Errorf("alarms %v; members %x", as, ids)
		}
		return nil
	})
	t.Logf("members %x: an alarm of each", ids)
}
