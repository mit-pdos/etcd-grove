package memberchange

import (
	"context"
	"os"
	"testing"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"
)

func TestCheckSet(t *testing.T) {
	d := deployment.Deployment{Token: "check", Members: []deployment.Member{{Name: "one", Peer: "127.0.0.1:2380"}}}
	original := &pb.Member{ID: initialID(d, d.Members[0]), PeerURLs: []string{"http://127.0.0.1:2380"}}
	const url = "http://127.0.0.1:2470"
	const next = "http://127.0.0.1:2471"
	learner := &pb.Member{ID: 7, PeerURLs: []string{url}, IsLearner: true}
	voter := &pb.Member{ID: 7, PeerURLs: []string{url}}
	checkSet(d, []*pb.Member{learner, original}, 7, url, true)
	checkSet(d, []*pb.Member{original, voter}, 7, url, false)
	checkSet(d, []*pb.Member{original}, 0, "", false)
	for name, ms := range map[string][]*pb.Member{
		"nil":           {nil, voter},
		"missing":       {original},
		"extra":         {original, voter, learner},
		"duplicate":     {voter, voter},
		"lost original": {{ID: 8, PeerURLs: original.PeerURLs}, voter},
		"stale role":    {original, learner},
		"stale URL":     {original, {ID: 7, PeerURLs: []string{next}}},
		"extra URL":     {original, {ID: 7, PeerURLs: []string{url, next}}},
	} {
		t.Run(name, func(t *testing.T) {
			defer func() {
				if recover() == nil {
					t.Fatal("bad configuration accepted")
				}
			}()
			checkSet(d, ms, 7, url, false)
		})
	}
}

func TestChoose(t *testing.T) {
	// The original add-and-join, promote, update and remove sequence
	// remains possible. A learner can also move or leave before promotion.
	for _, tc := range []struct {
		id      uint64
		learner bool
		want    []int
	}{
		{0, false, []int{add, addAndJoin}},
		{7, true, []int{promote, update, remove}},
		{7, false, []int{update, remove}},
	} {
		for i := 0; i < 2*len(tc.want); i++ {
			got := choose(tc.id, tc.learner, uint64(i))
			if got != tc.want[i%len(tc.want)] {
				t.Fatalf("choose(%d, %t, %d) = %d", tc.id, tc.learner, i, got)
			}
		}
	}
}

func TestJoinFailurePreservesParent(t *testing.T) {
	for _, k := range []string{"HTTP_PROXY", "http_proxy", "HTTPS_PROXY", "https_proxy"} {
		t.Setenv(k, "")
	}
	d := deployment.Deployment{Token: "check", Members: []deployment.Member{{Name: "one", Peer: "127.0.0.1:2380"}}}
	dir := t.TempDir()
	if err := os.WriteFile(dir+"/other", nil, 0600); err != nil {
		t.Fatal(err)
	}
	stop, err := server.Join(context.Background(), d, "127.0.0.1:0", "invalid", "127.0.0.1:2472", dir)
	if err == nil || stop != nil {
		t.Fatal("join accepted invalid second address")
	}
	files, err := os.ReadDir(dir)
	if err != nil || len(files) != 1 || files[0].Name() != "other" {
		t.Fatalf("after failed join: %v, %v", files, err)
	}
	// A previous interrupted join might have left a disk here. Its contents
	// must never be reused or removed.
	disk := dir + "/etcd-grove-member-127.0.0.1:2472"
	if err := os.Mkdir(disk, 0700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(disk+"/sentinel", nil, 0600); err != nil {
		t.Fatal(err)
	}
	stop, err = server.Join(context.Background(), d, "127.0.0.1:0", "invalid", "127.0.0.1:2472", dir)
	if !os.IsExist(err) || stop != nil {
		t.Fatalf("expected existing disk refusal, got %v", err)
	}
	if _, err := os.Stat(disk + "/sentinel"); err != nil {
		t.Fatal(err)
	}
}
