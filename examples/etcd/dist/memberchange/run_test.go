package memberchange

import (
	"testing"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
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
