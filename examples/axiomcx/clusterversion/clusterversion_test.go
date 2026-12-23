package clusterversion

// Why the bootstrap axioms' stronger cluster lock is true of etcd (bootstrap.wp_proofOne, wp_proofUnserved,
// wp_proof_dist, wp_proofRestart; #102 item 10, 2026-12-22): whatever a server reports from the moment NewServer returns,
// its cluster version is absent or has major.minor 3.0 or this binary's (apply.clusterMMOk, in membership.rcVerSlot),
// and its downgrade record is not enabled (version.dgRecOk, in membership.rcDgSlot). Fresh members, members
// restarted on their own directories, and a cluster whose version is first 3.0 (a member is down) and then the
// binary's. The bound names the binary's version (apply.serverVersionStr): a version bump needs it reviewed again.

import (
	"fmt"
	"net"
	"net/http"
	"testing"
	"time"

	"go.uber.org/zap"

	"go.etcd.io/etcd/api/v3/version"
	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/config"
	"go.etcd.io/etcd/server/v3/etcdserver"
	"go.etcd.io/etcd/server/v3/etcdserver/api/etcdhttp"
	"go.etcd.io/etcd/server/v3/features"

	"github.com/Masterminds/semver/v3"
)

type member struct {
	name string
	dir  string
	ln   net.Listener
	addr string
	s    *etcdserver.EtcdServer
	h    *http.Server
}

// check fails the test if s reports a version or a downgrade record the axioms exclude; it returns the version, "" if none.
func check(t *testing.T, when string, s *etcdserver.EtcdServer) string {
	t.Helper()
	if d := s.DowngradeInfo(); d != nil && d.Enabled {
		t.Fatalf("%s: downgrade enabled: %+v", when, d)
	}
	v := s.ClusterVersion()
	if v == nil {
		return ""
	}
	own := semver.MustParse(version.Version)
	if !(v.Major() == 3 && v.Minor() == 0) && !(v.Major() == own.Major() && v.Minor() == own.Minor()) {
		t.Fatalf("%s: cluster version %s, server %s", when, v, own)
	}
	return v.String()
}

func (m *member) start(t *testing.T, urls types.URLsMap) {
	t.Helper()
	lg := zap.NewNop()
	if m.ln == nil {
		ln, err := net.Listen("tcp", m.addr)
		if err != nil {
			t.Fatal(err)
		}
		m.ln = ln
	}
	s, err := etcdserver.NewServer(config.ServerConfig{
		Name: m.name, DataDir: m.dir,
		InitialPeerURLsMap: urls, PeerURLs: urls[m.name],
		ClientURLs:          types.URLs{{Scheme: "http", Host: "127.0.0.1:1"}},
		InitialClusterToken: "clusterversion", NewCluster: true,
		TickMs: 50, ElectionTicks: 10,
		SnapshotCount: etcdserver.DefaultSnapshotCount, SnapshotCatchUpEntries: 5000,
		MaxTxnOps: 128, MaxRequestBytes: 1536 * 1024,
		AutoCompactionMode: "revision", AuthToken: "simple", TokenTTL: 300,
		Logger: lg, ServerFeatureGate: features.NewDefaultServerFeatureGate(m.name, lg),
	})
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("%s built: version %q", m.name, check(t, m.name+" built", s))
	m.s = s
	s.Start()
	m.h = &http.Server{Handler: etcdhttp.NewPeerHandler(lg, s)}
	go m.h.Serve(m.ln)
}

func (m *member) stop() {
	if m.s == nil {
		return
	}
	m.s.HardStop()
	m.h.Close()
	m.s, m.ln = nil, nil
}

// await checks every member until each reports want.
func await(t *testing.T, when, want string, ms []*member) {
	t.Helper()
	for end := time.Now().Add(60 * time.Second); time.Now().Before(end); time.Sleep(5 * time.Millisecond) {
		n := 0
		for _, m := range ms {
			if check(t, when+" "+m.name, m.s) == want {
				n++
			}
		}
		if n == len(ms) {
			t.Logf("%s: every member reports %s", when, want)
			return
		}
	}
	t.Fatalf("%s: no %s in a minute", when, want)
}

func newCluster(t *testing.T, n int) ([]*member, types.URLsMap) {
	urls := types.URLsMap{}
	var ms []*member
	for i := range n {
		ln, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		m := &member{name: fmt.Sprintf("m%d", i), dir: t.TempDir(), ln: ln, addr: ln.Addr().String()}
		urls[m.name] = types.URLs{{Scheme: "http", Host: m.addr}}
		ms = append(ms, m)
	}
	t.Cleanup(func() {
		for _, m := range ms {
			m.stop()
			if m.ln != nil {
				m.ln.Close()
			}
		}
	})
	return ms, urls
}

func ownVersion() string {
	own := semver.MustParse(version.Version)
	return fmt.Sprintf("%d.%d.0", own.Major(), own.Minor())
}

// TestOneMember: a fresh member, restarted twice.
func TestOneMember(t *testing.T) {
	ms, urls := newCluster(t, 1)
	for _, when := range []string{"fresh", "restarted", "restarted again"} {
		ms[0].start(t, urls)
		await(t, when, ownVersion(), ms)
		ms[0].stop()
	}
}

// TestLateMember: two of three members choose 3.0, restart with it, and move to the binary's version once the third is up;
// then all restart.
func TestLateMember(t *testing.T) {
	ms, urls := newCluster(t, 3)
	// the third member's address refuses connections until it starts
	ms[2].ln.Close()
	ms[2].ln = nil
	two := ms[:2]
	for _, when := range []string{"two of three, fresh", "two of three, restarted"} {
		for _, m := range two {
			m.start(t, urls)
		}
		await(t, when, version.MinClusterVersion, two)
		if when == "two of three, fresh" {
			for _, m := range two {
				m.stop()
			}
		}
	}
	ms[2].start(t, urls)
	await(t, "all three", ownVersion(), ms)
	for _, m := range ms {
		m.stop()
	}
	for _, m := range ms {
		m.start(t, urls)
	}
	await(t, "all three, restarted", ownVersion(), ms)
}
