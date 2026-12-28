// Package storagedowngrade is the counterexample to the axiom `EtcdServer.monitorStorageVersion.implOk` as stated until
// #102 item 10's `apply.clusterMMOk` (notes/axiom-review/monitorstorageversion.md): one member, alarm listings of an
// alarm type this etcd does not know, and a cluster version below the member's, set through the server's exported
// version adapter. The storage version's monitor then downgrades the storage, reads the WAL
// (`storage.MinimalEtcdVersion`) and panics on the unknown enum value (issues/etcd-wal-minversion-unknown-enum-panic.md).
package storagedowngrade

import (
	"bytes"
	"context"
	"net"
	"net/url"
	"os"
	"os/exec"
	"strconv"
	"testing"
	"time"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/server/v3/embed"
	"go.etcd.io/etcd/server/v3/etcdserver"
)

const childEnv = "STORAGEDOWNGRADE_ALARM"

func localURL(t *testing.T) url.URL {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	return url.URL{Scheme: "http", Host: l.Addr().String()}
}

// TestProgram is the program, run in a child process by the tests below (it crashes the process).
func TestProgram(t *testing.T) {
	v := os.Getenv(childEnv)
	if v == "" {
		t.Skip("run by the other tests")
	}
	typ, err := strconv.Atoi(v)
	if err != nil {
		t.Fatal(err)
	}
	cfg := embed.NewConfig()
	cfg.Dir = t.TempDir()
	cu, pu := localURL(t), localURL(t)
	cfg.ListenClientUrls, cfg.AdvertiseClientUrls = []url.URL{cu}, []url.URL{cu}
	cfg.ListenPeerUrls, cfg.AdvertisePeerUrls = []url.URL{pu}, []url.URL{pu}
	cfg.InitialCluster = cfg.InitialClusterFromName(cfg.Name)
	e, err := embed.StartEtcd(cfg)
	if err != nil {
		t.Fatal(err)
	}
	defer e.Close()
	<-e.Server.ReadyNotify()
	storage := func() string {
		if v := e.Server.StorageVersion(); v != nil {
			return v.String()
		}
		return "nil"
	}
	for i := 0; i < 100 && storage() != "3.8.0"; i++ {
		time.Sleep(100 * time.Millisecond)
	}
	if storage() != "3.8.0" {
		t.Fatalf("storage version %s", storage())
	}
	list := func() error {
		_, err := e.Server.Alarm(context.Background(), &pb.AlarmRequest{Action: pb.AlarmRequest_GET, Alarm: pb.AlarmType(typ)})
		return err
	}
	if err := list(); err != nil {
		t.Fatal(err)
	}
	// The version change forces a snapshot, and the monitor reads the WAL after it: keep such entries coming.
	for i := 0; i < 16; i++ {
		go func() {
			for list() == nil {
			}
		}()
	}
	etcdserver.NewServerVersionAdapter(e.Server).UpdateClusterVersion("3.7.0")
	time.Sleep(3 * time.Second)
}

func run(t *testing.T, typ string) ([]byte, error) {
	cmd := exec.Command(os.Args[0], "-test.run=^TestProgram$", "-test.v")
	cmd.Env = append(os.Environ(), childEnv+"="+typ, "TMPDIR="+t.TempDir())
	return cmd.CombinedOutput()
}

// TestUnknownAlarmTypeCrashes: the member crashes. The process usually prints the panic. In 2 runs of 300 it exited
// first: the panic unwinds `storage.MinimalEtcdVersion`, whose deferred unlock lets the raft loop save to the WAL that
// `Reopen` had closed, and that is a fatal log ("file already closed").
func TestUnknownAlarmTypeCrashes(t *testing.T) {
	var out []byte
	for i := 0; i < 5; i++ {
		var err error
		out, err = run(t, "99")
		if err != nil && bytes.Contains(out, []byte("could not visit EnumNumber [99]")) {
			return
		}
	}
	t.Fatalf("no panic in 5 runs; last output:\n%s", out)
}

// TestKnownAlarmTypeSurvives is the control: the same program with the alarm type 0 downgrades the storage and lives.
func TestKnownAlarmTypeSurvives(t *testing.T) {
	out, err := run(t, "0")
	if err != nil {
		t.Fatalf("%v:\n%s", err, out)
	}
	if !bytes.Contains(out, []byte(`"new-storage-version":"3.7.0"`)) {
		t.Fatalf("the storage version was not downgraded:\n%s", out)
	}
}
