package server

import (
	"os"
	"strconv"
	"strings"
	"time"

	"go.etcd.io/etcd/server/v3/etcdmain"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// Args is the command line with which etcd's own binary runs the member c: c's settings (as
// serverConfig's), and what the proofs do not cover yet turned off: the WAL's purge (--max-wals), the
// downgrade monitor (--downgrade-check-time) and the gRPC gateway. Everything else is etcd's default;
// two of those differ from serverConfig's, which leaves both off: pre-vote and --strict-reconfig-check are on. MainLogger's health endpoints are etcd's metrics address here,
// which also serves /metrics.
func Args(c Config) []string {
	cluster := ""
	for i, p := range c.Cluster {
		if i > 0 {
			cluster += ","
		}
		cluster += p.Name + "=http://" + p.Addr
	}
	gates := "InitialCorruptCheck=" + strconv.FormatBool(c.InitialCorruptCheck) +
		",CompactHashCheck=" + strconv.FormatBool(c.CompactHashCheckTime > 0) +
		",NonBlockingDefrag=" + strconv.FormatBool(!c.BlockingDefrag)
	args := []string{"etcd",
		"--name=" + c.Name,
		"--data-dir=" + etcdstart.DataBase + "/" + c.Name + ".etcd",
		"--wal-dir=" + etcdstart.WALBase + "/" + c.Name + ".etcd/wal",
		"--listen-peer-urls=http://" + c.Peer,
		"--initial-advertise-peer-urls=http://" + c.Peer,
		"--listen-client-urls=http://" + c.Client,
		"--advertise-client-urls=http://" + c.Client,
		"--initial-cluster-state=new",
		"--snapshot-count=" + strconv.FormatUint(c.SnapCount, 10),
		"--snapshot-catchup-entries=" + strconv.FormatUint(c.CatchUp, 10),
		"--quota-backend-bytes=" + strconv.FormatInt(c.Quota, 10),
		"--corrupt-check-time=" + time.Duration(c.CorruptCheckTime).String(),
		"--feature-gates=" + gates,
		"--max-wals=0",
		"--downgrade-check-time=0s",
		"--enable-grpc-gateway=false",
		"--log-level=error",
	}
	if len(c.Discovery) > 0 {
		// etcd takes the cluster's token from the discovery token, and refuses --initial-cluster beside it
		args = append(args, "--discovery-endpoints="+strings.Join(c.Discovery, ","), "--discovery-token="+c.Token)
	} else {
		args = append(args, "--initial-cluster="+cluster, "--initial-cluster-token="+c.Token)
	}
	if c.CompactHashCheckTime > 0 {
		args = append(args, "--compact-hash-check-time="+time.Duration(c.CompactHashCheckTime).String())
	}
	if c.Retention != 0 {
		r := strconv.FormatInt(c.Retention, 10)
		if c.CompactorMode == deployment.CompactorPeriodic {
			r = time.Duration(c.Retention).String()
		}
		args = append(args, "--auto-compaction-mode="+c.CompactorMode, "--auto-compaction-retention="+r)
	}
	if c.Health != "" {
		args = append(args, "--listen-metrics-urls=http://"+c.Health)
	}
	return args
}

// etcdEnvSet says whether the environment has a variable etcd's main takes settings from (ETCD_NAME for
// --name, and so on: pkg/flags' SetFlagsFromEnv) or refuses to start with (one a flag of Args shadows).
func etcdEnvSet() bool {
	for _, e := range os.Environ() {
		if strings.HasPrefix(e, "ETCD_") {
			return true
		}
	}
	return false
}

// notifySocketSet says whether NOTIFY_SOCKET is set: etcd's main notifies that socket (systemd's readiness
// protocol, daemon.SdNotify) once the member is ready, which the proofs do not cover yet.
func notifySocketSet() bool {
	return os.Getenv("NOTIFY_SOCKET") != ""
}

// EtcdMain runs the member c by etcd's own main (etcdmain.Main) on the command line Args(c), after the
// checks of the environment that MainLogger's callers rely on. etcd's main never returns: it exits the
// process on an error.
func EtcdMain(c Config) {
	if proxyEnvSet() || etcdEnvSet() || notifySocketSet() || !inCluster(c) {
		return
	}
	etcdmain.Main(Args(c))
}
