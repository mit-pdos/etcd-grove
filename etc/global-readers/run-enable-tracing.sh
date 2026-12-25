#!/usr/bin/env bash
# Does the Go function of an axiom that states grpc's package fact, or a goroutine it starts, read grpc.EnableTracing?
# notes/axiom-review/enable-tracing/README.md says which axioms, and what follows. Three readers are known: NewServer, handleStream (under
# Serve) and newAttemptLocked (under Invoke and NewStream); -list prints every reader of the program.
# Arguments: `member` (every example of examples/etcd and examples/k8s), `k8s` (the module examples/k8s/dist), `etcdmain` (with etcd's own
# main) or `quepaxa`, then more flags of the tool. The roots are the axioms' functions, whatever their arguments.
S=go.etcd.io/etcd/server/v3; E="(*$S/etcdserver.EtcdServer)"; pb=go.etcd.io/etcd/api/v3/etcdserverpb; g=google.golang.org/grpc; dir=../../examples
roots="context.WithCancel,(*$pb.txnRequestStringer).String,(*$pb.AlarmMember).String,(*$pb.RangeRequest).String,$S/etcdserver.bootstrap"
roots="$roots,$S/storage.NewBackendQuota,$S/etcdserver/txn.WarnOfExpensiveRequest,$S/etcdserver/txn.WarnOfFailedRequest"
roots="$roots,(*$S/auth.authStore).AuthInfoFromTLS,$S/auth.redactToken,(*$S/auth.tokenSimple).genTokenPrefix,$S/auth.newTokenProviderJWT"
roots="$roots,$S/etcdserver/api/v3rpc.logUnaryRequestStats,$g.WithKeepaliveParams"
roots="$roots,$E.monitorClusterVersions,$E.monitorStorageVersion,$E.leaseTimeToLive"
controls="$g.NewServer,(*$g.Server).Serve,(*$g.ClientConn).Invoke,(*$g.ClientConn).NewStream"
kv="(*$pb.kVClient).Range,(*go.etcd.io/etcd/client/v3.watcher).Watch"
# etcdserver/bootstrap.go:463: only if DiscoveryCfg.Endpoints is not empty. The four axioms of bootstrap exclude it or have a WAL (the README).
# BARE=1 leaves the cut out, and bootstrap is reported.
cut="$S/etcdserver.bootstrapNewClusterNoWAL>$S/etcdserver/api/v3discovery.JoinCluster"; if [ -n "$BARE" ]; then cut=; fi
mode=$1; shift
case "$mode" in
member) pk="./etcd/... ./k8s/..."; controls="$controls,$kv" ;;
k8s) pk="./... github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"; dir=$dir/k8s/dist; controls="$controls,$kv" ;;
etcdmain) pk="./etcd/... $S/etcdmain"; controls="$controls,$kv" ;;
quepaxa) # the functions of its axioms (etc/tcb-collections/quepaxa.txt) that a call can run
  p=google.golang.org/protobuf/proto; c=$g/encoding/proto; dir=$dir/dsverify/quepaxa; pk=./...
  roots="encoding/gob.init,github.com/go-redis/redis/v8.init,$g/grpclog.init,$g/internal/binarylog.init,gopkg.in/yaml.v2.init,math/rand.Seed"
  roots="$roots,fmt.Println,strings.ToLower,$p.Equal,(*$c.codecV2).Marshal,(*$c.codecV2).Unmarshal"
  cut=; controls="$controls,(*raxos/replica/src.consensusClient).ESP" ;;
*) echo "usage: $0 member|k8s|etcdmain|quepaxa [flags]"; exit 2 ;;
esac
cd "$(dirname "$0")" && export GOTOOLCHAIN=${GOTOOLCHAIN:-go1.27.3} GOWORK=off
exec go run . "$@" -values -list -dir $dir -tags netgo,osusergo -vars $g.EnableTracing -roots "$roots" -cut "$cut" -controls "$controls" $pk
