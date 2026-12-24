#!/usr/bin/env bash
# Does anything in the deployments serve http.DefaultServeMux, on which net/http/pprof registers its handlers (#102, comments
# 8028614146 and 8039245368)? Two questions about every function the members, clients and nodes reach:
#  - which load the variable DefaultServeMux: only net/http.serverHandler.ServeHTTP, which does so for a nil Handler;
#  - can an http.Server they build have a nil Handler?
# Arguments: `member` (etcd's deployment), `k8s` (the module examples/k8s/dist), `etcdmain` (etcd's own main).
D=github.com/mit-pdos/etcd-grove/examples; S=go.etcd.io/etcd/server/v3; dir=../../examples
case "$1" in
member) roots="$D/etcd/dist/server.MainDeployment,$D/etcd/dist/client.Orchestrator,$D/etcd/dist/client.NodeDeployment,$D/etcd/dist/readlaunch.Serve,$D/etcd/dist/readlaunch.Node"; pk="./etcd/..." ;;
k8s) roots="$D/k8s/dist.MainDeployment,$D/k8s/dist.Orchestrator,$D/k8s/dist.NodeDeployment,$D/etcd/dist/server.MainDeployment"
     pk="./... $D/etcd/dist/server"; dir=$dir/k8s/dist ;;
etcdmain) roots="$S/etcdmain.Main"; pk="./etcd/... $S/etcdmain" ;;
*) echo "usage: $0 member|k8s|etcdmain"; exit 2 ;;
esac
cd "$(dirname "$0")" && export GOTOOLCHAIN=${GOTOOLCHAIN:-go1.27.3}
bin=$(mktemp) && trap 'rm -f "$bin"' EXIT && go build -o "$bin" . || exit 2
g() { "$bin" "$@" -dir $dir -tags netgo,osusergo -roots "$roots" -controls net/http.ListenAndServe $pk; }
g -vars net/http.DefaultServeMux -except "(net/http.serverHandler).ServeHTTP"; a=$?
g -field net/http.Server.Handler; b=$?
echo "exit: variable $a, field $b"; [ $a = 0 ] && [ $b = 0 ]
