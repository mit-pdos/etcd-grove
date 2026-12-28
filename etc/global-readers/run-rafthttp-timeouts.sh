#!/usr/bin/env bash
# The check of coordinator-E's condition on `startCell` for rafthttp's timeouts (#102, comment 8039245368): no Go body of the
# axioms that reach `rafthttpInit` loads rafthttp.ConnReadTimeout or ConnWriteTimeout while it runs. Ten axioms, six functions:
# leaseTimeToLive has two axioms and bootstrap four. `-plain` as argument: without the rule on func parameters (main.go).
# Program: every example of examples/etcd, at the pins of examples/go.mod; with `k8s` as first argument, the members and k8s's
# nodes and clients instead (examples/k8s/dist, a Go module of its own); with `etcdmain` as first argument, also
# etcd's own main, whose package embed gives the variables' addresses to package flag.
# With `nomain` as first argument (before `k8s`), only the packages that do not import etcdmain (the gate's run).
more= ; k8s= ; nomain= ; if [ "${1-}" = nomain ]; then nomain=1; shift; fi
if [ "${1-}" = k8s ]; then k8s=1; shift; fi
if [ "${1-}" = etcdmain ]; then more=1; shift; fi
cd "$(dirname "$0")" && export GOTOOLCHAIN=${GOTOOLCHAIN:-go1.27.3}
S=go.etcd.io/etcd/server/v3; E="(*$S/etcdserver.EtcdServer)"; R=$S/etcdserver/api/rafthttp
roots="$E.leaseTimeToLive,$E.monitorClusterVersions,$E.monitorStorageVersion,$S/etcdserver.bootstrap,$R.addPeerToProber,$S/etcdserver/api/v3rpc.logUnaryRequestStats"
controls="$R.newStreamRoundTripper,(*$R.Transport).Start,(*$R.streamWriter).run,$R.startStreamWriter,$E.adjustTicks,$E.Start"
pk="./etcd/... ./k8s/..."; dir=../../examples
if [ -n "$k8s" ]; then pk="./... github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"; dir=$dir/k8s/dist; fi
if [ -n "$more" ]; then controls="$controls,$R.NewListener,$S/embed.StartEtcd,$S/etcdmain.newConfig,(*flag.durationValue).String"; pk="$pk $S/etcdmain"; fi
# `nomain` (the gate's run, since the deployed member imports etcd's main, 2026-12-28): only the packages that do not reach
# etcdmain; those that do are run-rafthttp-flags.sh's, which adds main's flag values. Today: putget's and putgetk's members and
# clients, and the client machines of examples/etcd/dist.
if [ -n "$nomain" ]; then
  [ -n "$more" ] && { echo "run-rafthttp-timeouts.sh: nomain and etcdmain exclude each other" >&2; exit 2; }
  sel=  # a failing `go list` stops the check: it must not count as "does not import etcdmain"
  pkgs=$(cd $dir && go list -tags netgo,osusergo $pk) || { echo "run-rafthttp-timeouts.sh: go list $pk failed" >&2; exit 2; }
  for p in $pkgs; do
    deps=$(cd $dir && go list -tags netgo,osusergo -deps $p) || { echo "run-rafthttp-timeouts.sh: go list -deps $p failed" >&2; exit 2; }
    grep -qx "$S/etcdmain" <<< "$deps" || sel="$sel $p"
  done
  [ -n "$sel" ] || { echo "== no package without etcd's main: nothing to check here (run-rafthttp-flags.sh checks the rest)"; exit 0; }
  pk=$sel
fi
exec go run . "$@" -dir $dir -tags netgo,osusergo -vars "$R.ConnReadTimeout,$R.ConnWriteTimeout" \
  -roots "$roots" -controls "$controls" $pk
