#!/usr/bin/env bash
# The check of coordinator-E's condition on `startCell` for rafthttp's timeouts (#102, comment 8039245368): no Go body of the
# axioms that reach `rafthttpInit` loads rafthttp.ConnReadTimeout or ConnWriteTimeout while it runs. Ten axioms, six functions:
# leaseTimeToLive has two axioms and bootstrap four. `-plain` as argument: without the rule on func parameters (main.go).
# Program: every example of examples/etcd and examples/k8s, at the pins of examples/go.mod; with `etcdmain` as first argument, also
# etcd's own main, whose package embed gives the variables' addresses to package flag.
more= ; if [ "${1-}" = etcdmain ]; then more=1; shift; fi
cd "$(dirname "$0")" && export GOTOOLCHAIN=${GOTOOLCHAIN:-go1.27.3}
S=go.etcd.io/etcd/server/v3; E="(*$S/etcdserver.EtcdServer)"; R=$S/etcdserver/api/rafthttp
roots="$E.leaseTimeToLive,$E.monitorClusterVersions,$E.monitorStorageVersion,$S/etcdserver.bootstrap,$R.addPeerToProber,$S/etcdserver/api/v3rpc.logUnaryRequestStats"
controls="$R.newStreamRoundTripper,(*$R.Transport).Start,(*$R.streamWriter).run,$R.startStreamWriter,$E.adjustTicks,$E.Start"
pk="./etcd/... ./k8s/..."
if [ -n "$more" ]; then controls="$controls,$R.NewListener,$S/embed.StartEtcd,$S/etcdmain.newConfig,(*flag.durationValue).String"; pk="$pk $S/etcdmain"; fi
exec go run . "$@" -dir ../../examples -tags netgo,osusergo -vars "$R.ConnReadTimeout,$R.ConnWriteTimeout" \
  -roots "$roots" -controls "$controls" $pk
