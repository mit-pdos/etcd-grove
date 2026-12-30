#!/usr/bin/env bash
# The check of coordinator-E's hard condition on rafthttp's timeouts (#102, comment 8041764471; notes/real-startup-plan.md,
# section 14; notes/axiom-review/rafthttp-timeouts/flags.md): with etcd's own main in the program, none of the six functions
# of the ten axioms that take `startCell` of rafthttp.ConnReadTimeout and ConnWriteTimeout can load or store either variable,
# directly, through its address, or through main's flag values (embed's AddFlags keeps both addresses as *flag.durationValue,
# whose String fmt calls and whose Set the flag set calls). -var-stores: a store counts as a load does. Exits 1 if one can, or
# if a control is not reported.
#
#   etc/global-readers/run-rafthttp-flags.sh          both programs below, one after the other
#   etc/global-readers/run-rafthttp-flags.sh one|k8s  one of them
#
# Programs (the pins of each Go module, go1.27.3): `one`, every example of examples/etcd and examples/k8s with etcd's main
# (package etcdmain, added whether or not an example imports it); `k8s`, the members and k8s's nodes and clients of
# examples/k8s/dist (a Go module of its own), whose members run examples/etcd/dist/server and so etcd's main (never skipped). -carriers (carriers.go) is what settles the flag values; -vars the rest, as run-rafthttp-timeouts.sh.
#
# The carriers: *flag.durationValue, and the interfaces it is kept behind or converted to in what the program runs: flag.Value
# (FlagSet.Var), flag.boolFlag (FlagSet.parseOne, UnquoteUsage) and etcd's flags.flagSetter (SetFlagsFromEnv). With them,
# step 1 finds no other conversion of a carrier.
# -type-only reflect.TypeOf: flag.isZeroValue (PrintDefaults) passes a flag.Value to it. reflect.TypeOf's documented result is
# "the reflection Type that represents the dynamic type of i" (go doc reflect.TypeOf): the value is not kept.
# -entry-cut etcdmain.Main>(*cobra.Command).Execute: etcdmain.Main runs cobra's rootCmd only when its second argument is
# "gateway" or "grpc-proxy". The deployment's arguments never are: etcdmain.Main.wp_proof
# (Proof/go_etcd_io/etcd/server/v3/etcdmain/Main.lean, h1 and h2) proves that the argument, a flag.argText, starts with '-'
# and takes neither branch. A top-level theorem over etcd's main runs Main only through that proof.
set -u
cd "$(dirname "$0")" && export GOTOOLCHAIN=${GOTOOLCHAIN:-go1.27.3}
S=go.etcd.io/etcd/server/v3; E="(*$S/etcdserver.EtcdServer)"; R=$S/etcdserver/api/rafthttp; M=$S/etcdmain.Main
roots="$E.leaseTimeToLive,$E.monitorClusterVersions,$E.monitorStorageVersion,$S/etcdserver.bootstrap,$R.addPeerToProber,$S/etcdserver/api/v3rpc.logUnaryRequestStats"
# known to load the variables (the first nine), to store them (config.parse, which also loads them; (*flag.durationValue).Set),
# and to hold main's flag values (newConfig, FlagSet.Parse)
controls="$R.newStreamRoundTripper,(*$R.Transport).Start,(*$R.streamWriter).run,$R.startStreamWriter,$E.adjustTicks,$E.Start,$R.NewListener,$S/embed.StartEtcd,(*flag.durationValue).String,(*$S/etcdmain.config).parse,(*flag.durationValue).Set,$S/etcdmain.newConfig,(*flag.FlagSet).Parse"
carriers="*flag.durationValue,flag.Value,flag.boolFlag,go.etcd.io/etcd/pkg/v3/flags.flagSetter"
go build -o "${TMPDIR:-/tmp}/global-readers.$$" . || exit 2
trap 'rm -f "${TMPDIR:-/tmp}/global-readers.$$"' EXIT
one() {
  local dir=../../examples pk="./etcd/... ./k8s/..." deps
  if [ "$1" = k8s ]; then
    dir=../../examples/k8s/dist; pk="./... github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"
    # k8s's members run examples/etcd/dist/server, which imports etcdmain since the member's choice (2026-12-28): never skipped;
    # if the module stops reaching etcdmain, the run still adds it, as `one` does
    deps=$(cd $dir && go list -deps $pk) || { echo "run-rafthttp-flags.sh: go list -deps $pk failed" >&2; return 2; }
    grep -qx "$S/etcdmain" <<< "$deps" \
      || echo "== program k8s: note: it does not import $S/etcdmain; checked with it added"
  fi
  echo "== program $1"
  "${TMPDIR:-/tmp}/global-readers.$$" -dir $dir -tags netgo,osusergo -vars "$R.ConnReadTimeout,$R.ConnWriteTimeout" -var-stores \
    -carriers "$carriers" -type-only reflect.TypeOf -entries "$M" -entry-cut "$M>(*github.com/spf13/cobra.Command).Execute" \
    -roots "$roots" -controls "$controls" $pk $S/etcdmain
}
st=0
for p in ${1:-one k8s}; do one "$p" || st=1; done
exit $st
