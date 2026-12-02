#!/usr/bin/env bash
# Runs the tests of this directory and of ../gryff-epaxos-trypreaccept-scan-below-row against the
# fork's EPaxos RMW handler (examples/dsverify/gryff/src/gryff), without touching the tree (go test
# -overlay): `run.sh fork [go test args]`, or `run.sh fixed [...]` with fixes.py's fixes applied to a
# copy of the handler (all, or FIXES=F1,F2,...), or `run.sh upstream GRYFF_CHECKOUT [...]` against matthelb/gryff (GOPATH
# mode; the tests' imports rewritten to its package paths, its stale epaxos_test.go left out of the
# build; FIXES=F1,... applies those of fixes.py's fixes to upstream's handler too). GRYFF_THRIFTY=1: thrifty
# replicas (the optimized fast quorum). Environment: GRYFF_RUNS, GRYFF_SEED, GRYFF_STEPS, GRYFF_NS, GRYFF_ALL
# (recovery_test.go's explorer), GRYFF_N/GRYFF_SEED/GRYFF_TRACE (TestGSeed).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
mod=$root/examples/dsverify/gryff
pkg=$mod/src/gryff
mode=${1:-fork}; shift || true
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$mode" = upstream ]; then
  up=$(cd "$1" && pwd); shift
  upkg=$up/src/gryff
  for f in "$here/cluster_test.go" "$here/recovery_test.go" "$here/../gryff-epaxos-trypreaccept-scan-below-row/scan_test.go"; do
    sed -e 's#"gryff/src/\([a-z]*\)"#"\1"#' \
      -e 's#genericsmr.NewReplicaDurable(id, addrs, testThrifty, true, true, false, "", false)#genericsmr.NewReplica(id, addrs, testThrifty, true, true, false, "")#' \
      "$f" > "$tmp/$(basename "$f")"
  done
  extra=""
  for f in "$here"/../gryff-epaxos-{trypreaccept-wrong-buffer,trypreaccept-base-refusal,trypreaccept-nil-instance,trypreaccept-stale-attributes,five-replicas-fast-quorum-rmw}/*_test.go; do
    sed -e 's#"gryff/src/\([a-z]*\)"#"\1"#' "$f" > "$tmp/$(basename "$f")"
    extra="$extra, \"$upkg/zz_$(basename "$f")\": \"$tmp/$(basename "$f")\""
  done
  if [ -n "${FIXES:-}" ]; then
    # upstream with some of fixes.py's fixes (e.g. FIXES=F1,F3, the two crash fixes); F11 does not apply
    python3 "$here/fixes.py" "$upkg/epaxosrmwhandler.go" "$tmp/h.go" "$FIXES"
    extra="$extra, \"$upkg/epaxosrmwhandler.go\": \"$tmp/h.go\""
    case ",$FIXES," in *,F1,*) export GRYFF_FIXED_REG=1;; esac
  fi
  echo "{\"Replace\": {\"$upkg/zz_cluster_test.go\": \"$tmp/cluster_test.go\", \"$upkg/zz_recovery_test.go\": \"$tmp/recovery_test.go\", \"$upkg/zz_scan_test.go\": \"$tmp/scan_test.go\", \"$upkg/epaxos_test.go\": \"\"$extra}}" > "$tmp/overlay.json"
  cd "$upkg"
  # NewReplica (durable) creates its stable store in the working directory
  st=0
  GO111MODULE=off GOPATH=$up go test -vet=off -overlay "$tmp/overlay.json" -run "${RUN:-TestG}" -count=1 "$@" . || st=$?
  rm -f stable-store-replica*
  exit $st
fi
repl="\"$pkg/zz_cluster_test.go\": \"$here/cluster_test.go\", \"$pkg/zz_recovery_test.go\": \"$here/recovery_test.go\", \"$pkg/zz_scan_test.go\": \"$here/../gryff-epaxos-trypreaccept-scan-below-row/scan_test.go\""
for f in "$here"/../gryff-epaxos-{trypreaccept-wrong-buffer,trypreaccept-base-refusal,trypreaccept-nil-instance,trypreaccept-stale-attributes,five-replicas-fast-quorum-rmw}/*_test.go; do
  repl="$repl, \"$pkg/zz_$(basename "$f")\": \"$f\""
done
if [ "$mode" = fixed ]; then
  python3 "$here/fixes.py" "$pkg/epaxosrmwhandler.go" "$tmp/h.go" ${FIXES:-}
  repl="$repl, \"$pkg/epaxosrmwhandler.go\": \"$tmp/h.go\""
  case ",${FIXES:-F1}," in *,F1,*) export GRYFF_FIXED_REG=1;; esac
fi
echo "{\"Replace\": {$repl}}" > "$tmp/overlay.json"
cd "$mod"
go test -vet=off -overlay "$tmp/overlay.json" ./src/gryff -run "${RUN:-TestG}" -count=1 "$@"
