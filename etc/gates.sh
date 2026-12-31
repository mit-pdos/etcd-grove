#!/usr/bin/env bash
# The checks a branch passes before it lands on `lean`, in one run (the ones CI runs, plus the
# trust base's and every generator's): the full build, every generated Link.lean, the trust base
# and every collection, the axiom-tok gate, the translations (and the examples' go.mod pins), the generated
# initializers, the issues' front matter, the bounds, auth-mode and client-port mediation checks, the unknown-fields writers' check, rafthttp's timeouts under their axioms (etc/global-readers), the wire trees' fields, the packages' imports and the import tiers. Prints one line per check and exits 1 if any fails.
#
#   etc/gates.sh                     in a checkout whose .lake/packages holds the pinned Perennial
#   LAKE_PACKAGES=.lake/manifest-stdinit.json PERENNIAL_CHECKOUT=/shared/perennial-std-init \
#     etc/gates.sh                   in a worktree that builds against a Perennial checkout
#                                    through a packages manifest (CLAUDE.md, "The Goose
#                                    translations"); PERENNIAL_CHECKOUT is linked as
#                                    .lake/packages/perennial for goose.py and gen-init.py only
#
# Needs elan's lake, go (GOTOOLCHAIN=go1.27.1 is set), python3.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
export PATH=/usr/local/go/bin:$HOME/go/bin:$HOME/.elan/bin:$PATH
export GOTOOLCHAIN=${GOTOOLCHAIN:-go1.27.1}
# Lake's artifact cache (shared by the worktrees, keyed by the build traces' input hashes), restored
# into .lake/build (which tcb-report and the other checks read), so that this build and every
# check's `lake build --no-build` agree on what is up to date. Off with LAKE_ARTIFACT_CACHE=false.
export LAKE_ARTIFACT_CACHE=${LAKE_ARTIFACT_CACHE:-true}
export LAKE_RESTORE_ARTIFACTS=${LAKE_RESTORE_ARTIFACTS:-true}
# tcb-report's Lean runs cached across worktrees as model-param's are (etc/lean_cache.py: keyed by
# the run's whole import closure, proofs included, read off each module's .ilean, since the traces
# Lake restores from its artifact cache list no imports: off from cf71865eb1 to 2026-12-06 for that):
# a group none of whose imports changed is read from the cache. TCB_CACHE= (empty) runs every group.
export TCB_CACHE=${TCB_CACHE-/shared/tmp/tcb-report-cache}
# The Go tests below use Go's own test cache (keyed by the test binary, so by every Go source and
# dependency it is built from, and by the files and environment variables the test reads; only a
# pass is cached): they read Go code only, never the proofs, so a branch that changes no Go code
# reruns none of them (k8s 7e's cluster tests were 4.5 minutes of every landing, 2026-11-18).
# GATES_GO_COUNT=-count=1 reruns them all. For a result to be reused across runs and worktrees
# (each landing is a branch worktree of its own), `gotest` runs them with a stable TMPDIR (Go
# records the variables a test reads: os.MkdirTemp reads TMPDIR; the tests' own directories are
# unique below it) and -trimpath (no worktree path in the test binary). Measured: k8s 7e's
# TestClientErrorTypes 215s, then (cached) in 0.4s.
gocount=${GATES_GO_COUNT-}
pk=()
if [ -n "${LAKE_PACKAGES:-}" ]; then pk=(--packages="$LAKE_PACKAGES"); export LAKE_OPTS="--packages=$LAKE_PACKAGES"; fi
fail=0
pids=()
# The work directory, and the temporary directory of everything the gates run (TMPDIR: the Go
# tests' data directories, go's build directories, the race tests' logs), on the worktree's disk,
# not /tmp: /tmp is a tmpfs of 7.9G shared by every session (3-4G in use), and each etcd member a
# Go test starts preallocates a 64MB WAL there, so under the premise-fix and k8s tests' clusters it
# filled: premisefix/zaplogger's cluster3.StartCluster panicked in etcdserver.NewServer ("failed to
# create WAL", reproduced on a 100MB tmpfs; 2026-11-17). GATES_TMPDIR overrides the parent.
gtmp=${GATES_TMPDIR:-$root/.lake}
mkdir -p "$gtmp"
tmp=$(mktemp -d "$gtmp/gates.XXXXXX")
mkdir -p "$tmp/tmpdir"
export TMPDIR="$tmp/tmpdir"
trap 'rm -rf "$tmp"; unlink_perennial' EXIT
# the Go tests' TMPDIR (above), on a disk, shared by every gate run
gotmp=${GATES_GO_TMPDIR:-/shared/tmp/gates-gotest}
mkdir -p "$gotmp"
gotest() { TMPDIR="$gotmp" GOFLAGS="${GOFLAGS:+$GOFLAGS }-trimpath" go test $gocount "$@"; }

linked=0
link_perennial() {
  if [ ! -e .lake/packages/perennial ] && [ -n "${PERENNIAL_CHECKOUT:-}" ]; then
    mkdir -p .lake/packages && ln -s "$PERENNIAL_CHECKOUT" .lake/packages/perennial && linked=1
  fi
}
unlink_perennial() {
  if [ "$linked" = 1 ]; then rm -f .lake/packages/perennial; rmdir .lake/packages 2>/dev/null; linked=0; fi
}

# 1. the full build, with the sections that read only the sources (`early`, below) running beside it:
# their failures show within a minute or two instead of after the build, and stop it
# (GATES_FAILFAST=0: let the build finish anyway). Measured 2026-11-21: the build is 9-26 min of a
# gate, the checks after it 1-4 min, and most failed landings that day failed a source-only check
# (links, reader-slot, axiom-tok's stale entries are in tcb, gen-init) after the whole build.

# 2-9 read the build (or only the sources) and nothing writes what another reads: they run in
# parallel, each into its own log, printed in this order once all are done (sections that run one
# check after another, e.g. the trust base then its collections, stay sequential inside); `fail` is
# set by each section in its own subshell and collected from its exit status. The translations
# (goose, gen-init) see .lake/packages/perennial linked for the whole parallel step.
sec_links() {
fail=0
# 2. every generated Link.lean
links=ok
# (no mode listed, or an empty Link.lean: the comparison below would pass on nothing, 2026-12-28)
python3 etc/link-modes.py > "$tmp/modes" || links=FAILED
python3 etc/link-modes.py --selftest > "$tmp/lms.log" 2>&1 || { cat "$tmp/lms.log"; links=FAILED; }
while read -r mode file; do
  if ! python3 etc/gen-link.py "$mode" > "$tmp/l.lean" 2>"$tmp/l.err"; then
    echo "links: gen-link $mode failed"; links=FAILED
  elif ! cmp -s "$tmp/l.lean" "$file"; then
    echo "links: $file differs from gen-link $mode"; links=FAILED
  fi
done < "$tmp/modes"
bfile=$(grep -o "> [^ ]*Link.lean" etc/gen-btree-link.py | head -1 | cut -c3-)
if ! python3 etc/gen-btree-link.py > "$tmp/l.lean" 2>/dev/null || ! cmp -s "$tmp/l.lean" "$bfile"; then
  echo "links: $bfile differs from gen-btree-link"; links=FAILED
fi
echo "links: $links"; [ "$links" = ok ] || fail=1
# 2b. RaftTla/'s generated copies of the main tree's raft specs and proofs (raft's `with_tla` build)
if python3 etc/gen-raft-tla.py --check > "$tmp/tla.log" 2>&1; then
  echo "$(tail -1 "$tmp/tla.log")"
else
  echo "gen-raft-tla: FAILED"; tail -10 "$tmp/tla.log"; fail=1
fi
# 2c. The specs and proofs of the generated text methods
if python3 etc/gen-pbtext-proofs.py --check > "$tmp/pt.log" 2>&1; then
  echo "$(tail -1 "$tmp/pt.log")"
else
  echo "gen-pbtext-proofs: FAILED"; tail -10 "$tmp/pt.log"; fail=1
fi
# (the parts RaftNoAx/ and KvRaft/: one summary line each)
if python3 etc/copy-part.py --check > "$tmp/cp.log" 2>&1; then
  grep '^copy-part: [A-Za-z]*: ' "$tmp/cp.log"
else
  echo "copy-part: FAILED"; tail -10 "$tmp/cp.log"; fail=1
fi
return $fail
}

sec_tcb() {
fail=0
# its own memory cap for the axiom-tok gate (systemd-run, where there is one; only where it works: a
# session without a login's polkit rights gets "Access denied", 2026-11-15)
cap=()
if command -v systemd-run > /dev/null 2>&1 && systemd-run --scope -q -p MemoryMax=24G true > /dev/null 2>&1; then
  cap=(systemd-run --scope -q -p MemoryMax=24G)
fi
# 3b's Lean runs, started beside 3's: the axiom-tok gate walks the axioms of .lake/tcb.json, which
# the trust-base check below rewrites; they are run now on the axioms of the .lake/tcb.json already
# here (a previous run's), and used only if the new one lists exactly the same axioms in the same
# order (the same input, so the same output); otherwise run again after it. One lane (TCB_JOBS=1):
# its peak beside 3's Lean runs stays one group's, under 10 GiB.
spec=0
if [ -f .lake/tcb.json ] && python3 etc/axiom-tok-check.py --dump-names > "$tmp/names.spec" 2> /dev/null \
    && [ -s "$tmp/names.spec" ]; then
  ( TCB_JOBS=1 "${cap[@]}" python3 etc/axiom-tok-check.py --lean-only --names "$tmp/names.spec" \
      --raw "$tmp/atok.spec.jsonl" > "$tmp/atok.spec.log" 2>&1; echo $? > "$tmp/atok.spec.status" ) &
  spec_pid=$!; spec=1
fi
# 3. the trust base and every collection (only after a successful build: tcb-report refuses otherwise)
# the lines of tcb-report's --check that name a change of the trust base (printed in full on a failure)
TCB_DIFF_RE='^tcb: (CHANGED meaning|NEW |no fingerprint recorded|gone from the trust base|criterion failure gone|elaboration error)'

if python3 etc/tcb-report.py --check > "$tmp/tcb.log" 2>&1; then
  echo "tcb: $(grep 'trust base matches' "$tmp/tcb.log" | tail -1 | sed 's/^tcb: //')"
else
  echo "tcb: FAILED"
  # every CHANGED/NEW/gone line in full (an approval is made against this list: a truncated one hid 9
  # of 21 re-recorded fingerprints, 2026-12-17, #91), then the tail of the rest
  grep -E "$TCB_DIFF_RE" "$tmp/tcb.log"
  grep -v "root theorems\|distinct trust bases" "$tmp/tcb.log" | grep -vE "$TCB_DIFF_RE" | tail -20; fail=1
fi
# its selftest: which `opaque`s etc/tcb-report.lean counts, on an environment of its own (seconds)
python3 etc/tcb-report.py --selftest > "$tmp/tcbs.log" 2>&1 || { echo "tcb selftest: FAILED"; tail -10 "$tmp/tcbs.log"; fail=1; }
# and its cache's key: the import closure off the .ileans, on a synthetic build (under a second)
python3 etc/lean-cache-test.py > "$tmp/lct.log" 2>&1 || { echo "lean-cache-test: FAILED"; grep FAIL "$tmp/lct.log"; fail=1; }
# the refusal gate of the baseline writers (`--check --update` of tcb-report and pin-check write
# nothing after a failed or partial build, #91), on a synthetic build (under a second)
python3 etc/update-guard-test.py > "$tmp/ugt.log" 2>&1 || { echo "update-guard-test: FAILED"; grep "FAIL\|Error" "$tmp/ugt.log"; fail=1; }
# the collections, in one run (the JSON loaded once; each collection checked as on its own: 68
# runs of 5.6s each, nearly all of it parsing the JSON, took six minutes), beside the axiom-tok gate
# below: both only read the .lake/tcb.json the check above wrote
ncoll=$(ls etc/tcb-collections/*.txt | wc -l)
( python3 etc/tcb-report.py --reuse --collection etc/tcb-collections/*.txt --check > "$tmp/c.log" 2>&1
  echo $? > "$tmp/c.status" ) &
coll_pid=$!
# 3a. no proof steps into Perennial's `fmt.Errorf` model outside the reviewed declarations (the proof
# terms, as etc/tcb-report.lean marks them; reads the .lake/tcb.json the trust-base check above
# wrote, so after it, in this section)
python3 etc/errorf-wrap-check.py --reuse || fail=1
# 3a'. every theorem that steps into a Go function's body as its proof has a name the verified-code
# counters credit, `<F>.wp_proof<Variant>` (the proof terms, as etc/tcb-report.lean lists them; also
# reads the .lake/tcb.json above)
python3 etc/proof-names-check.py --reuse || fail=1
# 3b. the axiom-tok gate (per-type stage B, Scope r5 §5.1): no trusted statement lets its user
# obtain tokens or resources it chose beyond what it gives, but for the entries of
# etc/axiom-tok-allow.txt; reads the .lake/tcb.json the trust-base check above wrote (so after it,
# in this section; its Lean runs from above when they walked the same axioms). A full run: about
# 6 minutes interpreted, 75s native (2026-11-17), 9 GiB peak per group.
atok=(--raw "$tmp/atok.jsonl")
atok_from="run after the trust-base check"
if [ "$spec" = 1 ]; then
  wait "$spec_pid"
  python3 etc/axiom-tok-check.py --dump-names > "$tmp/names.now" 2> /dev/null
  if [ "$(cat "$tmp/atok.spec.status" 2>/dev/null)" = 0 ] && [ -s "$tmp/names.now" ] \
      && cmp -s "$tmp/names.spec" "$tmp/names.now"; then
    cp "$tmp/atok.spec.jsonl" "$tmp/atok.jsonl"
    atok=(--reuse-raw "$tmp/atok.jsonl"); atok_from="Lean runs beside the trust-base check"
  else
    atok_from="run after the trust-base check: its axioms changed"
  fi
fi
if "${cap[@]}" python3 etc/axiom-tok-check.py --check "${atok[@]}" > "$tmp/atok.log" 2>&1; then
  echo "axiom-tok: $(tail -1 "$tmp/atok.log" | sed 's/^axiom-tok: //') ($atok_from)"
else
  echo "axiom-tok: FAILED ($atok_from)"; grep -A40 "need an entry (rule 8)\|^Unknown\|^Truncations\|^Entry keys\|^Stale\|FAILED\|Error\|error" "$tmp/atok.log" | head -40; fail=1
fi
# 3c. the pin gate (etcd-grove#94): every function-table entry an axiom's statement depends on is
# pinned by a `FuncUnfold`/`MethodUnfold` of a class the axiom takes, but for the known findings of
# etc/pin-baseline.txt (which only shrinks); reads the .lake/tcb.json the trust-base check above wrote
# (its own cap: the largest group's run peaks near 28 GiB, 2026-12-15)
pcap=()
[ ${#cap[@]} -gt 0 ] && pcap=(systemd-run --scope -q -p MemoryMax=48G)
if "${pcap[@]}" python3 etc/pin-check.py --check > "$tmp/pin.log" 2>&1; then
  echo "pin: $(tail -1 "$tmp/pin.log" | sed 's/^pin-check: //')"
else
  echo "pin: FAILED"; grep "NEW \|STALE \|FAILED\|Error\|error\|exited" "$tmp/pin.log" | head -40; fail=1
fi
# its selftests (etc/pin-tests/: the rows G-1/G-2 clear, and the negative cases that stay flagged)
"${cap[@]}" python3 etc/pin-check.py --selftest > "$tmp/pins.log" 2>&1 && echo "pin selftest: $(tail -1 "$tmp/pins.log" | sed 's/^pin-check: selftest: //')" || { echo "pin selftest: FAILED"; grep "FAIL\|error\|exited" "$tmp/pins.log" | head -20; fail=1; }
# 3d. nothing says what (*http.response).ReadFrom, EnableFullDuplex and SetReadDeadline do: the listener contract does not
# cover a handler that reaches them (Proof/net/ListenerOk.lean). A walk over the elaborated entries, axioms and classes of every
# environment, with its self-tests; reads the .lake/tcb.json above (its axioms must all be walked)
"${pcap[@]}" python3 etc/response-readfrom-check.py || fail=1
# 3e. nothing gives a proof the standard logger's writer or memory (`log.std`, `log.SetOutput`, ...): `ServerServe_implOk` with a nil
# `ErrorLog` would then be refutable. The mentions in every environment's constants, and pinned texts, with its self-tests (about 20 s)
"${pcap[@]}" python3 etc/stdlog-check.py || fail=1
# 3f. no spec or model of an HTTP client that follows redirects without a check of the target (`redirLastOk`): a followed `Location` can name a
# gRPC address, where `GET /..` makes `grpcCliPI_first` false. Every environment's constants, with its self-tests (about a minute)
"${pcap[@]}" python3 etc/redirect-check.py || fail=1
# its selftests, and the real axioms they name (`real-pass`) in the run above
"${cap[@]}" python3 etc/axiom-tok-check.py --selftest --reuse-raw "$tmp/atok.jsonl" > "$tmp/atoks.log" 2>&1 || { echo "axiom-tok selftest: FAILED"; grep "FAIL\|error" "$tmp/atoks.log" | head -20; fail=1; }
# the polarity walk of the axiom reviews (etc/polwalk.py): its self-test only (seconds), on toy axioms; the walk itself is run
# by hand on a change's definitions
"${cap[@]}" python3 etc/polwalk.py --selftest > "$tmp/polw.log" 2>&1 && echo "$(tail -1 "$tmp/polw.log")" || { echo "polwalk selftest: FAILED"; grep -v "^  ok" "$tmp/polw.log" | head -10; fail=1; }
wait "$coll_pid"
coll_ok=$(grep -c "^tcb: trust base matches" "$tmp/c.log")
coll_bad=$((ncoll - coll_ok))
if [ "$(cat "$tmp/c.status" 2>/dev/null)" != 0 ] || [ "$coll_bad" != 0 ]; then
  [ "$coll_bad" != 0 ] || coll_bad="?"
  grep "^tcb: collection .*: FAILED" "$tmp/c.log" | sed 's/^tcb: //'
  grep -E "$TCB_DIFF_RE" "$tmp/c.log"
  grep -v "root theorems\|distinct trust bases\|^tcb: trust base matches" "$tmp/c.log" | grep -vE "$TCB_DIFF_RE" | tail -20; fail=1
fi
echo "collections: $coll_ok match, $coll_bad differ"
return $fail
}

sec_goose() {
fail=0
# 4. the translations and the examples' go.mod pins, 5. the generated initializers
# its selftest: a stray entry in a project's pbtext lists or record fails --check
python3 etc/goose.py --selftest > "$tmp/gooses.log" 2>&1 && tail -1 "$tmp/gooses.log" || { echo "goose selftest: FAILED"; tail -10 "$tmp/gooses.log"; fail=1; }
if python3 etc/goose.py --check > "$tmp/goose.log" 2>&1; then
  echo "goose: ok ($(grep -c 'is up to date' "$tmp/goose.log") projects up to date)"
else
  gst=$?
  echo "goose: FAILED (exit $gst)"; grep "^goose.py:" "$tmp/goose.log" | grep -v "up to date" | head -20; fail=1
  # an exception (a translator or git command that failed, or was killed: a traceback) prints no
  # `goose.py:` line; its end says what failed (json-slice's pin bump, 2026-12-04, failed so)
  if ! grep "^goose.py:" "$tmp/goose.log" | grep -qv "up to date"; then
    grep -v "^+ " "$tmp/goose.log" | tail -25
  fi
fi
# 4a. every internal/gomodel.toml says what the pinned Perennial's does (its Go files are the pin's,
# materialized by goose.py: etc/gomodels.py)
if python3 etc/gomodels.py check > "$tmp/gomodels.log" 2>&1; then
  echo "gomodels: ok"
else
  echo "gomodels: FAILED"; tail -10 "$tmp/gomodels.log"; fail=1
fi
if python3 etc/gen-init.py --check > "$tmp/init.log" 2>&1; then
  echo "gen-init: $(tail -1 "$tmp/init.log" | sed 's/^gen-init: //')"
else
  echo "gen-init: FAILED"; tail -10 "$tmp/init.log"; fail=1
fi
# QuePaxa's protobuf axioms' condition (notes/axiom-review/dsv-fix6/quepaxa-pb-2.md, finding 1): no
# hand-written package-level initializer in the packages declaring its message types
if python3 etc/pb-init-check.py > "$tmp/pbinit.log" 2>&1; then
  echo "pb-init: ok"
else
  echo "pb-init: FAILED"; head -10 "$tmp/pbinit.log"; fail=1
fi
# gryff's machine boot (etc/gen-gryff-boot.py, from gryffnet's PkgTable; notes/gryff-plain-plan.md)
if python3 etc/gen-gryff-boot.py --check > "$tmp/gryffboot.log" 2>&1; then
  echo "gen-gryff-boot: ok"
else
  echo "gen-gryff-boot: FAILED"; tail -3 "$tmp/gryffboot.log"; fail=1
fi
# the library drivers' boot tables (etc/gen-driver-boottable.py, from each server command's PkgTable)
if python3 etc/gen-driver-boottable.py --check > "$tmp/driverboot.log" 2>&1; then
  echo "$(tail -1 "$tmp/driverboot.log")"
else
  echo "gen-driver-boottable: FAILED"; tail -3 "$tmp/driverboot.log"; fail=1
fi
# the dsverify kits' generated plumbing (etc/dsv/kitgen.py, from each kit file's KITGEN: the
# commands' mains, the statements, TopLevelDefs, the proofs' skeletons, Mains, the boot tables; and
# the kits' codecs through their generators): after gen-init, whose PkgTables the boot tables read
if python3 etc/dsv/kitgen.py --check > "$tmp/kitgen.log" 2>&1; then
  echo "$(tail -1 "$tmp/kitgen.log")"
else
  echo "kitgen: FAILED"; tail -10 "$tmp/kitgen.log"; fail=1
fi
# the plain examples' challenge configurations (etc/challenges/*.toml, etc/challenge-export.py --check:
# each loads, its statement names its theorem, and its plan holds (gives no proof, imports nothing of
# the example it does not give); pure Python, no export written; ~20s)
if python3 etc/challenge-export.py --check > "$tmp/chexport.log" 2>&1; then
  echo "$(tail -1 "$tmp/chexport.log")"
else
  echo "challenge-export: FAILED"; tail -5 "$tmp/chexport.log"; fail=1
fi
# hraft's codec proofs (Hraft/Proof/.../hraftnet/Codec{Enc,Dec,LawsProof,Rcv}.lean, generated
# from rpc_gen.go's structs by etc/hraft-codec.py; and the traced deployment's, examples/antithesis)
if python3 etc/hraft-codec.py --check > "$tmp/hraftcodec.log" 2>&1; then
  echo "hraft-codec: ok"
else
  echo "hraft-codec: FAILED (run etc/hraft-codec.py)"; head -10 "$tmp/hraftcodec.log"; fail=1
fi
# SpecPlan's generated package-init specs (SpecPlan/Spec/PkgInit/, etc/gen-specs-pkginit.py): a
# stale one can still build, so only this check sees it (putget-dist, 2026-11-23)
if python3 etc/gen-specs-pkginit.py --check > "$tmp/specpkginit.log" 2>&1; then
  echo "gen-specs-pkginit: ok"
else
  echo "gen-specs-pkginit: FAILED (run etc/gen-specs-pkginit.py)"; head -10 "$tmp/specpkginit.log"; fail=1
fi
# the k8s API objects' deep values and deep copies, and the Goose configuration they translate
# (Proof/k8s_io/api/Deep.lean, Proof/k8s_io/api/DeepCopy/, the generated blocks of the tomls)
if python3 etc/gen-k8s-deep.py --check > "$tmp/k8sdeep.log" 2>&1; then
  echo "gen-k8s-deep: ok"
else
  echo "gen-k8s-deep: FAILED"; tail -5 "$tmp/k8sdeep.log"; fail=1
fi
# the trusted protobuf schemas (PbSchema.lean's generated region) are the registered descriptors'
# (models/pbdesc, run in examples/; etc/gen-pbschema.py, protobuf stage 0')
if python3 etc/gen-pbschema.py --check > "$tmp/pbschemagen.log" 2>&1; then
  echo "$(tail -1 "$tmp/pbschemagen.log")"
else
  echo "gen-pbschema: FAILED"; tail -10 "$tmp/pbschemagen.log"; fail=1
fi
# the premises of `InternalRaftStringer.String.spec` cover every message an `InternalRaftRequest` can hold,
# by the same descriptors (etc/irr-levels-check.py, with its negative tests; seconds)
python3 etc/irr-levels-check.py --selftest || fail=1
# the hand-written wire trees (`VTree`s, proto/Store.lean) have the fields of the generated Go structs,
# by name, order and type (etc/pbtree-check.py, about 5 s; it fails on a tree it cannot parse). The
# trees listed in etc/pbtree-known.txt differ, leaving fields out (notes/axiom-review/wire-trees-trace.md); the list only shrinks
if python3 etc/pbtree-check.py --check > "$tmp/pbtree.log" 2>&1; then
  echo "$(tail -1 "$tmp/pbtree.log")"
else
  echo "pbtree-check: FAILED"; tail -30 "$tmp/pbtree.log"; fail=1
fi
# a message model accepted as protobuf's codec (`CodecOk`) is of a Go type whose methods pbgen generates (goose.py --check
# above regenerates them): the statement's list of them (`pbgenTys`) is the projects' roots, and no such method is hand-written
python3 etc/gen-pbgen-tys.py --selftest > "$tmp/pbgentys.log" || { echo "gen-pbgen-tys selftest: FAILED"; fail=1; }
python3 etc/gen-pbgen-tys.py --check || fail=1
# every axiom returning holding an RWMutex reader slot charges a token (begin-tok; reads the sources,
# and the Go sources in .lake/goose that goose.py above clones: so after it, in this section)
python3 etc/reader-slot-check.py || fail=1
# the lease axioms' ordering gate (#50 F2/F7, notes/axiom-review/f7-combined.md section 3): the six
# lease axioms reading `Γ.ls mid` are linked only once every serve axiom of etcd's table ties the
# member's lessor to `Γ.ls mid` (source only; with its self-test)
python3 etc/lease-order-check.py --selftest > /dev/null || { echo "lease-order selftest: FAILED"; fail=1; }
python3 etc/lease-order-check.py || fail=1
# every registration on etcd's client port has a row in etc/auth-table.txt with the specs that carry
# its access check, none weaker than etc/auth-mediation-baseline.txt (notes/auth-mediation-scope.md,
# M0; reads the Go sources in .lake/goose that goose.py above clones, and the specs: so after it)
if python3 etc/auth-mediation-check.py --check > "$tmp/authmed.log" 2>&1; then
  echo "$(tail -1 "$tmp/authmed.log")"
else
  echo "auth-mediation: FAILED"; grep -v "^auth-mediation: ok" "$tmp/authmed.log" | head -20; fail=1
fi
# what etcd's main initializes and the model does not is what etc/omitted-inits.txt lists, and each line's class holds
# (needs go and the Go sources in .lake/goose that goose.py above clones: so after it; about 10 s)
python3 etc/omitted-inits.py --check | tail -20; [ ${PIPESTATUS[0]} = 0 ] || { echo "omitted-inits: FAILED"; fail=1; }
return $fail
}

sec_models() {
fail=0
# 5b. the per-type message models (stage A): no trusted statement lets its user choose a message
# model (etc/model-param-check.py, rules 1-7 with their negative tests), and the trusted protobuf
# schemas agree with the Go descriptors (etc/pbschema-check.py, with its negative tests); both read
# the built .oleans, so only after a successful build
# (its Lean runs are cached across worktrees by a content hash of their inputs; `--no-cache` to bypass)
python3 etc/model-param-check.py || fail=1
# every registered message model's `send` holds a cell of the message (etc/send-check.py, with its negative
# tests; notes/axiom-review/send-weak.md: five that did not made Server.Serve's axiom false); under a minute
python3 etc/send-check.py || fail=1
# phase 7 S2 (O2): the specs a service table holds reach no HeapGS (etc/heapfree-check.py)
python3 etc/heapfree-check.py || fail=1
python3 etc/pbschema-check.py || fail=1
# our models of real packages declare their structs as the packages do, or say why not: reflection and `%v`
# read the model's fields (etc/model-fields-check.py; seconds)
python3 etc/model-fields-check.py || fail=1
# raft-entsize: etcd's bootstrapped raft configuration has MaxSizePerMsg = 2^20 (`rnStartCfg`'s
# `maxMsg`, a field of the bootstrap contract; examples/entsize, about a second)
if (cd examples && GOWORK=off gotest ./entsize/ > "$tmp/entsize.log" 2>&1); then
  echo "entsize: ok"
else
  echo "entsize: FAILED"; tail -10 "$tmp/entsize.log"; fail=1
fi
# the reflect and unsafe requirement snippets (examples/specreq/{reflect,unsafe}/doc.go): each Req*
# runs without a panic, each MustPanic* panics with Go's message, and the minimized copies agree with
# encoding/json and net/rpc (TestMirrors); under a second
if (cd examples && GOWORK=off gotest -count=1 ./specreq/reflect/ ./specreq/unsafe/ > "$tmp/specreq.log" 2>&1); then
  echo "specreq-reflect: ok"
else
  echo "specreq-reflect: FAILED"; tail -10 "$tmp/specreq.log"; fail=1
fi
# the net extension's sticky read errors (D1 v3.5, notes/net-sticky-read.md): the loopback tests
# of examples/net/semantics/sticky_test.go, the evidence of ReadAvail's `sys` clause, measured on
# the gates' Linux (the network-namespace test, sticky_netns_test.go, needs root: it skips here)
if (cd examples && GOWORK=off gotest -count=1 -run '^TestSticky' ./net/semantics/ > "$tmp/sticky.log" 2>&1); then
  echo "net-sticky: ok"
else
  echo "net-sticky: FAILED"; tail -10 "$tmp/sticky.log"; fail=1
fi
# protobuf stages S1/S2 (#37): the wire codecs' vectors modules EntryWireVectors.lean,
# MessageWireVectors.lean, RecordWireVectors.lean, ConfChangeWireVectors.lean and apply/IrrWireVectors.lean (whose #guards the build checks against the Lean
# codecs) are what examples/pbschema/wirevectors{,_s2,_cc1}_test.go generate from protobuf-go
# (examples/go.mod's pin); TestMessageDepthLimit checks the decoder's recursion limit in Go
if (cd examples && GOWORK=off gotest -run '^(TestWireVectors|TestMessageWireVectors|TestRecordWireVectors|TestConfChangeWireVectors|TestIrrWireVectors|TestMessageDepthLimit)$' ./pbschema/ > "$tmp/wirevec.log" 2>&1); then
  echo "wirevectors: ok"
else
  echo "wirevectors: FAILED"; tail -10 "$tmp/wirevec.log"; fail=1
fi
# QuePaxa's hand-written Consensus schemas (QuePaxa/Proof/raxos/replica/src/PbConsensusSchema.lean, #37 S4)
# against the registered descriptors, so that schema drift fails (its own Go module)
if (cd examples/dsverify/quepaxa && GOWORK=off gotest -p 4 -run '^TestConsensusSchemas$' ./examples/raxospb/ > "$tmp/qpxschema.log" 2>&1); then
  echo "quepaxa-schemas: ok"
else
  echo "quepaxa-schemas: FAILED"; tail -10 "$tmp/qpxschema.log"; fail=1
fi
# the library models (models/, models/README.md; notes/dsverify-net-port-plan.md phase 5): every
# generated codec is exactly its generator's output for its derived input (pbgen: the roots'
# descriptors; --check), every protobuf.toml in the tree (but old/) is one of them, the codec helpers
# against protowire, unicode/utf8 and encoding/json, the generated codecs against protobuf-go and
# encoding/json, pbgen's and jsongen's random differential tests and refusals
# (models/internal/{pbgenrand,jsongenrand}), and pbgen's and jsongen's codecs of etcd's types
# (examples/models/{pbetcd,jsonetcd})
nm=0
# each models sub-check that fails records which one, so a failure names its step (flakes on 2026-12-04 named none),
# with the end of its output, unfiltered: nm.log's last 60 lines at that moment (the summary below greps nm.log, and
# $tmp is deleted; a jsonmodel_forks.py failure's text was lost that way, 2026-12-28)
nmfail() { { echo "models: FAILED step: $1; the log's last 60 lines, the step's own at the end:"; tail -60 "$tmp/nm.log" | sed 's/^/  | /'; } >> "$tmp/nmsteps.log"; nm=1; }
: > "$tmp/nmsteps.log"
: > "$tmp/nm.log"
# (a third field --pbmodel or --pbtext: the same-package methods, written into the packages under the
# second; pbdifftest's are committed, etcd's are made in a scratch copy of the forks, below)
pbinputs="models/internal/pbdifftest/protobuf.toml:models/internal/pbdifftest/codec:codec
models/internal/pbdifftest/protobuf.toml:models/internal/pbdifftest:--pbmodel
models/internal/pbdifftest/protobuf.toml:models/internal/pbdifftest:--pbtext
examples/models/pbetcd/protobuf.toml:examples/models/pbetcd:pbetcd"
for x in $pbinputs; do
  IFS=: read -r t o p <<< "$x"
  if [ "$p" = --pbmodel ] || [ "$p" = --pbtext ]; then
    python3 models/protobuf/pbgen.py "$t" "$o" "$p" --check >> "$tmp/nm.log" 2>&1 || nmfail "python3 models/protobuf/pbgen.py t o $p --check"
  else
    python3 models/protobuf/pbgen.py "$t" "$o" --pkg "$p" --check >> "$tmp/nm.log" 2>&1 || nmfail 'python3 models/protobuf/pbgen.py t o --pkg p --check'
  fi
done
# the same-package methods' prefix: no Go code names it but the generated files, the proto model and
# their tests (#37, D1's condition 1: no other code may reach the methods; golang/protobuf's model calls
# `PbModelCompactText` in `CompactTextString`); also not pbdesc (which
# refuses a type that has the prefix), pbgenrand's tests of that refusal and of the methods, embedcheck
# and the S1 vectors' test (which name it in comments)
if git grep -n -E '\bPbModel\w*|\bpbmodel(codec|atomic)\b' -- '*.go' ':!*pbmodel_gen.go' ':!*pbmodel_gen_test.go' ':!*pbtext_gen.go' ':!*pbtext_gen_test.go' \
     ':!models/pbtexttest/pbtexttest.go' ':!models/pbtext/pbtext.go' \
     ':!models/protobuf-go/' ':!models/internal/pbmodeltest/' ':!models/internal/pbgenrand/cache_test.go' \
     ':!models/golang-protobuf/proto/model.go' ':!models/golang-protobuf/proto/text_encode.go' \
     ':!models/pbdesc/pbdesc.go' ':!models/internal/pbgenrand/orders_test.go' \
     ':!models/internal/pbgenrand/pbgenrand_test.go' ':!examples/models/pbetcd/embedcheck/main.go' \
     ':!examples/pbschema/d1post_test.go' ':!examples/axiomcx/grpccodecok/grpccodecok_test.go' ':!old/' >> "$tmp/nm.log" 2>&1; then
  echo "models: Go code outside the generated files names the PbModel prefix (above)" >> "$tmp/nm.log"; nmfail 'git grep: Go code outside the generated files names the PbModel prefix'
fi
# not modelled is stuck (models/README.md, "Not modelled: stuck"; #37, the S3 review's item 1, and
# the 2026-11-23 decision): no model, generated codec or generator panics with a not-modelled value
# (a panic can be recovered, which would add behaviors the library does not have), and every
# not-modelled point calls a stuck stub, whose Lean model is Perennial's `internal.gomodel.Stuck.impl`
# (a stuck `Panic`), never a bare `select {}` (whose WP proves anything after it)
if git grep -n -E '\b[Nn]otModelled\b' -- 'models/*.go' 'models/*.py' 'examples/*.go' ':!*_test.go' \
     >> "$tmp/nm.log" 2>&1; then
  echo "models: a not-modelled point is a NotModelled panic, not stuck (above)" >> "$tmp/nm.log"; nmfail 'git grep: a not-modelled point is a NotModelled panic, not stuck'
fi
python3 etc/models-stuck-check.py >> "$tmp/nm.log" 2>&1 || nmfail 'python3 etc/models-stuck-check.py'
# pbtext's `Choose` (protobuf-go's second space) is a free boolean in every translation, never its Go body
{ python3 etc/pbtext-choose-check.py && python3 etc/pbtext-choose-check.py --selftest; } >> "$tmp/nm.log" 2>&1 || nmfail 'python3 etc/pbtext-choose-check.py'
for t in $(git ls-files '*protobuf.toml' ':!old/'); do  # old/: reference copies, not built
  grep -q "^$t:" <<< "$pbinputs" || { echo "models: $t is not checked by the gates (add it)" >> "$tmp/nm.log"; nm=1; }
done
# jsongen: every toml with a [json] table (but in old/) is checked (the dump by reflection included);
# jsongen's random-type differential test and refusals run in models' go test (internal/jsongenrand)
jsoninputs="models/internal/jsondifftest/json.toml:models/internal/jsondifftest/codec:codec
models/internal/jsonvsr/json.toml:models/internal/jsonvsr/codec:codec
examples/models/jsonetcd/json.toml:examples/models/jsonetcd:jsonetcd
models/internal/jsonpkgtest/json.toml:models/internal/jsonpkgtest:jsonpkgtest
examples/dsverify/vr/examples/vsrnet/json.toml:examples/dsverify/vr/examples/vsrnet:vsrnet"
for x in $jsoninputs; do
  IFS=: read -r t o p <<< "$x"
  python3 models/json/jsongen.py "$t" "$o" --pkg "$p" --check >> "$tmp/nm.log" 2>&1 || nmfail 'python3 models/json/jsongen.py t o --pkg p --check'
done
# (#24 J3) jsongen's same-package methods (JSONModel*, which the encoding/json model's dispatch calls
# by a value's method set) are reserved: no Go code but the generated json_model_gen*.go files and
# the model's dispatch (models/encoding/json) names them; the generated methods against the real
# encoding/json (the netmodel build's test of internal/jsonpkgtest), and in the forks' packages of
# etc/goose.py's jsonmodel_roots (examples/models/jsonetcd/jsonmodel_forks.py, which also checks the
# names in the forks at the pins)
if git grep -nE '\bJSONModel[A-Za-z]*' -- '*.go' ':!old/' ':!**/json_model_gen.go' ':!**/json_model_gen_test.go' \
     ':!models/encoding/json/' >> "$tmp/nm.log" 2>&1; then
  echo "models: Go code other than the generated methods names JSONModel* (above)" >> "$tmp/nm.log"; nmfail 'git grep: Go code other than the generated methods names JSONModel*'
fi
(cd models && GOWORK=off gotest -tags netmodel -run '^TestJSON' ./internal/jsonpkgtest/) >> "$tmp/nm.log" 2>&1 || nmfail 'cd models  GOWORK=off gotest -tags netmodel -run TestJSON ./internal/j'
# (jsongen_core.py, READS) the generated methods read only the encoded fields, through the value's
# address, as encoding/json does: concurrent stores of unexported fields under -race (reads_test.go)
(cd models && GOWORK=off gotest -race -tags netmodel -run '^TestJSONReads' ./internal/jsonpkgtest/) \
  >> "$tmp/nm.log" 2>&1 || nmfail 'models jsonpkgtest TestJSONReads -race'
python3 examples/models/jsonetcd/jsonmodel_forks.py >> "$tmp/nm.log" 2>&1 || nmfail 'python3 examples/models/jsonetcd/jsonmodel_forks.py'
# (the k8s module's roots, project k8s-apiserver: the continue token, at its own apiserver pin)
python3 examples/models/jsonetcd/jsonmodel_forks.py --module examples/k8s/etcd3 >> "$tmp/nm.log" 2>&1 || nmfail 'python3 examples/models/jsonetcd/jsonmodel_forks.py --module examples/k8s/etcd3'
# (swiftpaxos-plain, craq-plain, epaxos-plain, gryff-plain, hraft-plain, 2026-12-01) net/rpc codecs of the
# plain examples (the kits' are kitgen's `codecs`; hraft's driver and its traced deployment: until
# 2026-12-01 kit hraft's `codecs`)
for x in "examples/dsverify/swiftpaxos/examples/swiftnet/rpc.toml:examples/dsverify/swiftpaxos/examples/swiftnet:swiftnet" \
         "examples/dsverify/craq/examples/craqnet/rpc.toml:examples/dsverify/craq/examples/craqnet:craqnet" \
         "examples/dsverify/epaxos/examples/epaxosnet/rpc.toml:examples/dsverify/epaxos/examples/epaxosnet:epaxosnet" \
         "examples/dsverify/epaxos-star/examples/epaxosnet/rpc.toml:examples/dsverify/epaxos-star/examples/epaxosnet:epaxosnet" \
         "examples/dsverify/gryff/examples/gryffnet/rpc.toml:examples/dsverify/gryff/examples/gryffnet:gryffnet" \
         "examples/dsverify/gryff-star/examples/gryffnet/rpc.toml:examples/dsverify/gryff-star/examples/gryffnet:gryffnet" \
         "examples/dsverify/hraft/examples/hraftnet/rpc.toml:examples/dsverify/hraft/examples/hraftnet:hraftnet" \
         "examples/dsverify/hraft/examples/antithesis/rpc.toml:examples/dsverify/hraft/examples/antithesis:antithesis"; do
  IFS=: read -r t o p <<< "$x"
  python3 models/net/rpc/rpcgen.py "$t" "$o" --pkg "$p" --check >> "$tmp/nm.log" 2>&1 || nmfail 'python3 models/net/rpc/rpcgen.py t o --pkg p --check'
done
for t in $(git grep -l '^\[json\]' -- '*.toml' ':!old/'); do  # old/: reference copies, not built
  grep -q "^$t:" <<< "$jsoninputs" || { echo "models: $t is not checked by the gates (add it)" >> "$tmp/nm.log"; nm=1; }
done
# (the models' Go is go1.27.3's, etc/goose.py's GO_TOOLCHAIN: net/http's golden transcripts and the
# overlays of net/rpc, net/http and encoding/json are of that release, not of the gates' go1.27.1)
# -timeout 30m: internal/jsongenrand's TestRandomTypes takes ~9-14 min (854 s alone on tundra), over go test's
# default 10m when the VM is loaded; it failed i85-land3's gates twice that way (2026-12-04)
(cd models && export GOTOOLCHAIN=go1.27.3 && GOWORK=off go vet ./... && GOWORK=off gotest -timeout 30m ./...) \
  >> "$tmp/nm.log" 2>&1 || nmfail 'models go vet + go test ./... (incl. jsongenrand)'
# protobuf-go's size cache (models/internal/pbcachetest, #37's S3 design): its characterisation tests
# run above; again under -race, for the concurrent Size/Marshal of a shared message
(cd models && export GOTOOLCHAIN=go1.27.3 && GOWORK=off gotest -race ./internal/pbcachetest/) \
  >> "$tmp/nm.log" 2>&1 || nmfail 'models pbcachetest -race'
# pbgen's same-package methods (#37 S3; their random-schema test runs in pbgenrand above): pbdifftest's
# generated tests (tag pbmodel), the size cache's fixed cases (pbgenrand/cache_test.go) and the
# concurrent tests under -race; the proto model (models/protobuf-go) against protobuf-go, equal
# transcripts; and the methods on etcd's and raft's message packages, in a scratch copy of the forks
(cd models && export GOTOOLCHAIN=go1.27.3 && GOWORK=off gotest -tags pbmodel ./internal/pbdifftest/... &&
  GOWORK=off gotest -tags pbmodel,pbtextchoose ./internal/pbdifftest/... &&
  GOWORK=off gotest -race -tags pbmodel -run 'TestCache|TestPbModelConcurrent' ./internal/pbgenrand/ \
    ./internal/pbdifftest/...) >> "$tmp/nm.log" 2>&1 || nmfail './internal/pbdifftest/...'
# pbgen's text mode (models/protobuf/pbgen_text.py): its encoder against prototext, and its test library's
# own tests (its random schemas run in pbgenrand above, etcd's types in pbmodel_forks.py below)
(cd models && GOTOOLCHAIN=go1.27.3 GOWORK=off gotest -tags pbtextchoose ./pbtext ./pbtexttest) \
  >> "$tmp/nm.log" 2>&1 || nmfail 'models pbtext, pbtexttest'
GOTOOLCHAIN=go1.27.3 models/internal/pbmodeltest/run.sh >> "$tmp/nm.log" 2>&1 || nmfail 'GOTOOLCHAIN=go1.27.3 models/internal/pbmodeltest/run.sh'
GOTOOLCHAIN=go1.27.3 models/internal/pbv1test/run.sh >> "$tmp/nm.log" 2>&1 || nmfail 'GOTOOLCHAIN=go1.27.3 models/internal/pbv1test/run.sh'
GOTOOLCHAIN=go1.27.3 python3 examples/models/pbetcd/pbmodel_forks.py >> "$tmp/nm.log" 2>&1 || nmfail 'GOTOOLCHAIN=go1.27.3 python3 examples/models/pbetcd/pbmodel_forks.py'
# the net/rpc and net/http models (models/net/; phase 5.2): rpcgen's codec is its output for the
# derived input (--check, inside run.sh), and the differential tests pass against the real packages
# and against the models (an overlay of the toolchain's source, models/goroot.py)
GOTOOLCHAIN=go1.27.3 models/internal/rpcdifftest/run.sh >> "$tmp/nm.log" 2>&1 || nmfail 'GOTOOLCHAIN=go1.27.3 models/internal/rpcdifftest/run.sh'
(cd examples && GOWORK=off gotest ./models/...) >> "$tmp/nm.log" 2>&1 || nmfail 'cd examples  GOWORK=off gotest ./models/...'
# the grpc model (models/grpc; phase 5.4): its differential test against grpc-go v1.84.0 and the
# model, the model's invariants with its choices random, and examples/ built against the model
models/internal/grpcdifftest/run.sh >> "$tmp/nm.log" 2>&1 || nmfail 'models/internal/grpcdifftest/run.sh'
# the encoding/json model (models/encoding/json): its stream tests against the real encoding/json's
# golden transcripts, in the real build and in the model build (an overlay: goroot.py)
models/internal/jsonstreamtest/run.sh >> "$tmp/nm.log" 2>&1 || nmfail 'models/internal/jsonstreamtest/run.sh'
# the third-party library models (models/{gods,concurrent-map}, the dsverify kits'): the same
# tests against gods v1.18.1, concurrent-map v1.0.0 and against the models, with equal
# transcripts (models/uuid removed 2026-12-02: google/uuid v1.3.1 is translated from its code)
models/internal/tpdifftest/run.sh >> "$tmp/nm.log" 2>&1 || nmfail 'models/internal/tpdifftest/run.sh'
# the log/slog model (models/log/slog): the same tests against Go's log/slog and the model (an
# overlay: goroot.py), with equal transcripts
models/internal/slogdifftest/run.sh >> "$tmp/nm.log" 2>&1 || nmfail 'models/internal/slogdifftest/run.sh'
# the unique model (models/unique): the same tests against Go's unique and the model (an overlay)
models/internal/uniquedifftest/run.sh >> "$tmp/nm.log" 2>&1 || nmfail 'models/internal/uniquedifftest/run.sh'
# on a failure, also each failing Go test's own message (the indented lines after `--- FAIL`), which
# the summary grep drops: the 2026-12-04 `jsongenrand` failures were a Go build-cache file deleted
# mid-build ("cannot open file …-d"), visible only there (/shared/tmp/zeldovich-coordinator/jgr-flake)
if [ $nm = 0 ]; then echo "models: ok"; else echo "models: FAILED"; cat "$tmp/nmsteps.log"; grep -n -E "^(FAIL|---)|FAIL[: ]|panic:|timed out|differs|out of date|not checked|names the|is not|error" "$tmp/nm.log" | head -40; grep -A8 -E '^[[:space:]]*--- FAIL' "$tmp/nm.log" | head -80; tail -20 "$tmp/nm.log"; fail=1; fi
# clients on machines of their own (examples/lib/remote, notes/remote-port-plan.md): the library's and
# its counter instance's tests over real sockets (fault proxy, the four commands as processes, a
# double-apply control), and lintest's per-client driver; and scw's (the self-checking workloads'
# shared AddrOk, notes/scw.md)
nr=0
( (cd examples/lib/remote && GOWORK=off go vet ./... && GOWORK=off gotest ./...) \
  && (cd examples/lib/lintest && GOWORK=off gotest ./perclient) \
  && (cd examples/lib/scw && GOWORK=off go vet ./... && GOWORK=off gotest ./...) ) > "$tmp/remote.log" 2>&1 || nr=1
if [ $nr = 0 ]; then echo "remote: ok"; else echo "remote: FAILED"; tail -20 "$tmp/remote.log"; fail=1; fi
# the per-type stage's joint landing: stage A's restated swMsgBound_phys is gone (raft-entsize
# deleted it); etc/joint-landing-check.py refuses it in the baselines (reads them only), with its
# selftest
python3 etc/joint-landing-check.py --selftest || fail=1
python3 etc/joint-landing-check.py || fail=1
return $fail
}

sec_issues() {
fail=0
# 6. the issues' front matter
if python3 etc/issues-status.py --check > "$tmp/issues.log" 2>&1; then
  echo "issues: ok"
else
  echo "issues: FAILED"; tail -10 "$tmp/issues.log"; fail=1
fi
# the notes' merge drivers (etc/merge-status.py; .gitattributes): replays this week's real merges of
# notes/STATUS.md and notes/status-history.md, and synthetic cases (reads git only; ~15s)
python3 etc/merge-status.py --selftest || fail=1
# the GitHub coordination tool reads the convention as notes/coordination.md says (etc/gh-inbox.py;
# recorded JSON, no network; under a second)
if python3 -m unittest discover -s etc/gh-inbox-test > "$tmp/ghinbox.log" 2>&1; then
  echo "gh-inbox: ok"
else
  echo "gh-inbox: FAILED"; tail -20 "$tmp/ghinbox.log"; fail=1
fi
# every trusted statement about an error's description is reviewed for stability (fromerror-stable)
python3 etc/errdesc-check.py || fail=1
# the pinned Perennial has no WithCancelCause spec, which context.bgCancelChild's soundness needs
# (k8s 7f-4, Addendum T-i; reads the sources only)
python3 etc/bgcancel-check.py || fail=1
# the k8s etcd3 driver's copy of Kubernetes' checker (examples/k8s/etcd3/correctness) is upstream's
# at the driver's k8s.io/apiserver pin plus etc/k8s-correctness/d30g.patch, byte for byte (k8s 7g,
# notes/k8s-7g-scope.md §1.1; needs go and the module cache; seconds)
python3 etc/k8s-correctness-check.py || fail=1
# the default feature gate's environment assumption (B5, k8s 7f-5 T5-c, Gate.lean): every
# feature-gate mutator in the programs' compiled closures has its verdict in
# etc/featuregate-allow.txt (needs go and the module cache; seconds)
python3 etc/featuregate-check.py || fail=1
# no robustness theorem's program reports a violation by exiting: under `Robust` an exit is a safe run
# (Perennial's AngelicExit), so a check must panic; every exit in the programs' own code (under
# examples/) has its reason in etc/exit-allow.txt (notes/robustness.md; needs go; seconds once cached)
python3 etc/exit-check.py || fail=1
# no statement assumes a model of log.New beside log.Assumptions's unfolding to the translated body
# (the retired log.NewModel; both would make a statement vacuous: etc/log-new-check.py)
python3 etc/log-new-check.py || fail=1
# every UseCachedSize use of the trust base (translated code, models, specs) is a reviewed one: the size-
# cache freshness witness's global argument (#37 S3, PbCacheFresh.lean; etc/cachedsize-allow.txt)
python3 etc/cachedsize-check.py || fail=1
return $fail
}

sec_globalreaders() {
fail=0
# 7f. rafthttp's timeouts under the ten axioms that take their `startCell` (coordinator-E's hard condition, #102 8041764471;
# notes/axiom-review/rafthttp-timeouts/flags.md): none of the six functions loads or stores ConnReadTimeout or ConnWriteTimeout,
# directly, through their addresses, or through etcd's main's flag values (etc/global-readers, -carriers), over every program
# with etcd's main (examples/ and k8s's members, never skipped: coordinator-E 8139342486, 8147457231); and the same without
# main's flag values for the packages that do not import etcdmain (run-rafthttp-timeouts.sh nomain). Then -carriers' self-test
# (-count=1: its toy packages are loaded by go list, which Go's test cache does not see). Reads the Go code only; about 2 min.
gr=ok
for r in "run-rafthttp-flags.sh" "run-rafthttp-timeouts.sh nomain"; do
  if ! GOTOOLCHAIN=go1.27.3 etc/global-readers/$r > "$tmp/gr.log" 2>&1; then
    echo "global-readers $r: FAILED"; grep -v "^    note:" "$tmp/gr.log" | tail -30; gr=FAILED
  fi
done
if ! (cd etc/global-readers && GOTOOLCHAIN=go1.27.3 GOWORK=off gotest -count=1 -run 'Carrier' . > "$tmp/grt.log" 2>&1); then
  echo "global-readers selftest: FAILED"; grep -E "^(---|    main_test)" "$tmp/grt.log" | head -10; gr=FAILED
fi
echo "global-readers: $gr (rafthttp's timeouts: no load or store from the six functions, etcd's main's flag values included)"
[ "$gr" = ok ] || fail=1
return $fail
}
sec_ufwrite() {
fail=0
# 7e. no spec writes a protobuf message's unknownFields without owning the whole struct (#84; F1 of
# notes/axiom-review/marshalirr-walk.md: proto.MarshalIRR leaves most unknownFields unowned, sound only
# while every writer's spec takes the whole struct): the writers from the translated code, their specs'
# preconditions, the generic instances, the reviewed exceptions in etc/ufwrite-allow.txt; and its
# selftest (a synthetic uf-only proto.Merge spec must be refused). Reads the sources only; seconds.
if python3 etc/ufwrite-check.py --check > "$tmp/ufw.log" 2>&1; then
  echo "$(tail -1 "$tmp/ufw.log")"
else
  echo "ufwrite: FAILED"; head -20 "$tmp/ufw.log"; fail=1
fi
python3 etc/ufwrite-check.py --selftest > "$tmp/ufws.log" 2>&1 || { echo "ufwrite selftest: FAILED"; grep "FAIL" "$tmp/ufws.log" | head -10; fail=1; }
return $fail
}
sec_grpcdesc() {
fail=0
# 7e'. no axiom mentions grpc's `SetTrailer` or a resolver's `ReportError` without stating what it excludes (the
# `grpc-status-details-bin` trailer, the descriptions in `handlerDescs`; #102 8038321531): the reviewed ones are in
# etc/grpcdesc-allow.txt (none today); and its selftest (made-up axioms must be refused). Reads the sources only.
if python3 etc/grpcdesc-check.py --check > "$tmp/gdesc.log" 2>&1; then
  echo "$(tail -1 "$tmp/gdesc.log")"
else
  echo "grpcdesc: FAILED"; head -20 "$tmp/gdesc.log"; fail=1
fi
python3 etc/grpcdesc-check.py --selftest > "$tmp/gdescs.log" 2>&1 || { echo "grpcdesc selftest: FAILED"; grep "FAIL" "$tmp/gdescs.log" | head -10; fail=1; }
return $fail
}

sec_bounds() {
fail=0
# 7. the bound reasoning stays with its owners (notes/bounds-plan.md, B0; reads the sources only)
if python3 etc/bounds-check.py --check > "$tmp/bounds.log" 2>&1; then
  echo "$(tail -1 "$tmp/bounds.log")"
  grep "down from" "$tmp/bounds.log" | head -5
else
  echo "bounds: FAILED"; grep -v "^bounds: ok" "$tmp/bounds.log" | head -20; fail=1
fi
# its selftest: the allow forms on a synthetic tree (a `decl=` entry hides its declaration's matches only)
python3 etc/bounds-check.py --selftest > "$tmp/boundss.log" 2>&1 || { echo "bounds selftest: FAILED"; grep "FAIL" "$tmp/boundss.log" | head -10; fail=1; }
return $fail
}

sec_mode() {
fail=0
# 7b. the auth-mode divergence outside the auth component only goes down (the auth component's
# stage 2, D2: a ratchet; reads the sources only)
if python3 etc/mode-check.py --check > "$tmp/mode.log" 2>&1; then
  echo "$(tail -1 "$tmp/mode.log")"
  grep "down from" "$tmp/mode.log" | head -5
else
  echo "mode: FAILED"; grep -v "^mode: ok" "$tmp/mode.log" | head -20; fail=1
fi
# 7c. no top-level statement takes a new Iris premise without a satisfiability witness
# (etc/iris-premise-baseline.txt; reads the sources only; notes/axiom-review/ctx-readerrs-vacuity.md)
if python3 etc/iris-premise-check.py --check > "$tmp/irisprem.log" 2>&1; then
  echo "$(tail -1 "$tmp/irisprem.log")"
else
  echo "iris-premise: FAILED"; head -20 "$tmp/irisprem.log"; fail=1
fi
# 7d. every distributed interim axiom (`*_dist`) differs from the in-process spec it copies only as
# etc/dist-axiom-diff-allow.txt lists (notes/axiom-review/dist-axiom-diff.md: a copy that missed its
# source's later premise); and the gate's selftest. Reads the sources only; under a second.
if python3 etc/dist-axiom-diff.py --check > "$tmp/dad.log" 2>&1; then
  echo "$(tail -1 "$tmp/dad.log")"
else
  echo "dist-axiom-diff: FAILED"; grep -v "^  [A-Za-z_.]*: [0-9]* difference\|no in-process source" "$tmp/dad.log" | head -20; fail=1
fi
python3 etc/dist-axiom-diff.py --selftest > "$tmp/dads.log" 2>&1 || { echo "dist-axiom-diff selftest: FAILED"; grep "FAIL" "$tmp/dads.log" | head -10; fail=1; }
return $fail
}

sec_api() {
fail=0
# 8. each package's clients import only its importable modules (etc/api/<pkg>.txt; CLAUDE.md,
# "Package APIs"), and only the listed modules `import all` a sealed one (etc/import-all.txt; the
# backend-auth-split stage's Q6, 2026-11-02); both read the sources only
api=ok
for c in etc/api/*.txt; do
  if ! python3 etc/api-check.py "$c" --check > "$tmp/api.log" 2>&1; then
    echo "api $c: FAILED"; grep -v "^warning" "$tmp/api.log" | tail -10; api=FAILED
  fi
done
echo "api: $api"; [ "$api" = ok ] || fail=1
# the recursive groups' proof modules (etc/recursive-groups.txt: one module proves a mutually recursive
# group's members; CLAUDE.md, "Layout"): each declares exactly its members' `wp_proof`s
if python3 etc/recursive_groups.py --check > "$tmp/rg.log" 2>&1; then
  echo "$(tail -1 "$tmp/rg.log")"
else
  echo "recursive-groups: FAILED"; head -20 "$tmp/rg.log"; fail=1
fi
if python3 etc/import-all-check.py --check > "$tmp/ia.log" 2>&1; then
  echo "$(tail -1 "$tmp/ia.log")"
else
  echo "import-all: FAILED"; head -20 "$tmp/ia.log"; fail=1
fi
# (#61, 2026-12-16) net/http's `init.«0»` is modelled as doing nothing (Net/TrustedCode/net/http.lean):
# sound only while nothing translated reads `net/http/internal/http2`'s variables, which it would
# write. Net/'s net/http neither imports http2 nor names a variable of it.
if grep -rqE 'GlobalVarAddr [^ )]*internal\.http2\.|"net/http/internal/http2"|internal\.http2\.Assumptions' Net/Code/net/http.toml Net/Code/net/http.lean Net/Code/net/http/; then
  echo "http2-vars: FAILED (Net/'s net/http reads net/http/internal/http2: its init.«0» model must become the two writes)"; fail=1
else
  echo "http2-vars: ok"
fi
# the import tiers: no spec, definition or proof module imports a proof or linking module, but the
# known ones of etc/tier-baseline.txt (CLAUDE.md, "Import tiers"; reads the sources only, seconds)
if python3 etc/tier-check.py --check > "$tmp/tier.log" 2>&1; then
  echo "$(tail -1 "$tmp/tier.log")"
else
  echo "tier: FAILED"; head -20 "$tmp/tier.log"; fail=1
fi
return $fail
}

sec_premisefix() {
fail=0
# 9. the Go tests behind the closed theorems' premise fixes (examples/premisefix: Go's behavior a
# premise or trust-boundary axiom was restated to; seconds once the packages are compiled)
# (premise fixes 3: skipped while the examples module holds none, `go test` failing on no packages)
# (no package: `go list` succeeds and prints none; a `go list` that fails is a failure, not "none")
if ! pfl=$(cd examples && GOWORK=off go list ./premisefix/... 2> "$tmp/pfl.log"); then
  echo "premisefix: FAILED (go list)"; tail -20 "$tmp/pfl.log"; fail=1
elif [ -z "$pfl" ]; then
  echo "premisefix: none in the examples module"
elif (cd examples && GOWORK=off gotest ./premisefix/... > "$tmp/pf.log" 2>&1); then
  echo "premisefix: ok ($(grep -c '^ok' "$tmp/pf.log") packages)"
else
  echo "premisefix: FAILED"; tail -20 "$tmp/pf.log"; fail=1
fi
# 9b. ... and those in a Go module of their own under examples/premisefix (a test that needs a
# dependency the examples module does not require: premise fixes 3, k8s.io/apiserver), which
# `./premisefix/...` above skips
pfn=0
for m in $(find examples/premisefix -mindepth 2 -name go.mod 2>/dev/null | sort); do
  d=$(dirname "$m")
  if (cd "$d" && GOWORK=off gotest ./... > "$tmp/pfn.log" 2>&1); then
    pfn=$((pfn + 1))
  else
    echo "premisefix $d: FAILED"; tail -20 "$tmp/pfn.log"; fail=1
  fi
done
echo "premisefix (own modules): $pfn ok"
return $fail
}

sec_k8s7e() {
fail=0
# 9c-9f: k8s 7e's Go evidence (Go tests in their own modules; minutes)
# 9c. the Go evidence for k8s 7e-1's restated trust statements (decided by etcd-grove-81): every
# error kubernetes.Client returns has one of clientErrTys' four dynamic types, under partitions,
# deadlines and a closed client (TestClientErrorTypes, about 4 minutes), and etcd's per-RPC
# credential never errs (TestCredentialNilError, perRPCCredsOk)
# A run whose in-process cluster fails to start ("StartCluster failed": a port taken by another
# gate run's cluster under the parallel load, 2026-11-12, three times) is retried, up to 3 attempts;
# any other failure fails at once.
# The cluster's ports are fixed, so concurrent gate runs on one machine (the land queue's four runners,
# vm-build requests) took each other's: the test runs under a machine-wide lock outside /tmp (a gate
# run's /tmp may be private), held for this test only (2026-11-24). GATES_K8S_LOCK overrides the file.
k8slock=${GATES_K8S_LOCK:-/shared/tmp/gates-k8s-cluster.lock}
mkdir -p "$(dirname "$k8slock")" 2>/dev/null || true
cet_try=0; cet_ok=0; cet_miss=
while [ $cet_try -lt 3 ]; do
  cet_try=$((cet_try + 1))
  if (exec 5>>"$k8slock"; flock 5; cd examples/k8s/etcd3 && GOWORK=off gotest -timeout 30m \
      -run '^(TestClientErrorTypes|TestCredentialNilError)$' . > "$tmp/cet.log" 2>&1); then
    cet_ok=1; break
  fi
  grep -qi "startCluster failed" "$tmp/cet.log" || break  # the test prints "startCluster failed"
  cet_miss="$cet_miss attempt $cet_try: StartCluster failed;"
done
if [ $cet_ok = 1 ]; then
  echo "k8s client error types: ok (attempt $cet_try of 3${cet_miss:+;$cet_miss})"
else
  echo "k8s client error types: FAILED (attempt $cet_try${cet_miss:+;$cet_miss})"; tail -20 "$tmp/cet.log"; fail=1
fi

# 9e. the attack programs behind grpcInvokerOk's attempt-level error types (k8s 7e Freeze review):
# grpc-go's bare invoker returns nil or *status.Error under etcd's configuration (seconds)
if (cd examples/k8s7e1attack && GOWORK=off gotest ./... > "$tmp/k7a.log" 2>&1); then
  echo "k8s 7e-1 attack programs: ok"
else
  echo "k8s 7e-1 attack programs: FAILED"; tail -20 "$tmp/k7a.log"; fail=1
fi
# 9f. k8s 7e-2's Go evidence for its trusted texts (examples/k8s7e2attack, at the etcd pin of
# etc/goose.py: rpctypes' error values, apierrors' views, tracing's contexts, reflect; seconds)
if (cd examples/k8s7e2attack && GOWORK=off gotest ./... > "$tmp/k72.log" 2>&1); then
  echo "k8s 7e-2 attack tests: ok"
else
  echo "k8s 7e-2 attack tests: FAILED"; tail -20 "$tmp/k72.log"; fail=1
fi
# 9d. k8s 7e-1's owned reply Kvs (recvOwn, decided by etcd-grove-81): no race on the reply's Kvs
# array after Invoke, with retries, in the default configuration (EnableTracing off)
if (cd examples/k8s/etcd3 && GOWORK=off gotest -race -timeout 10m \
    -run '^TestDefaultNoRace$' . > "$tmp/kvo.log" 2>&1); then
  echo "k8s owned reply Kvs: ok"
else
  echo "k8s owned reply Kvs: FAILED"; tail -20 "$tmp/kvo.log"; fail=1
fi
# ... and its positive control (the k8s 7e Freeze review): the same harness with grpc's tracing on,
# which keeps the reply, must FAIL under -race with a data race (TestTracingRace, gated by
# K8S_KVSOWN_CONTROL=1), so that a passing TestDefaultNoRace means something
# A run may miss the race under the gates' parallel load (it did once, 2026-11-11): retry a run
# that misses it, up to 3 attempts; pass once one attempt fails with a data race reported.
# Always -count=1: Go caches a passing test, so one missed race (a pass) was replayed as
# `ok (cached)` by every later run and attempt, failing every landing (2026-11-19).
kvc_ok=0; kvc_miss=""
for kvc_try in 1 2 3; do
  if (cd examples/k8s/etcd3 && K8S_KVSOWN_CONTROL=1 GOWORK=off gotest -count=1 -race -timeout 10m \
      -run '^TestTracingRace$' . > "$tmp/kvc.$kvc_try.log" 2>&1); then
    kvc_miss="$kvc_miss attempt $kvc_try: passed (no race detected);"
  elif grep -q 'WARNING: DATA RACE' "$tmp/kvc.$kvc_try.log"; then
    kvc_ok=1; break
  else
    kvc_miss="$kvc_miss attempt $kvc_try: failed without a data race;"
  fi
done
if [ "$kvc_ok" = 1 ]; then
  echo "k8s owned reply Kvs control: ok (race detected with tracing on, attempt $kvc_try of 3${kvc_miss:+;$kvc_miss})"
else
  echo "k8s owned reply Kvs control: FAILED (all 3 attempts missed the race with tracing on:$kvc_miss)"
  tail -20 "$tmp/kvc.3.log"; fail=1
fi
return $fail
}

secs=(links tcb goose models issues bounds mode ufwrite grpcdesc globalreaders api premisefix k8s7e)
# sections that read the build: tcb (Lean runs, tcb.json), models (model-param's and pbschema's Lean
# runs); the others read only the sources and the Go code.
# With PERENNIAL_CHECKOUT, the translations need .lake/packages/perennial linked, which the build
# must not see: then every section waits for the build, as before.
early=(links goose issues bounds mode ufwrite grpcdesc globalreaders api premisefix k8s7e)
[ -n "${PERENNIAL_CHECKOUT:-}" ] && early=()
declare -A spid
run_sec() {
  local s=$1; mkdir -p "$tmp/sec.$s"
  ( tmp="$tmp/sec.$s"; t0=$(date +%s); "sec_$s"; st=$?; echo $(( $(date +%s) - t0 )) > "$tmp/time"; echo $st > "$tmp/status"; exit $st ) > "$tmp/out.$s" 2>&1 &
  spid[$s]=$!
}
for s in "${early[@]}"; do run_sec "$s"; done
bstart=$(date +%s)
setsid lake "${pk[@]}" build > "$tmp/build.log" 2>&1 &
bpid=$!
stopped=
while kill -0 "$bpid" 2>/dev/null; do
  if [ "${GATES_FAILFAST:-1}" = 1 ]; then
    for s in "${early[@]}"; do
      st=$(cat "$tmp/sec.$s/status" 2>/dev/null)
      if [ -n "$st" ] && [ "$st" != 0 ]; then stopped=$s; break; fi
    done
    if [ -n "$stopped" ]; then
      kill -TERM -- "-$bpid" 2>/dev/null; wait "$bpid" 2>/dev/null
      # a killed write may leave an empty artifact in the shared cache (as a VM preemption did,
      # 2026-11-21): remove the empty files the last minutes wrote, before anyone restores them
      [ -n "${LAKE_CACHE_DIR:-}" ] && find "$LAKE_CACHE_DIR" -xdev -type f -size 0 ! -name '*.tmp*' -mmin -30 -delete 2>/dev/null
      break
    fi
  fi
  sleep 5
done
wait "$bpid"; bst=$?
if [ -n "$stopped" ]; then
  echo "build: STOPPED after $(( $(date +%s) - bstart ))s (section $stopped failed; GATES_FAILFAST=0 to build anyway)"; fail=1
elif [ $bst = 0 ]; then
  echo "build: ok ($(grep -o 'Build completed successfully ([0-9]* jobs)' "$tmp/build.log"), $(( $(date +%s) - bstart ))s)"
else
  echo "build: FAILED"; grep -E "error:|error: build failed" "$tmp/build.log" | head -20; fail=1
fi
start=$(date +%s)
link_perennial
if [ -z "$stopped" ]; then
  for s in "${secs[@]}"; do [ -n "${spid[$s]:-}" ] || run_sec "$s"; done
fi
times=
for s in "${secs[@]}"; do
  [ -n "${spid[$s]:-}" ] || continue
  wait "${spid[$s]}" || fail=1
  cat "$tmp/out.$s"
  times="$times $s $(cat "$tmp/sec.$s/time" 2>/dev/null)s"
done
unlink_perennial
echo "checks after the build: $(( $(date +%s) - start ))s (in parallel; the source-only ones started with the build; per section:$times)"

[ "$fail" = 0 ] && echo "gates: all passed" || echo "gates: FAILED"
exit $fail
