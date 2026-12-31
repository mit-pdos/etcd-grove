#!/usr/bin/env python3
"""Generate a package's Link.lean: every proof instantiated with its callees' results.

The result of a function <fn> is its `wp_proof` applied to the callees' results, in the
order of the `wp_proof`'s hypotheses:

    theorem <T>.wp_<M> : <T>.<M>.spec (GF := GF) (hG := hG) := <T>.<M>.wp_proof <callees>

The functions and their callees are listed in a mode's etc/link-lean-first-<mode>.txt, one
per line as `<fn>: <callee> <callee> ...`. (Until stage R6 of the raft v3.7 retarget,
2026-10-16, the raft Link was generated from the Rocq link structure of branch `main`,
spec_<fn>.v/postulates_<fn>.v, with etc/link-lean-first.txt for the Lean-first functions;
the retargeted raft proof is Lean-first throughout.)

The Spec/Proof files of a function are found by its name: `Spec/<pkg>/<fn>.lean`, or
`Spec/<pkg>/<f>.lean` for a name `<last component of pkg>_<f>` (tracker_NewInflights:
Spec/go_etcd_io/raft/v3/tracker/NewInflights.lean).

usage: etc/gen-link.py --raft > Proof/go_etcd_io/raft/v3/Link.lean
       etc/gen-link.py --cache > Proof/go_etcd_io/etcd/cache/v3/Link.lean
       etc/gen-link.py --server > Proof/go_etcd_io/etcd/server/v3/etcdserver/Link.lean
       etc/gen-link.py --concurrency > Proof/go_etcd_io/etcd/client/v3/concurrency/Link.lean
       etc/gen-link.py --leasing > Proof/go_etcd_io/etcd/client/v3/leasing/Link.lean
       etc/gen-link.py --namespace > Proof/go_etcd_io/etcd/client/v3/namespace/Link.lean
       etc/gen-link.py --ordering > Proof/go_etcd_io/etcd/client/v3/ordering/Link.lean
       etc/gen-link.py --naming > Proof/go_etcd_io/etcd/client/v3/naming/Link.lean
       etc/gen-link.py --mirror > Proof/go_etcd_io/etcd/client/v3/mirror/Link.lean
       etc/gen-link.py --transport > Proof/go_etcd_io/etcd/client/pkg/v3/transport/Link.lean
       etc/gen-link.py --cmux > Proof/github_com/soheilhy/cmux/Link.lean
       etc/gen-link.py --v3client > Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3client/Link.lean
       etc/gen-link.py --recipes > Proof/go_etcd_io/etcd/client/v3/experimental/recipes/Link.lean
       etc/gen-link.py --v3lock > Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3lock/Link.lean
       etc/gen-link.py --v3election > Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3election/Link.lean
       etc/gen-link.py --raft-witness > RaftWitness/Proof/go_etcd_io/raft/v3/Link.lean
       etc/gen-link.py --raft-tla > RaftTla/Proof/go_etcd_io/raft/v3/Link.lean
       etc/gen-link.py --kvwitness > RaftWitness/Proof/github_com/mit_pdos/etcd_grove/examples/raft/kvwitness/Link.lean
       etc/gen-link.py --raft-noax > RaftNoAx/Proof/go_etcd_io/raft/v3/Link.lean
       etc/gen-link.py --mvcc > Proof/go_etcd_io/etcd/server/v3/storage/mvcc/Link.lean
       etc/gen-link.py --backend > Proof/go_etcd_io/etcd/server/v3/storage/backend/Link.lean
       etc/gen-link.py --adt > Proof/go_etcd_io/etcd/pkg/v3/adt/Link.lean
       etc/gen-link.py --otel > Proof/go_opentelemetry_io/otel/Link.lean
       etc/gen-link.py --txn > Proof/go_etcd_io/etcd/server/v3/etcdserver/txn/Link.lean
       etc/gen-link.py --apply > Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/Link.lean
       etc/gen-link.py --v3rpc > Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/Link.lean
       etc/gen-link.py --fmt > Proof/fmt/Link.lean
       etc/gen-link.py --context > Proof/context/Link.lean
       etc/gen-link.py --read > Proof/go_etcd_io/etcd/server/v3/etcdserver/read/Link.lean
       etc/gen-link.py --client > Proof/go_etcd_io/etcd/client/v3/Link.lean
       etc/gen-link.py --porcupine > Proof/github_com/anishathalye/porcupine/Link.lean
       etc/gen-link.py --porcupine-dag > PorcupineDag/Proof/github_com/anishathalye/porcupine/Link.lean
       etc/gen-link.py --lintest > Proof/github_com/mit_pdos/etcd_grove/examples/lib/lintest/Link.lean
       etc/gen-link.py --perclient > Proof/github_com/mit_pdos/etcd_grove/examples/lib/lintest/perclient/Link.lean
       etc/gen-link.py --lintest-counter > Proof/github_com/mit_pdos/etcd_grove/examples/lib/lintest/counter/Link.lean
       etc/gen-link.py --etcdapi > Proof/github_com/mit_pdos/etcd_grove/examples/bbolt/etcdapi/Link.lean
       etc/gen-link.py --lintest-logkv > Proof/github_com/mit_pdos/etcd_grove/examples/lib/lintest/logkv/Link.lean
       etc/gen-link.py --lintest-logkvcompact > Proof/github_com/mit_pdos/etcd_grove/examples/lib/lintest/logkvcompact/Link.lean
       etc/gen-link.py --lintest-logkvsnap > Proof/github_com/mit_pdos/etcd_grove/examples/lib/lintest/logkvsnap/Link.lean
       etc/gen-link.py --lintest-logkvrw > Proof/github_com/mit_pdos/etcd_grove/examples/lib/lintest/logkvrw/Link.lean
       etc/gen-link.py --lintest-logkvappend > Proof/github_com/mit_pdos/etcd_grove/examples/lib/lintest/logkvappend/Link.lean
       etc/gen-link.py --linkvtxn > Proof/github_com/mit_pdos/etcd_grove/examples/lib/txnwork/Link.lean
       etc/gen-link.py --linkvtxn-main > Proof/github_com/mit_pdos/etcd_grove/examples/etcd/txnlin/Link.lean
       etc/gen-link.py --linkv3p > Proof/github_com/mit_pdos/etcd_grove/examples/etcd/partition/Link.lean
       etc/gen-link.py --watchkv > Proof/github_com/mit_pdos/etcd_grove/examples/etcd/watch/Link.lean
       etc/gen-link.py --prophkv > Proof/github_com/mit_pdos/etcd_grove/examples/goose/prophkv/Link.lean
       etc/gen-link.py --cachekv > Proof/github_com/mit_pdos/etcd_grove/examples/etcd/cache/Link.lean
       etc/gen-link.py --authkv > Proof/github_com/mit_pdos/etcd_grove/examples/lib/authwork/Link.lean
       etc/gen-link.py --authkv-main > Proof/github_com/mit_pdos/etcd_grove/examples/etcd/auth/Link.lean
       etc/gen-link.py --k8s > Proof/go_etcd_io/etcd/client/v3/kubernetes/Link.lean
       etc/gen-link.py --k8s-etcd3 > Proof/k8s_io/apiserver/pkg/storage/etcd3/Link.lean
       etc/gen-link.py --cacher > Proof/k8s_io/apiserver/pkg/storage/cacher/Link.lean
       etc/gen-link.py --k8setcd3 > Proof/github_com/mit_pdos/etcd_grove/examples/k8s/etcd3/Link.lean
       etc/gen-link.py --flag > Proof/flag/Link.lean
       etc/gen-link.py --flags > Proof/go_etcd_io/etcd/pkg/v3/flags/Link.lean
       etc/gen-link.py --common > Proof/github_com/mit_pdos/etcd_grove/examples/lib/etcdstart/Link.lean
       etc/gen-link.py --cluster3 > Proof/github_com/mit_pdos/etcd_grove/examples/lib/cluster3/Link.lean
       etc/gen-link.py --workqueue > Proof/k8s_io/client_go/util/workqueue/Link.lean
       etc/gen-link.py --consistency > Proof/k8s_io/client_go/util/consistency/Link.lean
       etc/gen-link.py --k8scache > Proof/k8s_io/client_go/tools/cache/Link.lean
       etc/gen-link.py --k8sinformers > Proof/k8s_io/client_go/informers/Link.lean
       etc/gen-link.py --apimodel > Proof/github_com/mit_pdos/etcd_grove/examples/k8s/daemonset/apimodel/Link.lean
       etc/gen-link.py --bboltfs > Proof/github_com/mit_pdos/etcd_grove/examples/osfs/bboltfs/Link.lean
       etc/gen-link.py --tracecheck > Proof/github_com/mit_pdos/etcd_grove/examples/raft/tracecheck/etcdraft/Link.lean
       etc/gen-link.py --antcheck > Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/check/Link.lean
       etc/gen-link.py --antithesis > Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/Link.lean
       etc/gen-link.py --hraft-check > Hraft/Proof/github_com/hashicorp/raft/examples/antithesis/check/Link.lean
       etc/gen-link.py --walfs > Proof/go_etcd_io/etcd/server/v3/storage/wal/Link.lean
       etc/gen-link.py --durable > WalTester/Proof/github_com/mit_pdos/etcd_grove/examples/lib/durable/Link.lean
       etc/gen-link.py --wal-tester > WalTester/Proof/github_com/mit_pdos/etcd_grove/examples/etcd/wal/Link.lean
       etc/gen-link.py --kvraft > KvRaft/Proof/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/Link.lean
       etc/gen-link.py --kvraft-udp > KvRaft/Proof/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/cmd/kvraft_udp/Link.lean
       etc/gen-link.py --kvsimple > KvRaft/Proof/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/kvsimple/Link.lean
       etc/gen-link.py --mvccfull > Proof/github_com/mit_pdos/etcd_grove/examples/mvccfull/Link.lean
       etc/gen-link.py --gateway > Proof/github_com/grpc_ecosystem/grpc_gateway/v2/runtime/Link.lean
       etc/gen-link.py --pberrors > Proof/google_golang_org/protobuf/internal/errors/Link.lean
       etc/gen-link.py --k8s-authz > Proof/github_com/mit_pdos/etcd_grove/examples/k8s/authz/Link.lean
       etc/gen-link.py --clientpkg > Proof/go_etcd_io/etcd/client/pkg/v3/Link.lean
       etc/gen-link.py --embed > Proof/go_etcd_io/etcd/server/v3/embed/Link.lean
       etc/gen-link.py --bbolt > Proof/go_etcd_io/bbolt/Link.lean
       etc/gen-link.py --hraft > Hraft/Proof/github_com/hashicorp/raft/Link.lean
       etc/gen-link.py --hraft-snapstore > Hraft/Proof/github_com/hashicorp/raft/examples/snapstore/Link.lean
       etc/gen-link.py --hraftnet > Hraft/Proof/github_com/hashicorp/raft/examples/hraftnet/Link.lean
       etc/gen-link.py --hraft-ant > Hraft/Proof/github_com/hashicorp/raft/examples/antithesis/Link.lean
       etc/gen-link.py --bbolt --results > Proof/go_etcd_io/bbolt/Results.lean

`--cache` links the proofs of etcd's `cache` package (`Proof/go_etcd_io/etcd/cache/v3/` and
the specs and proofs of its functions), which are all
Lean-first: they are read from etc/link-lean-first-cache.txt alone, with no Rocq side.
`--server` likewise links the proofs of etcd's server (the consistent index and the apply
thread, `Proof/go_etcd_io/etcd/server/v3/etcdserver/`), from etc/link-lean-first-server.txt
(raft's functions it calls, the raftpb getters, `IsEmptySnap`, ..., are `@` callees since stage
R6 of the raft v3.7 retarget, linked in raft's `Link.lean`; before, `EtcdDeps/Spec/`'s, etcd's own
raft dependency names-only).
`--concurrency` links the proofs of `client/v3/concurrency` (`Session`) and of the clientv3
functions they and the next recipes use, from etc/link-lean-first-concurrency.txt, under the
concurrency package's assumptions. Its results are in the namespace `concurrency`, a clientv3
function's with the prefix `v3.` (`concurrency.v3.wp_OpPut`), and the specs are referred to by
their full names below `EtcdGrove`: the cache's Link links some of the same clientv3 functions
(under the cache's assumptions), and concurrency's `WithLease` shares its name with clientv3's.
`--namespace` links the proofs of `client/v3/namespace` (the key-prefix wrapper, #100) and of the clientv3
functions they call that clientv3's Link does not, from etc/link-lean-first-namespace.txt, under the namespace
package's assumptions; its results are in the namespace `«namespace»`, a clientv3 function's with the prefix
`v3.`; the clientv3 functions clientv3's Link links are `@` callees.
`--naming` links the proofs of `client/v3/naming` (the endpoint manager, #102 item 7) from
etc/link-lean-first-naming.txt, as `--namespace`; its results are in the namespace `naming`.
`--ordering` links the proofs of `client/v3/ordering` (the revision-ordering wrapper, #101 item 8) from
etc/link-lean-first-ordering.txt, as `--namespace`; its results are in the namespace `ordering`.
`--transport` links the proofs of the listeners of `client/pkg/v3/transport` (keep-alive, limited,
timeout, `NewListenerWithOpts`) over the net extension, from etc/link-lean-first-transport.txt; its
results are in the namespace `transport`.
`--v3client` links the proofs of etcd's in-process client (`api/v3client`), grpcproxy's adapters it is made
of and the lock and election services' registrations, from etc/link-lean-first-v3client.txt; its results
are in the namespace `v3client`.
`--cmux` links the proofs of `github.com/soheilhy/cmux` (the port multiplexer of etcd's peer and client
ports) over the net extension, from etc/link-lean-first-cmux.txt; its results are in the namespace
`cmux_links`.
`--mirror` links the proofs of `client/v3/mirror` (the prefix syncer, #102 item 8) from
etc/link-lean-first-mirror.txt, as `--ordering`; its results are in the namespace `mirror`.

`--leasing` links the proofs of `client/v3/leasing` (the lease cache) and of the clientv3,
etcdserverpb and standard-library functions they call, from etc/link-lean-first-leasing.txt,
under the leasing package's assumptions; as `--concurrency`, its results are in a namespace of
their own (`leasing`), a clientv3 function's with the prefix `v3.`.
`--recipes` links the proofs of `client/v3/experimental/recipes` (barrier, double barrier, queue,
priority queue, RWMutex) and of the clientv3 and concurrency functions they call, from
etc/link-lean-first-recipes.txt, under the recipes package's assumptions; as `--leasing`, its
results are in a namespace of their own (`recipes`), a clientv3 function's with the prefix `v3.`
and concurrency's with the prefix `concurrency.` (its specs' own namespace,
`recipes.concurrency.Session.wp_Client`).
A callee list `?` (`fn: ?`) marks a function specified but not proved yet (a later unit's): its
spec is a hypothesis (`h_<fn>`, `section links_pending`) of every result that reaches it.
`--mvcc` links the proofs of the KV core of etcd's `server/v3/storage/mvcc`
(`Proof/go_etcd_io/etcd/server/v3/storage/mvcc/`), from etc/link-lean-first-mvcc.txt.
`--backend` links the proofs of etcd's backend (`server/v3/storage/backend`: the buffers, the
read and batch transactions), from etc/link-lean-first-backend.txt; bbolt's key-value contract
(`Spec/go_etcd_io/bbolt/*_kv*.lean`, axioms) is its trust boundary. As `--recipes`, its results are
in a namespace of their own (`backend`).
`--adt` links the proofs of etcd's interval tree (`pkg/v3/adt`, `Proof/go_etcd_io/etcd/pkg/v3/adt/`),
from etc/link-lean-first-adt.txt: the tree's contract pending (`?`), the comparisons proved.
`--txn` links the proofs of etcd's server `txn` package (`server/v3/etcdserver/txn`: `Range`,
`Put`, `DeleteRange`, `Txn` over the mvcc core) and of the trust-boundary functions they call,
from etc/link-lean-first-txn.txt, under the txn package's assumptions; as `--recipes`, its
results are in a namespace of their own (`txn`: `txn.traceutil.wp_EnsureTrace`), and mvcc's
functions are `@` callees, linked in mvcc's `Link.lean`.
`--apply` links the proofs of etcd's server `apply` package (`server/v3/etcdserver/apply`: the
applier chain between the apply thread and the txn package) and of the trust-boundary functions
they call, from etc/link-lean-first-apply.txt, under the apply package's assumptions; as `--txn`,
its results are in a namespace of their own (`apply`), and the txn package's and mvcc's functions
are `@` callees, linked in their `Link.lean`s.
`--v3rpc` links the proofs of etcd's gRPC KV service (`server/v3/etcdserver/api/v3rpc`: the
handlers, the request checks, the response header, `togRPCError`) and of the trust-boundary
functions they call, from etc/link-lean-first-v3rpc.txt, under the package's assumptions (which
include the server's); as `--apply`, its results are in a namespace
of their own (`v3rpc`), and the server's, the txn package's and the interval tree's functions are
`@` callees, linked in their `Link.lean`s.
`--read` links the proofs of etcd's linearizable read loop (`server/v3/etcdserver/read`:
`NewRead`, `LinearizableReadNotify`, `LinearizableReadLoop`, over the contracts of its `server` and
`raftInterface`) and of the trust-boundary functions they call, from etc/link-lean-first-read.txt,
under the read package's assumptions; as `--txn`, its results are in a namespace of their own
(`read`).
`--client` links the proofs of the client's KV path over gRPC (unit C1: `NewKV`, `kv.Put`,
`kv.Get`, `kv.Do`, `ContextError`, the retry client, the generated stub `etcdserverpb.kVClient`)
and the trust boundary they rest on (grpc's `ClientConn.Invoke`, an axiom), from
etc/link-lean-first-client.txt, under clientv3's assumptions; as `--leasing`, its results are in
a namespace of their own (`client`), a clientv3 function's with the prefix `v3.`.
`--otel` links the functions otel's SDK and OTLP exporter call from their package initializers
(etc/link-lean-first-otel.txt).
`--fmt` and `--context` link etcd-grove's trust boundary of the standard library's `fmt`
(`Errorf`, `Printf`) and `context` (the `Error()` of `Err()`'s error), from
etc/link-lean-first-fmt.txt and etc/link-lean-first-context.txt, under those packages' own
assumptions, so that Links of unrelated packages (the cache's, mvcc's) take them as `@` callees
instead of each defining the same result.
**Reuse** (2026-10-12): a callee whose result a Link this one imports already defines, under the
same name, is imported, not redefined: two Links defining one theorem cannot be imported
together (the trust report runs Lean on the roots a group of parts reaches together: the
server's Link with the apply package's, which imports mvcc's). The
Links searched are those of the `@` callees' packages and those a mode declares it imports
(`REUSES`: the server's imports mvcc's, which defines encoding/binary's and zap's `Error` too).
`--skip-unproved` (after the mode) leaves out the listed functions with no proof file yet (no
spec, or no `Proof/` file: a later unit's) and every function that reaches one, and names them
in the header: a package proved in units links what is done, from the full list.
The clients' modes (`--cache`, `--concurrency`, `--leasing`, `--recipes`) state their links over
the clients' model of etcd: their sections take `[EM : EtcdModel GF]` (the class of
`cache/v3/EtcdModel.lean`, which the server instantiates; the vertical slice's unit V1).
`--raft` links the Raft proof (raft v3.7 plus the read-index fix, `Code/go_etcd_io/raft/`;
`notes/raft-retarget-plan.md`) and the trust-boundary axioms of protobuf-go's `proto` it rests
on, from etc/link-lean-first-raft.txt (the mode was `--raft37`, into the parallel tree `Raft37/`,
until stage R6 swapped the trees).
`--bbolt` links bbolt's proofs (`Proof/go_etcd_io/bbolt/`), with no list file: the callees are
read off each proof's binders, the specs with no proof are hypotheses of `links_pending`, and the
non-spec premises are given by a table (`etc/link_bbolt.py`, whose docstring has the rules);
`--bbolt --results` writes the `Results.lean` of its public results.
`--walfs` links etcd's real WAL over the per-byte Linux file extension (`wal`, `walpb`, `fileutil`
and the packages they call; `--durable`: `examples/lib/durable`'s, in the part `WalTester/`), with no
list file either: the callees are
read off the proofs' binders, the results are generic in the specs' model parameters (`P`, `Mr`,
...), and the specs with no proof and the premises on the parameters are each result's
hypotheses (`etc/link_walfs.py`, whose docstring has the rules); `--walfs --check` compares the
output with the committed `Link.lean`. `--durable` is the same over `examples/lib/durable`;
`--wal-tester` over the WAL tester (`examples/etcd/wal`), given the WAL's and `durable`'s linked
results as they are (`link_walfs.TESTER`: a binder `∀ W : WalGS GF, ...` gets `fun W => ...`).

A function with a second spec and proof (`Replica.persist`'s `specRun`/`wp_proofRun`) is listed a
second time as `<fn>+<S>`: its spec `<F>.spec<S>`, its proof `<F>.wp_proof<S>`, its result
`wp_<M><S>`; a caller names it the same way.
`--porcupine-dag` links porcupine's pull request #46 (the DAG search,
`notes/porcupine-dag-plan.md`) in the part `PorcupineDag/`, from
etc/link-lean-first-porcupine-dag.txt, as `--porcupine`: its specs are searched in the main tree
and in `PorcupineDag/` (the part's spec of a function taking the place of v1.3.1's of the same
name; `sort.Sort`'s is the main tree's).
`--tracecheck` links the trace checker's proofs (`examples/raft/tracecheck/etcdraft`, layer C of
`notes/trace-validation-plan.md`), from etc/link-lean-first-tracecheck.txt: every callee is in the
package (no `@`, `?` or `=`); the trace check's `Results.lean` takes `NewTrace`'s, `CheckTrace`'s
and `Result.TLCOK`'s results from it.
`--antcheck` links the proofs of Antithesis's model's checker (`examples/raft/antithesis/check`,
#33 S3b, `notes/antithesis-check-design.md` §10), from etc/link-lean-first-antcheck.txt: every
callee is in the package.
`--hraft-check` links the proofs of the checker of Antithesis's model of hashicorp raft
(`examples/dsverify/hraft/examples/antithesis/check`, #68 H1, `notes/hraft-antithesis-plan.md`) in
the part `Hraft/`, from etc/link-lean-first-hraft-check.txt: every callee is in the package.
`--antithesis` links the Antithesis harness's proofs (`examples/raft/antithesis`, #33 S4,
`notes/antithesis-s4-design.md`), from etc/link-lean-first-antithesis.txt: the checker's results
(`@`, `--antcheck`'s Link), raft's storage and getters (`@`), Perennial's `sync`, `time` and
`strconv` (`=`); a function not proved yet is pending (`?`).
`--raft-witness` and `--kvwitness` link the same in the parallel tree `RaftWitness/` (raft's
witness experiment, `notes/raft-witness.md`), from etc/link-lean-first-raft-witness.txt and
etc/link-lean-first-kvwitness.txt: their specs are searched in the main tree and in
`RaftWitness/`, the part's spec of a function taking the place of the main tree's.
`--raft-noax` links the same in the part `RaftNoAx/` (raft without hand-written axioms,
`notes/raft-noax-part.md`), as `--raft` (`PART_ALIASES`), from etc/link-lean-first-raft-noax.txt.
"""
import os
import re
import sys
import textwrap

# The modes of a part that is a renamed copy of the main tree (`RaftNoAx/`, etc/copy-part.py,
# `notes/raft-noax-part.md`): each links as its main-tree mode (that mode's tables: namespace,
# section variables, extra imports, ...), from its own callee list, with its specs searched in the
# main tree and in the part (the part's taking the place of the main tree's), its extra imports
# the part's where the part has the module, and the package paths renamed as etc/copy-part.py does.
PART_ALIASES = {
    "--raft-noax": ("--raft", "link-lean-first-raft-noax.txt", "RaftNoAx",
                    "The Raft proof without hand-written axioms (`RaftNoAx/`)"),
}
ALIAS = None
if len(sys.argv) > 1 and sys.argv[1] in PART_ALIASES:
    ALIAS, sys.argv[1] = sys.argv[1], PART_ALIASES[sys.argv[1]][0]

# The v3rpc package's assumptions (the server's model, `v3rpc.etcdModelOfServer`), which the
# client's watch specs take besides the client's (the watch slice's unit W-C).
SRV_ASSUMPTIONS = "go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions"

# **Semantic premises**: hypothesis classes on the semantics in use, as Perennial's `go.Semantics`,
# for what Perennial's semantics or a translation lacks (`notes/decisions.md`, "`int64(f)`: a
# hypothesis class"). A proof that needs one takes it as an instance argument of its `wp_proof`
# (written `[<name as here>]` in its file); its result takes it too, and so does every result
# linking one that does, here or in an imported Link (its `theorem` line).
SEM_PREMISES = [
    # (rafthttp stage 6f) `*errors.errorString` a leaf error without `Is` (`Proof/errors/NewVar.lean`)
    "EtcdGrove.ErrorStringLeaf",
    # (rafthttp stage 6f) a `*errorString` not a `writerToResponse` (`rafthttp/Pipe.lean`)
    "EtcdGrove.ErrorStringNotWriter",
    # (#85, 2026-12-04) the assumptions of `etcdhttp`, which imports `etcdserver` (so the server
    # mode's `etcdserver.Assumptions` does not include them): the peer handlers' proofs
    # (`allowMethod`, `serveVersion`) take them as an instance binder, and so do their results
    "go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions",
    # (#34, 2026-12-28) file-system semantics where no call fails with an I/O error (`InvBbolt.lean`):
    # `bootstrap`'s first start, whose `TouchDirAll` must leave the directory as it found it
    "backend.FsNoErrAll",
]
# The semantic premises a proof takes only as a section variable: `os`'s field assumptions also occur
# inside the binders of a hypothesis (backend's `∀ [os.file.FieldAssumptions] ..., bbolt.Tx.Commit.spec`).
SEM_VARIABLE_ONLY = {"os.file.FieldAssumptions", "os.fileStat.FieldAssumptions"}
# The semantic premises a proof takes only as an instance binder of its own `wp_proof` (before its
# hypotheses): `FsNoErrAll` also occurs inside the binders of other proofs' hypotheses.
SEM_THEOREM_ONLY = {"backend.FsNoErrAll"}

# The Lean-first links: (callee list, what the links open, the package assumptions they
# are stated under, a description for the header, the module roots holding their specs).
LEAN_FIRST = {
    "--cache": ("link-lean-first-cache.txt", "go_etcd_io.etcd.cache.v3",
                "go_etcd_io.etcd.cache.v3.Assumptions", "The `cache` package's proofs", [""]),
    # etcdserver's assumptions include those of every package it imports (instances):
    # cindex's, schema's, raft v3.7's raftpb's, zap's, ..., which the other specs use
    "--server": ("link-lean-first-server.txt",
                 "go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.storage "
                 "go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3 "
                 "_root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org go_etcd_io.raft.v3",
                 "go_etcd_io.etcd.server.v3.etcdserver.Assumptions",
                 "The etcd server's proofs (the consistent index and the apply thread)",
                 # (ax-codec, 2026-12-03) and `Net/`'s `models.lab/pbcodec` specs, which leasepb's
                 # generated `PbModel*` methods call (`schema.MustUnsafePutLease`)
                 ["", "Net"]),
    "--concurrency": ("link-lean-first-concurrency.txt",
                      "go_etcd_io.etcd.client.v3.concurrency go_etcd_io.etcd.api.v3",
                      "go_etcd_io.etcd.client.v3.concurrency.Assumptions",
                      "The `client/v3/concurrency` package's proofs (`Session`) and the clientv3 "
                      "functions they and the next recipes use", [""]),
    "--leasing": ("link-lean-first-leasing.txt",
                  "go_etcd_io.etcd.client.v3.leasing go_etcd_io.etcd.api.v3",
                  "go_etcd_io.etcd.client.v3.leasing.Assumptions",
                  "The `client/v3/leasing` package's proofs (the lease cache) and the functions "
                  "they call", [""]),
    # (#100, 2026-12-19) the key-prefix wrapper `namespace.NewKV`
    "--namespace": ("link-lean-first-namespace.txt",
                    "go_etcd_io.etcd.client.v3.«namespace» go_etcd_io.etcd.api.v3",
                    "go_etcd_io.etcd.client.v3.«namespace».Assumptions",
                    "The `client/v3/namespace` package's proofs (the key-prefix wrapper) and the clientv3 "
                    "functions they call", [""]),
    # (#101 item 8, 2026-12-21) the revision-ordering wrapper `ordering.NewKV`
    "--ordering": ("link-lean-first-ordering.txt",
                   "go_etcd_io.etcd.client.v3.ordering go_etcd_io.etcd.api.v3",
                   "go_etcd_io.etcd.client.v3.ordering.Assumptions",
                   "The `client/v3/ordering` package's proofs (the revision-ordering wrapper) and the clientv3 "
                   "functions they call", [""]),
    # (#102 item 7, 2026-12-22) the endpoint manager (`client/v3/naming/endpoints`)
    "--naming": ("link-lean-first-naming.txt",
                 "go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3",
                 "go_etcd_io.etcd.client.v3.naming.resolver.Assumptions",
                 "The `client/v3/naming` packages' proofs (the endpoint manager and its JSON) and the clientv3 "
                 "functions they call", [""]),
    # (#102 item 8, 2026-12-22) the prefix syncer `mirror.NewSyncer`
    "--mirror": ("link-lean-first-mirror.txt",
                 "go_etcd_io.etcd.client.v3.mirror go_etcd_io.etcd.api.v3",
                 "go_etcd_io.etcd.client.v3.mirror.Assumptions",
                 "The `client/v3/mirror` package's proofs (the prefix syncer) and the clientv3 "
                 "functions they call", [""]),
    # the mvcc KV core (etcd's server/v3/storage/mvcc)
    "--mvcc": ("link-lean-first-mvcc.txt", "go_etcd_io.etcd.server.v3.storage.mvcc",
               "go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions",
               "The mvcc KV core's proofs (etcd's `server/v3/storage/mvcc`)", [""]),
    # etcd's backend (server/v3/storage/backend) over bbolt's key-value contract
    "--backend": ("link-lean-first-backend.txt", "go_etcd_io.etcd.server.v3.storage.backend",
                  "go_etcd_io.etcd.server.v3.storage.backend.Assumptions",
                  "The backend's proofs (etcd's `server/v3/storage/backend`) and the trust "
                  "boundary they rest on (bbolt's key-value contract)", [""]),
    # the interval tree (etcd's pkg/v3/adt), the watchable store's
    "--adt": ("link-lean-first-adt.txt", "go_etcd_io.etcd.pkg.v3.adt",
              "go_etcd_io.etcd.pkg.v3.adt.Assumptions",
              "The interval tree's proofs (etcd's `pkg/v3/adt`)", [""]),
    # the server's txn package (etcd's server/v3/etcdserver/txn), over the mvcc core
    "--txn": ("link-lean-first-txn.txt",
              "go_etcd_io.etcd.server.v3.etcdserver.txn go_etcd_io.etcd.server.v3.storage.mvcc "
              "go_etcd_io.etcd.api.v3",
              "go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions",
              "The server's `txn` package's proofs (etcd's `server/v3/etcdserver/txn`) and the "
              "functions they call", [""]),
    # the server's apply package (etcd's server/v3/etcdserver/apply), over the txn package
    "--apply": ("link-lean-first-apply.txt",
                "go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.server.v3.etcdserver.txn "
                "go_etcd_io.etcd.server.v3.storage.mvcc go_etcd_io.etcd.api.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 "
                "go_uber_org",
                "go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions",
                "The server's `apply` package's proofs (etcd's `server/v3/etcdserver/apply`) and the "
                "functions they call", [""]),
    # the gRPC KV service (etcd's server/v3/etcdserver/api/v3rpc), over the server's request
    # path; its assumptions include the server's
    "--v3rpc": ("link-lean-first-v3rpc.txt",
                "go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc go_etcd_io.etcd.server.v3.etcdserver "
                "go_etcd_io.etcd.api.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3",
                "go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions",
                "The gRPC KV service's proofs (etcd's `server/v3/etcdserver/api/v3rpc`) and the "
                "functions they call", [""]),
    # the client's KV path over gRPC (unit C1, the client meets the server)
    "--client": ("link-lean-first-client.txt", "go_etcd_io.etcd.client.v3 go_etcd_io.etcd.api.v3",
                 "go_etcd_io.etcd.client.v3.Assumptions",
                 "The client's KV path over gRPC (`client/v3`'s `NewKV`, `kv.Put`, `kv.Get`, `kv.Do`, the "
                 "retry client, the generated stub) and the trust boundary it rests on (grpc's "
                 "`ClientConn.Invoke`)", [""]),
    "--recipes": ("link-lean-first-recipes.txt",
                  "go_etcd_io.etcd.client.v3.experimental.recipes go_etcd_io.etcd.api.v3",
                  "go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions",
                  "The `client/v3/experimental/recipes` package's proofs and the functions they "
                  "call", [""]),
    # the Lock and Election services' servers (etcd's server/v3/etcdserver/api/v3lock,
    # v3election; the auth plan's A3c), over the client's concurrency package (`@`) and the
    # server's client as contracts
    "--v3lock": ("link-lean-first-v3lock.txt",
                 "go_etcd_io.etcd.server.v3.etcdserver.api.v3lock go_etcd_io.etcd.client.v3.concurrency",
                 "go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.Assumptions",
                 "The Lock service's server's proofs (`server/v3/etcdserver/api/v3lock`)", [""]),
    "--v3election": ("link-lean-first-v3election.txt",
                     "go_etcd_io.etcd.server.v3.etcdserver.api.v3election go_etcd_io.etcd.client.v3.concurrency",
                     "go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Assumptions",
                     "The Election service's server's proofs (`server/v3/etcdserver/api/v3election`)", [""]),
    # etcd's linearizable read loop (etcd's server/v3/etcdserver/read), over its contracts
    "--read": ("link-lean-first-read.txt", "go_etcd_io.etcd.server.v3.etcdserver.read",
               "go_etcd_io.etcd.server.v3.etcdserver.read.Assumptions",
               "The linearizable read loop's proofs (etcd's `server/v3/etcdserver/read`) and the "
               "functions they call", [""]),
    # the functions of otel's packages that package initializers call (real start-up's initializers,
    # 2026-12-24), under the assumptions of the OTLP exporter, which imports them all
    "--otel": ("link-lean-first-otel.txt", "",
               "go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.Assumptions",
               "The functions of otel's SDK and OTLP trace exporter that their package initializers "
               "call", [""]),
    # etcd-grove's trust boundary of `fmt` and `context`, shared by unrelated Links (`@`)
    "--fmt": ("link-lean-first-fmt.txt", "", "_root_.Perennial.fmt.Assumptions",
              "etcd-grove's trust boundary of `fmt` (axioms)", [""]),
    "--context": ("link-lean-first-context.txt", "", "_root_.Perennial.context.Assumptions",
                  "etcd-grove's trust boundary of `context` (axioms)", [""]),
    # the Raft proof (raft v3.7 plus the read-index fix, project raft of etc/goose.py) and the
    # trust boundary of protobuf-go it rests on (Spec/google_golang_org/protobuf/proto/, stage R1)
    # (#37 stage S3d) and `Net/`'s specs: the protobuf model's `models.lab/pbcodec`, which raftpb's
    # generated `PbModel*` methods call
    "--raft": ("link-lean-first-raft.txt", "go_etcd_io.raft.v3",
               "go_etcd_io.raft.v3.Assumptions",
               "The Raft proof (raft v3.7 plus the read-index fix)", ["", "Net"]),
    # the witness experiment (the parallel tree RaftWitness/, project raft-witness of
    # etc/goose.py): its Raft proof, and the key-value store on it (project kvwitness). A spec
    # of the part (`RaftWitness/Spec/`) is linked in place of the main tree's of the same
    # function (its copies of `slices.Sort`, the `proto` axioms, ...); the other callees (`fmt`'s,
    # lintest's, porcupine's) are the main tree's.
    "--raft-witness": ("link-lean-first-raft-witness.txt", "go_etcd_io.raft.v3",
                       "go_etcd_io.raft.v3.Assumptions",
                       "The Raft proof of the witness experiment (raft v3.7 plus the read-index "
                       "fix and witness support, `RaftWitness/`)", ["", "RaftWitness"]),
    # raft's `with_tla` build (the parallel tree RaftTla/, project raft-tla of etc/goose.py): the
    # same proofs as `--raft`'s, compiled against that build (etc/gen-raft-tla.py), with the trace
    # hooks' own proofs and their helpers' (`traceEvent`, `traceNodeEvent`, ...), which exist in
    # that build only. A module of the part is linked in place of the main tree's. (#37 stage S3d,
    # 2026-12-03) And `Net/`'s specs, as `--raft`: the `proto` theorems at raftpb's types call
    # raftpb's generated `PbModel*` methods, which call `models.lab/pbcodec`.
    "--raft-tla": ("link-lean-first-raft-tla.txt", "go_etcd_io.raft.v3",
                   "go_etcd_io.raft.v3.Assumptions",
                   "The Raft proof in raft's `with_tla` build (`RaftTla/`: the trace hooks with their "
                   "bodies, for the trace check)", ["", "RaftTla", "Net"]),
    "--kvwitness": ("link-lean-first-kvwitness.txt",
                    "github_com.mit_pdos.etcd_grove.examples.raft.kvwitness go_etcd_io.raft.v3 "
                    "github_com.mit_pdos.etcd_grove.examples.lib.lintest github_com.anishathalye.porcupine",
                    "github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.Assumptions",
                    "The key-value store example's proofs on the witness raft (`examples/raft/kvwitness`, "
                    "`RaftWitness/`)", ["", "RaftWitness"]),
    # porcupine (third_party/porcupine), the linearizability checker of etcd's robustness tests
    "--porcupine": ("link-lean-first-porcupine.txt", "github_com.anishathalye.porcupine",
                    "github_com.anishathalye.porcupine.Assumptions",
                    "Porcupine's proofs (`third_party/porcupine`: the checker, its entry points)",
                    [""]),
    # porcupine's pull request #46 (third_party/porcupine-dag, the part PorcupineDag/, project
    # porcupine-dag of etc/goose.py): a spec of the part is linked in place of v1.3.1's
    "--porcupine-dag": ("link-lean-first-porcupine-dag.txt", "github_com.anishathalye.porcupine",
                        "github_com.anishathalye.porcupine.Assumptions",
                        "Porcupine pull request #46's proofs (`third_party/porcupine-dag`, the DAG "
                        "search: the checker, its entry points; `PorcupineDag/`)",
                        ["", "PorcupineDag"]),
    # the generic driver over porcupine (examples/lib/lintest), over porcupine's (`@`)
    "--lintest": ("link-lean-first-lintest.txt",
                  "github_com.mit_pdos.etcd_grove.examples.lib.lintest github_com.anishathalye.porcupine",
                  "github_com.mit_pdos.etcd_grove.examples.lib.lintest.Assumptions",
                  "The porcupine driver's proofs (`examples/lib/lintest`)", [""]),
    # the driver with an apply told the client's id (examples/lib/lintest/perclient), over
    # porcupine's (`@`)
    "--perclient": ("link-lean-first-perclient.txt",
                    "github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient "
                    "github_com.anishathalye.porcupine",
                    "github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Assumptions",
                    "The porcupine driver's per-client variant's proofs "
                    "(`examples/lib/lintest/perclient`)", [""]),
    # the bbolt etcd-API workload's sequential model (examples/bbolt/etcdapi/model.go,
    # notes/bbolt-etcdapi-proof.md W1)
    "--etcdapi": ("link-lean-first-etcdapi.txt",
                  "github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi",
                  "github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions",
                  "The bbolt etcd-API workload's model proofs (`examples/bbolt/etcdapi`)", [""]),
    # its instance, a counter under a mutex (examples/lib/lintest/counter), over the driver's (`@`)
    "--lintest-counter": ("link-lean-first-lintest-counter.txt",
                          "github_com.mit_pdos.etcd_grove.examples.lib.lintest.counter "
                          "github_com.mit_pdos.etcd_grove.examples.lib.lintest "
                          "github_com.anishathalye.porcupine",
                          "github_com.mit_pdos.etcd_grove.examples.lib.lintest.counter.Assumptions",
                          "The porcupine driver's instance's proofs (`examples/lib/lintest/counter`)",
                          [""]),
    # the log-applied register (examples/lib/lintest/logkv): writes take effect in the apply
    # goroutine; over the driver's (`@`)
    "--lintest-logkv": ("link-lean-first-lintest-logkv.txt",
                        "github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkv "
                        "github_com.mit_pdos.etcd_grove.examples.lib.lintest "
                        "github_com.anishathalye.porcupine",
                        "github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkv.Assumptions",
                        "The log-applied register's proofs (`examples/lib/lintest/logkv`)",
                        [""]),
    "--lintest-logkvcompact": ("link-lean-first-lintest-logkvcompact.txt",
                        "github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkvcompact "
                        "github_com.mit_pdos.etcd_grove.examples.lib.lintest "
                        "github_com.anishathalye.porcupine",
                        "github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkvcompact.Assumptions",
                        "The log-applied register's variant's proofs (`examples/lib/lintest/logkvcompact`)",
                        [""]),
    "--lintest-logkvsnap": ("link-lean-first-lintest-logkvsnap.txt",
                        "github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkvsnap "
                        "github_com.mit_pdos.etcd_grove.examples.lib.lintest "
                        "github_com.anishathalye.porcupine",
                        "github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkvsnap.Assumptions",
                        "The log-applied register's variant's proofs (`examples/lib/lintest/logkvsnap`)",
                        [""]),
    "--lintest-logkvrw": ("link-lean-first-lintest-logkvrw.txt",
                        "github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkvrw "
                        "github_com.mit_pdos.etcd_grove.examples.lib.lintest "
                        "github_com.anishathalye.porcupine",
                        "github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkvrw.Assumptions",
                        "The log-applied register's variant's proofs (`examples/lib/lintest/logkvrw`)",
                        [""]),
    "--lintest-logkvappend": ("link-lean-first-lintest-logkvappend.txt",
                        "github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkvappend "
                        "github_com.mit_pdos.etcd_grove.examples.lib.lintest "
                        "github_com.anishathalye.porcupine",
                        "github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkvappend.Assumptions",
                        "The log-applied register's variant's proofs (`examples/lib/lintest/logkvappend`)",
                        [""]),
    # the linearizability instance's KV workload (the library examples/lib/txnwork, moved out of
    # examples/etcd/txnlin on 2026-11-27; notes/linkv-txn-plan.md): its porcupine model (stage E),
    # `Apply` (stage F), its generator (stage G)
    "--linkvtxn": ("link-lean-first-linkvtxn.txt",
                   "github_com.mit_pdos.etcd_grove.examples.lib.txnwork "
                   "github_com.mit_pdos.etcd_grove.examples.lib.lintest "
                   "github_com.anishathalye.porcupine",
                   "github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions",
                   "The KV-workload linearizability instance's workload proofs (`examples/lib/txnwork`)", [""]),
    # its driver (examples/etcd/txnlin): `Check` (over lintest's, `@`) and `Main` (over the server's,
    # v3rpc's and the client's, `@`; stage G), over the library's results (`REUSES`)
    "--linkvtxn-main": ("link-lean-first-linkvtxn-main.txt",
                        "github_com.mit_pdos.etcd_grove.examples.etcd.txnlin "
                        "github_com.mit_pdos.etcd_grove.examples.lib.txnwork "
                        "github_com.mit_pdos.etcd_grove.examples.lib.lintest "
                        "github_com.anishathalye.porcupine",
                        "github_com.mit_pdos.etcd_grove.examples.etcd.txnlin.Assumptions",
                        "The KV-workload linearizability instance's driver proofs (`examples/etcd/txnlin`)", [""]),
    # the three-member instance under network partitions (examples/etcd/partition, notes/partition-plan.md):
    # its `startCluster` (over `--cluster3`'s `StartCluster` and `NewClient`, `@`; until 2026-11-05
    # its own `startMember`, `startBridge`, `partitioner`), `Apply` (over linkvtxn's `Apply`, `@`),
    # `Check` (over the driver's and linkvtxn's, `@`; notes/linkv3p-txn-plan.md), `Main` and
    # `MainWatch` (over `--cluster3`'s `Partitioner`, `@`)
    "--linkv3p": ("link-lean-first-linkv3p.txt",
                  "github_com.mit_pdos.etcd_grove.examples.etcd.partition "
                  "github_com.mit_pdos.etcd_grove.examples.lib.txnwork "
                  "github_com.mit_pdos.etcd_grove.examples.lib.lintest "
                  "github_com.anishathalye.porcupine",
                  "github_com.mit_pdos.etcd_grove.examples.etcd.partition.Assumptions",
                  "The partitioned three-member instance's proofs (`examples/etcd/partition`)", [""]),
    # GetAny's logically atomic spec over a prophecy patch (examples/goose/prophkv, 2026-11-03)
    "--prophkv": ("link-lean-first-prophkv.txt",
                  "github_com.mit_pdos.etcd_grove.examples.goose.prophkv",
                  "github_com.mit_pdos.etcd_grove.examples.goose.prophkv.Assumptions",
                  "The prophecy-patch example's proofs (`examples/goose/prophkv`)", [""]),
    # the watch example (examples/etcd/watch, D23): its functions, the watch's options, and `Main`
    # (over the server's, v3rpc's, the client's and `context`'s, `@`)
    "--watchkv": ("link-lean-first-watchkv.txt",
                  "github_com.mit_pdos.etcd_grove.examples.etcd.watch",
                  "github_com.mit_pdos.etcd_grove.examples.etcd.watch.Assumptions",
                  "The watch example's proofs (`examples/etcd/watch`)", [""]),
    # the authentication example's set-up, workload and checks (the library examples/lib/authwork,
    # moved out of examples/etcd/auth on 2026-11-27; the auth plan's E2b)
    "--authkv": ("link-lean-first-authkv.txt",
                 "github_com.mit_pdos.etcd_grove.examples.lib.authwork",
                 "github_com.mit_pdos.etcd_grove.examples.lib.authwork.Assumptions",
                 "The authentication example's workload proofs (`examples/lib/authwork`)", [""]),
    # its driver (examples/etcd/auth): the member's start, `Run` and `Main`, over the library's
    # results (`REUSES`)
    "--authkv-main": ("link-lean-first-authkv-main.txt",
                      "github_com.mit_pdos.etcd_grove.examples.etcd.auth "
                      "github_com.mit_pdos.etcd_grove.examples.lib.authwork",
                      "github_com.mit_pdos.etcd_grove.examples.etcd.auth.Assumptions",
                      "The authentication example's driver proofs (`examples/etcd/auth`)", [""]),
    # the cache watch example (examples/etcd/cache): watchkv's functions, the cache watch's options,
    # and `Main` (over the server's, v3rpc's, the client's, `context`'s and the cache's, `@`)
    "--cachekv": ("link-lean-first-cachekv.txt",
                  "github_com.mit_pdos.etcd_grove.examples.etcd.cache",
                  "github_com.mit_pdos.etcd_grove.examples.etcd.cache.Assumptions",
                  "The cache watch example's proofs (`examples/etcd/cache`)", [""]),
    # the client Kubernetes' etcd3 store calls (client/v3/kubernetes, notes/k8s-etcd3-plan.md
    # phase 3), with the clientv3 functions it calls (as linkvtxn's, under its assumptions)
    "--k8s": ("link-lean-first-k8s.txt",
              "go_etcd_io.etcd.client.v3.kubernetes",
              "go_etcd_io.etcd.client.v3.kubernetes.Assumptions",
              "The Kubernetes client's proofs (`client/v3/kubernetes`)", [""]),
    # the Kubernetes etcd3 store's linearizability driver (examples/k8s/etcd3,
    # notes/k8s-etcd3-plan.md phase 6): its Go model of the store and porcupine model, its codec,
    # `Apply` (over the store's, `@`), its generator, `Check` (over the porcupine driver's, `@`),
    # the seeding and `Main` (over the shared start's, the clients' and the store's, `@`)
    "--k8setcd3": ("link-lean-first-k8setcd3.txt",
                   "github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 "
                   "github_com.mit_pdos.etcd_grove.examples.lib.lintest "
                   "github_com.anishathalye.porcupine",
                   "github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions",
                   "The Kubernetes etcd3 store's linearizability driver's proofs (`examples/k8s/etcd3`)", [""]),
    # the Kubernetes etcd3 store (k8s.io/apiserver/pkg/storage/etcd3 and storage,
    # notes/k8s-etcd3-plan.md phases 1 and 4), over the kubernetes client (`@`)
    "--k8s-etcd3": ("link-lean-first-k8s-etcd3.txt",
                    "k8s_io.apiserver.pkg.storage.etcd3 k8s_io.apiserver.pkg.storage",
                    "k8s_io.apiserver.pkg.storage.etcd3.Assumptions",
                    "The Kubernetes etcd3 store's proofs (`k8s.io/apiserver/pkg/storage/etcd3`)", [""]),
    # the Kubernetes watch cache's reads (k8s.io/apiserver/pkg/storage/cacher, its store and
    # progress requester; KEP-6404, notes/kep-6404-plan.md), over the B-tree's (`@`)
    "--cacher": ("link-lean-first-cacher.txt",
                 "k8s_io.apiserver.pkg.storage.cacher k8s_io.apiserver.pkg.storage.cacher.store "
                 "k8s_io.apiserver.pkg.storage.cacher.progress",
                 "k8s_io.apiserver.pkg.storage.cacher.Assumptions",
                 "The Kubernetes watch cache's proofs (`k8s.io/apiserver/pkg/storage/cacher`)", [""]),
    # the examples' shared start (examples/lib/etcdstart, D33): a member's configuration and server
    # (over the server's, `@`), its gRPC service (over v3rpc's, `@`) and a client (over the
    # client's `New`, `@`), which the examples' Links take as `@` callees
    # client-go's work queue (k8s.io/client-go/util/workqueue, notes/k8s-daemonset-plan.md phase 2):
    # the typed queue, the rate limiters, the delaying and rate-limiting queues, over sets' and
    # the trust boundary of k8s.io/utils/clock, klog, x/time/rate, container/heap and math
    "--workqueue": ("link-lean-first-workqueue.txt",
                    "k8s_io.client_go.util.workqueue k8s_io.apimachinery.pkg.util.sets",
                    "k8s_io.client_go.util.workqueue.Assumptions",
                    "client-go's work queue's proofs (`k8s.io/client-go/util/workqueue`)", [""]),
    # client-go's consistency store (k8s.io/client-go/util/consistency, notes/k8s-daemonset-plan.md
    # phase 2) and apimachinery's resource versions, over the trust boundary of
    # `schema.GroupResource.String`
    "--consistency": ("link-lean-first-consistency.txt",
                      "k8s_io.client_go.util.consistency k8s_io.apimachinery.pkg.util.resourceversion",
                      "k8s_io.client_go.util.consistency.Assumptions",
                      "client-go's consistency store's proofs (`k8s.io/client-go/util/consistency`)",
                      [""]),
    # client-go's local cache (k8s.io/client-go/tools/cache, notes/k8s-daemonset-plan.md phase 2):
    # the store keys and the thread-safe store, over sets' and the trust boundary of
    # `strconv.ParseInt`
    "--k8scache": ("link-lean-first-k8scache.txt",
                   "k8s_io.client_go.tools.cache k8s_io.apimachinery.pkg.util.sets "
                   "k8s_io.client_go.tools.cache.synctrack k8s_io.utils.buffer",
                   "k8s_io.client_go.tools.cache.Assumptions",
                   "client-go's local cache's proofs (`k8s.io/client-go/tools/cache`)", [""]),
    # client-go's informers above the store (k8s.io/client-go/listers, informers,
    # notes/k8s-daemonset-plan.md phase 4): the listers, over the store's results (`@`, linked in
    # the cache's Link) and apimachinery's errors, under the informer factory's assumptions (which
    # include the listers' and the store's)
    "--k8sinformers": ("link-lean-first-k8sinformers.txt",
                       "k8s_io.client_go.listers k8s_io.client_go.listers.apps.v1 "
                       "k8s_io.client_go.listers.core.v1 k8s_io.client_go.informers",
                       "k8s_io.client_go.informers.Assumptions",
                       "client-go's informers' proofs above the store (`k8s.io/client-go/listers`, "
                       "`k8s.io/client-go/informers`)", [""]),
    # the model API server (examples/k8s/daemonset/apimodel, notes/k8s-daemonset-plan.md phase 3):
    # trusted Go (D50) whose specs are an internal layer of the DaemonSet controller's proof, over
    # the trust boundary of the API types' `DeepCopyObject` and apimachinery's error constructors
    "--apimodel": ("link-lean-first-apimodel.txt",
                   "github_com.mit_pdos.etcd_grove.examples.k8s.daemonset.apimodel",
                   "github_com.mit_pdos.etcd_grove.examples.k8s.daemonset.apimodel.Assumptions",
                   "The model API server's proofs (`examples/k8s/daemonset/apimodel`)", [""]),
    # minibolt (examples/osfs/bboltfs): its page and meta helpers (page.go)
    "--bboltfs": ("link-lean-first-bboltfs.txt",
                  "github_com.mit_pdos.etcd_grove.examples.osfs.bboltfs",
                  "github_com.mit_pdos.etcd_grove.examples.osfs.bboltfs.Assumptions",
                  "minibolt's proofs (`examples/osfs/bboltfs`: the page and meta helpers of `page.go`)",
                  [""]),
    "--common": ("link-lean-first-common.txt",
                 "github_com.mit_pdos.etcd_grove.examples.lib.etcdstart",
                 "github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions",
                 "The examples' shared start's proofs (`examples/lib/etcdstart`)", [""]),
    # the three-member cluster's start under partitions (examples/lib/cluster3, 2026-11-05; until
    # then `--linkv3p`'s): `StartMember` (the shared `NewMember` plus the member's gRPC server, over
    # the server's, v3rpc's and grpc's, `@`), `StartBridge`, `Partitioner` (over the server's
    # `MemberID`/`CutPeer`/`MendPeer`, `@`), `StartCluster` and `NewClient` (over the shared
    # `NewClients`, `@`)
    "--cluster3": ("link-lean-first-cluster3.txt",
                   "github_com.mit_pdos.etcd_grove.examples.lib.cluster3",
                   "github_com.mit_pdos.etcd_grove.examples.lib.cluster3.Assumptions",
                   "The three-member cluster's start's proofs (`examples/lib/cluster3`)", [""]),
    # the trace check's checker (examples/raft/tracecheck/etcdraft, layer C of
    # notes/trace-validation-plan.md): every proof over its callees', all in the package
    "--tracecheck": ("link-lean-first-tracecheck.txt",
                     "github_com.mit_pdos.etcd_grove.examples.raft.tracecheck.etcdraft",
                     "github_com.mit_pdos.etcd_grove.examples.raft.tracecheck.etcdraft.Assumptions",
                     "The trace checker's proofs (`examples/raft/tracecheck/etcdraft`, the Go "
                     "transcription of raft's TLA+ trace specification)", [""]),
    # the checker of Antithesis's model (examples/raft/antithesis/check, #33 S3b): every proof over
    # its callees', all in the package
    "--antcheck": ("link-lean-first-antcheck.txt",
                   "github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check",
                   "github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions",
                   "The proofs of the checker of Antithesis's model of raft (`examples/raft/antithesis/"
                   "check`, the Go transcription of `EtcdRaft.tla` and `EtcdBinding.tla`)", [""]),
    # (#68 H1) the checker of Antithesis's model of hashicorp raft (examples/dsverify/hraft/examples/
    # antithesis/check, the part Hraft/): every proof over its callees', all in the package
    "--hraft-check": ("link-lean-first-hraft-check.txt",
                      "github_com.hashicorp.raft.examples.antithesis.check",
                      "github_com.hashicorp.raft.examples.antithesis.check.Assumptions",
                      "The proofs of the checker of Antithesis's model of hashicorp raft (`examples/"
                      "antithesis/check` of the hraft fork, the Go transcription of `HashicorpRaft.tla` and "
                      "`RaftBinding.tla`; `Hraft/`)", ["Hraft"]),
    # the Antithesis harness (examples/raft/antithesis, #33 S4): over the checker's results, raft's
    # and Perennial's
    "--antithesis": ("link-lean-first-antithesis.txt",
                     "github_com.mit_pdos.etcd_grove.examples.raft.antithesis",
                     "github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions",
                     "The Antithesis harness's proofs (`examples/raft/antithesis`: three verified raft "
                     "`RawNode`s run concurrently, their reports checked against Antithesis's model)",
                     [""]),
    # (etcd-dist D2, 2026-11-24) etcd_safe's deployment check (`examples/etcd/dist/deployment`) and the
    # member ids it computes (`membership.NewMember`'s chain, also in the server's list)
    "--deployment": ("link-lean-first-deployment.txt",
                     "github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment "
                     "go_etcd_io.etcd.server.v3.etcdserver.api.membership go_etcd_io.etcd.client.pkg.v3.types",
                     "github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Assumptions",
                     "etcd_safe's deployment check (`examples/etcd/dist/deployment`)", [""]),
    # (real start-up, 2026-12-24) the URL lists and maps of etcd's configuration, the TLS versions
    "--clientpkg": ("link-lean-first-clientpkg.txt",
                    "go_etcd_io.etcd.client.pkg.v3.types go_etcd_io.etcd.client.pkg.v3.tlsutil",
                    "go_etcd_io.etcd.client.pkg.v3.types.Assumptions",
                    "The proofs of `client/pkg/v3/types` and `client/pkg/v3/tlsutil` as etcd's configuration uses "
                    "them", [""]),
    # (real start-up, 2026-12-24) the configuration of etcd's own main
    "--embed": ("link-lean-first-embed.txt",
                "go_etcd_io.etcd.server.v3.embed",
                "go_etcd_io.etcd.server.v3.embed.Assumptions",
                "The methods of `embed.Config` that only compute (`server/v3/embed`)", [""]),
}
# The GooseLang extensions a mode's specs assume (their binders, after the semantics variables): the
# Linux file extension's specs are over any semantics of it with `FsSemOk`
# (`GooseLang/Ext/Fs/SemOk.lean`), so that they hold over a restricted one (`NoTear.lean`).
EXTS = {"--bboltfs": "[ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]"}
# The package assumptions a mode's sections take beside its own package's (after `package_sem`): those
# of packages its proofs call into that its package's `Assumptions` does not import (`types`'s and
# `strings`'s come from the deployment's)
PKG_ASMS = {"--clientpkg": "[go_etcd_io.etcd.client.pkg.v3.tlsutil.Assumptions]",
            "--deployment": "[go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions] "
                            "[_root_.Perennial.sort.Assumptions] [_root_.Perennial.crypto.sha1.Assumptions] "
                            "[encoding.binary.Assumptions]"}
# The namespaces a mode's links open before those binders (the file extension's names are in `Fs`).
EXT_OPENS = {"--bboltfs": "\nopen Fs\n"}
# The request ids' issue record (`GooseLang/Ext/IdIssue`, the restart plan's R2c stage 2): the trusted
# model of `idutil`'s `Generator.Next` steps through it, so every mode whose links reach `Next`'s
# proof (the server's, and those linking over it) takes its `HasExt`.
for _m in ["--server", "--v3rpc", "--common", "--cluster3", "--linkv3p", "--linkvtxn", "--linkvtxn-main", "--watchkv", "--authkv", "--authkv-main",
           "--cachekv", "--k8setcd3", "--k8s", "--k8s-etcd3"]:
    EXTS[_m] = "[HasExt idIssueExt]"
# (#80, 2026-12-04) The process environment is the Linux file extension's (`Fs.OsState.env`): `os.Getenv`'s
# spec, and those of `verify.IsVerificationEnabled`, `verify.Verify` and the backend's `ValidateCalled*`
# over it, hold under a registration of the extension, which their proofs take as binders; so every mode
# whose links reach them (the backend's, mvcc's (and its API results'), the server's, and those linking over
# them) takes it.
for _m in ["--backend", "--mvcc", "--mvccfull", "--txn", "--apply", "--server", "--v3rpc", "--common", "--cluster3", "--linkv3p",
           "--linkvtxn", "--linkvtxn-main", "--watchkv", "--authkv", "--authkv-main", "--cachekv", "--k8setcd3",
           "--k8s", "--k8s-etcd3"]:
    EXTS[_m] = " ".join(x for x in ["[ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]", EXTS.get(_m)] if x)
# The mode whose results are put in a namespace of their own (see the docstring).
NAMESPACED = {"--backend": "backend", "--client": "client", "--concurrency": "concurrency", "--leasing": "leasing", "--namespace": "«namespace»", "--ordering": "ordering", "--mirror": "mirror", "--naming": "naming", "--recipes": "recipes", "--v3lock": "v3lock", "--v3election": "v3election",
              "--txn": "txn", "--porcupine": "porcupine", "--porcupine-dag": "porcupine", "--lintest": "lintest", "--perclient": "perclient",
              "--lintest-counter": "lintest", "--etcdapi": "bbolt_etcdapi", "--lintest-logkv": "lintest", "--lintest-logkvcompact": "lintest", "--lintest-logkvsnap": "lintest", "--lintest-logkvrw": "lintest", "--lintest-logkvappend": "lintest", "--linkv3p": "etcd_partition", "--linkvtxn": "etcd_txnlin", "--linkvtxn-main": "etcd_txnlin", "--watchkv": "etcd_watch", "--prophkv": "goose_prophkv", "--authkv": "etcd_auth", "--authkv-main": "etcd_auth", "--cachekv": "etcd_cache", "--common": "etcdstart", "--cluster3": "cluster3", "--k8s": "kubernetes", "--k8s-etcd3": "k8s", "--cacher": "cacher", "--k8setcd3": "k8s_etcd3", "--apply": "apply", "--v3rpc": "v3rpc", "--read": "read",
              "--workqueue": "workqueue", "--consistency": "consistency", "--k8scache": "k8scache", "--k8sinformers": "k8sinformers",
              "--apimodel": "apimodel", "--bboltfs": "osfs_bboltfs", "--deployment": "etcd_dist",
              "--clientpkg": "clientpkg", "--embed": "embed_config"}
# The Links a mode imports for the callees' results they already define (see "Reuse" above), by
# their module below `Proof/`, beside those of its `@` callees.
REUSES = {"--server": ["Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Link"],
          # (2026-11-27) the drivers over their workload libraries' Links
          "--linkvtxn-main": ["Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Link"],
          "--authkv-main": ["Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.Link"]}
# The modules a mode imports beside its proofs (its package's translation, through its `Base`,
# while no proof of the package is linked yet: the v3rpc package's unit 0).
EXTRA_IMPORTS = {"--consistency": ["Perennial.Proof.strings.Link"],
                 # (#92 landing 2a) the file extension's `os.RemoveAll` (`cleanupTmpDB`, an `=` callee)
                 "--backend": ["Proof.os.RemoveAllFileS"],
                 # (etcd-dist D2) Perennial's results the member ids' proofs take (`=` callees), net/http's
                 # `URL.String` boundary, `fmt.Errorf` of basic arguments
                 "--clientpkg": ["Perennial.Proof.strings.Link", "Proof.net.http.Axioms",
                                 "Proof.go_etcd_io.etcd.client.pkg.v3.types.NewURLsLinked",
                                 "Proof.fmt.ErrorfStrs", "Proof.io.fs.FileMode__String"],
                 "--embed": ["Proof.net.http.Axioms", "Proof.net.url.Results", "Net.Proof.net.SplitHostPortLinked",
                             "Perennial.Proof.fmt.Link", "Perennial.Proof.sort.Link", "Perennial.Proof.strings.Link",
                             "Perennial.Proof.sync.Link", "Proof.go_etcd_io.etcd.pkg.v3.flags.Link",
                             # (#102 item 6) the server's `StoppingNotify` (`errHandler`, an `=` callee)
                             "Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__StoppingNotify"],
                 "--deployment": ["Perennial.Proof.strings.Link", "Perennial.Proof.sort.Link",
                                  "Perennial.Proof.crypto.sha1.Link", "Proof.net.http.Axioms",
                                  "Proof.fmt.ErrorfStrs", "Proof.io.fs.FileMode__String"],
                 # (the import tiers, 2026-11-18) the client's laws its proofs take (`=client.*_law_holds`,
                 # `=etcd_txnlin.*_law_holds` callees)
                 "--k8s": ["Proof.go_etcd_io.etcd.client.v3.ClientPutGet",
                           "Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CallsLinked"],
                 # (Q8 stage 1, slice 4) Perennial's `time.Sleep` (`traceReceiveMessage`, `=` callee)
                 # (pb37-pbmsg, 2026-12-03) Perennial's `sync/atomic` (`Entry.PbModelSize`'s size cache)
                 "--raft": ["Perennial.Proof.time.Link", "Perennial.Proof.strings.Link",
                            "Perennial.Proof.sync.atomic.Link"],
                 # (fmt stage 1, 2026-11-24) Perennial's `strings.Join` (raft's `strings.Join`, `=` callee)
                 # (#37 S5, 2026-12-03) `pbEntryC_codecOk` (`raftpb.Entry`'s `PbCodecOk`, `=` callee, as `--raft`'s)
                 "--raft-tla": ["Perennial.Proof.strings.Link", "RaftTla.Proof.go_etcd_io.raft.v3.PbEntryCodecOk"],
                 "--raft-witness": ["Perennial.Proof.strings.Link"],
                 # (prove-ps2-rqb, 2026-11-22) Perennial's `math.Float64bits` (zap's `Float64`, `=` callee)
                 "--client": ["Perennial.Proof.math.Link"],
                 # Perennial's `time.After` (the compactor's watch loop, `=` callee)
                 "--k8s-etcd3": ["Perennial.Proof.time.Link"],
                 # Perennial's linked results `sets.List`'s proof takes as terms (`=` callees)
                 "--k8scache": ["Perennial.Proof.slices.Link", "Perennial.Proof.cmp.Link"],
                 # the informer factory's package (its assumptions, the section's variable)
                 "--k8sinformers": ["GeneratedProof.k8s_io.client_go.informers",
                                    "Proof.k8s_io.client_go.Base"],
                 # Perennial's linked results the model's proofs take as terms (`=` callees)
                 "--apimodel": ["Perennial.Proof.sync.Link", "Perennial.Proof.errors.Link",
                                "Perennial.Proof.time.Link"],
                 # (the `origin/lean` merge, 2026-11-07) mvcc's API laws the watch proofs take
                 # as terms (`=mvcc.api.*` callees)
                 "--v3rpc": ["Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Base", "Perennial.Proof.errors.Link",
                             "Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults",
                             "Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NewMaintenanceHash",
                             "Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashByRevLinked",
                             # (p3-opvar-frag, 2026-12-21) `proto.Size`'s `=` callee
                             "Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponseCodecOkLinked"],
                 # (2026-12-28) `mvccpb.KeyValue`'s codec, for `proto.Marshal`/`Unmarshal` of the stored
                 # key-values (`=pbKvC_codecOk_linked`, ...), and the generic proofs they apply
                 "--mvcc": ["Proof.go_etcd_io.etcd.api.v3.mvccpb.PbKeyValueCodecOkLinked",
                            "Proof.google_golang_org.protobuf.proto.MarshalPbOwnedM",
                            "Proof.google_golang_org.protobuf.proto.UnmarshalPbReuse"],
                 # mvcc's API results the txn proofs take as terms (`=mvcc.api.*` callees: the
                 # API's laws, `NewReadOnlyTxnWrite`'s API spec; the `origin/lean` merge, 2026-11-06)
                 "--txn": ["Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults",
                           # the size walks of the KV messages (`proto.Size`, 2026-12-23)
                           "Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReplyLentLinked"],
                 # the same for the apply proofs (`newHeader`'s and `Compaction`'s `shapes.law`;
                 # the reader tokens, 2026-11-06); (#81 F1, 2026-12-05) `dispatch`'s size law
                 # (`=apply.warnLend_law_holds`)
                 "--apply": ["Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults",
                             "Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiCompactChanResults",
                             "Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WarnLendLinked"],
                 # Perennial's `time` and `sync/atomic` results minibolt's proofs take as terms (`=` callees)
                 "--bboltfs": ["Perennial.Proof.time.Link", "Perennial.Proof.sync.atomic.Link",
                               # (fs single view) the shared open, `Open`'s `=` callee
                               "Proof.os.OpenFileS"],
                 # raft's importable `confchange`/`tracker` specs (`=RaftLink.*` callees),
                 # Perennial's `time` results (`=_root_.Perennial.time.*`), gokv's trusted
                 # `ResolveBytes`'s proved spec (`Cluster.Read`'s prophecy, `=_root_.Perennial.…`)
                 # raft's importable `confchange`/`tracker` specs, Perennial's `time` results
                 # (rafthttp stage 6f) the HTTP boundary's axioms and Perennial's linked results
                 # rafthttp's proofs take as terms (`=` callees)
                 "--server": ["Proof.net.http.Axioms", "Perennial.Proof.time.Link",
                              # (#91 landing B1) `proto.Marshal` of the raft request from the translated codec
                              # (`=proto.MarshalIRR.core_law_holds`)
                              "Proof.google_golang_org.protobuf.proto.MarshalIRRCodecLinked",
                              # (#91 landing B2) `authpb.Role`'s codec, for `proto.MarshalRole`/`UnmarshalRole`
                              # (`=Role.wp_PbModel*`)
                              "Proof.go_etcd_io.etcd.api.v3.authpb.PbRoleLinked",
                              # (#91 landing B2) `authpb.User`'s codec, for `proto.MarshalUser`/`UnmarshalUser`
                              # (`=pbAuthUserC_codecOk_linked`, ...) and the generic proofs they apply
                              "Proof.go_etcd_io.etcd.api.v3.authpb.PbUserCodecOkLinked",
                              "Proof.google_golang_org.protobuf.proto.MarshalPbOwnedM",
                              "Proof.google_golang_org.protobuf.proto.UnmarshalPbReuse",
                              # (#94 pinH H1v, 2026-12-16) the pin gate's witnesses of the axioms in
                              # `NewTimeoutTransport`/`ClientDo`/`probing.NewHandler` (proof modules this
                              # Link imports): every run walking those axioms sees them (G-6)
                              "Proof.net.http.WitTransport",
                              "Proof.github_com.xiang90.probing.NewHandlerWit",
                              "Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.LessorDomainLinked",
                              "Perennial.Proof.sync.Link", "Perennial.Proof.context.Link",
                              "Perennial.Proof.strings.Link",
                              # (stdlib4, 2026-11-21) `binary.Read`/`Write`'s fast path proved over
                              # Perennial's byte orders (`=_root_.Perennial.encoding.binary.*`)
                              "Perennial.Proof.encoding.binary.Link",
                              # (prove-authcrypto, 2026-11-21) the simple token provider's
                              # `genTokenPrefix`'s callees (`=` terms)
                              "Perennial.Proof.crypto.rand.Link", "Perennial.Proof.math.big.Link",
                              # (prove-ps2-succ, 2026-11-22) `v2stats.FollowerStats.Succ`'s `math.Sqrt`
                              "Perennial.Proof.math.Link",
                              # (2026-11-23) `path.Split`/`Base`'s `bytealg.LastIndexByteString`,
                              # Perennial's since its pin 940c686dd (until then translated here)
                              "Perennial.Proof.internal.bytealg.Link",
                              "Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Lemmas",
                              # (rafthttp stage 7d) the snapshot sender's: `bytes.Buffer.Write`'s
                              # axiom, net/http's errors not `errMemberRemoved`
                              "Proof.bytes.Buffer__Write",
                              "Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.NetErr",
                              # (2026-10-27) the node API's results at the server's storage model
                              # (`=srvApi_wp_*` callees)
                              "Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeApiLink",
                              # (the lease-read plan, 2026-10-31) `sort.Sort` for any `Less`, which
                              # `lessor.Leases` takes (`=EtcdGrove.sort.«Sort».wp_anyLess`; an axiom
                              # until 2026-11-21)
                              "Proof.sort.SortAnyLessLinked",
                              # (#102 item 12, 2026-12-23) `types.NewURLs`' `net.SplitHostPort`
                              "Net.Proof.net.SplitHostPortLinked",
                              # (the `lean` merge, R6/R8, 2026-11-07) mvcc's API laws the server's
                              # proofs take as terms (`=mvcc.api.*` callees)
                              "Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults",
                              # (the import tiers, 2026-11-18) `NewServer`'s node start, a law
                              # (`=raftNode_of_StartNode_law_holds`)
                              "Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeStartLinked",
                              # (wal-item3, 2026-11-21) `NewStorage`'s contract proved over the WAL
                              # (`rnNewStorageOk_law_holds`, under `os`'s field assumptions; not yet
                              # passed to `newRaftNode`: imported so the trust-base report sees it)
                              "Proof.go_etcd_io.etcd.server.v3.etcdserver.RnNewStorageLinked",
                              # (#24 J2, 2026-11-23) the encoding/json model's `Marshal` and
                              # jsoncodec's encoders, which membership's JSON proofs take (`=` callees)
                              "Proof.encoding.json.Results", "Net.Proof.models_lab.jsoncodec.Linked",
                              # (#99 gate (C), 2026-12-19) `HashByRev`'s `=` callees: the trust-boundary
                              # axiom `transportErrEtcdTree_okP` with its pin-gate witness (G-6), and
                              # `rpctypes.EtcdError.Error`'s proof (linked in the client's Links too)
                              "Proof.go_etcd_io.etcd.server.v3.etcdserver.TransportErrEtcd",
                              "Proof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError__Error",
                              "Proof.net.http.WithContextCancel"]}
# (R9, the `lean` merge, 2026-11-07) the examples' allocations take mvcc's `names_nonempty.law`
# (`=mvcc.api.*`: the stand-in apply environment's store name)
for _m in ["--cachekv", "--watchkv", "--linkvtxn", "--linkvtxn-main", "--k8setcd3", "--cluster3", "--authkv", "--authkv-main"]:
    EXTRA_IMPORTS.setdefault(_m, []).append("Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults")
# (premises to axioms, 2026-11-24) the examples' bootstrap logs' `bootMarshal` from `proto.Marshal`'s
# trust-boundary axiom at a boot conf change (`=_root_.Perennial.EtcdGrove.proto.wp_MarshalBootConfChange`)
for _m in ["--cachekv", "--watchkv", "--linkvtxn", "--linkvtxn-main", "--k8setcd3", "--cluster3", "--authkv", "--authkv-main"]:
    EXTRA_IMPORTS[_m].append("Proof.google_golang_org.protobuf.proto.MarshalBootConfChangeLinked")
# (the import tiers, 2026-11-18) the laws of the client's linked calls the call proofs take
# (`=client.*_law_holds`, `=*_law_holds` of `CallsLinked.lean`)
EXTRA_IMPORTS["--linkvtxn"] += ["Proof.go_etcd_io.etcd.client.v3.ClientPutGet",
                                "Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CallsLinked"]
EXTRA_IMPORTS["--k8s-etcd3"] += ["Proof.go_etcd_io.etcd.client.v3.ClientPutGet",
                                 "Proof.go_etcd_io.etcd.client.v3.LinkMembers"]
# (the import tiers, 2026-11-18) the linking modules whose laws (`=*_law_holds`) the modes' proofs take
EXTRA_IMPORTS["--k8setcd3"] += ["Proof.go_etcd_io.etcd.client.v3.ClientPutGet"]
# (#37 S5, 2026-12-03) `pbEntryC_codecOk` (`raftpb.Entry`'s `PbCodecOk`, an `=` callee of `limitSize`,
# `entsSize`, `raft.appendEntry`, over this Link's `Entry.PbModel*` results); not RaftNoAx's (its raft calls
# `EntrySize`/`CloneEntry`, and the main tree's module would clash with the part's `InvProto`)
if ALIAS is None:
    EXTRA_IMPORTS["--raft"] += ["Proof.go_etcd_io.raft.v3.PbEntryCodecOk"]
# K5: the in-process client's laws (`=k8s.inProcEtcd_laws_law_holds`, newStore)
EXTRA_IMPORTS["--k8setcd3"] += ["Proof.k8s_io.apiserver.pkg.storage.etcd3.InProcLinked"]
# (#26, 2026-11-24) `bytes.Buffer`'s `Write` and `Bytes` proved over Perennial's (`=_root_.Perennial.bytes.*`)
EXTRA_IMPORTS["--k8setcd3"] += ["Perennial.Proof.bytes.Link"]
# (#88 W2) the etcd-API workload's checker talks over the net extension: its wire proofs take
# `net.Conn.Read`/`Write`'s proofs (`=`-callees) and the sections its `HasExt` and protocol names.
EXTRA_IMPORTS["--etcdapi"] = EXTRA_IMPORTS.get("--etcdapi", []) + ["Net.Proof.net.Conn__Read", "Net.Proof.net.Conn__Write", "Net.Proof.net.Conn__SetWriteDeadline", "Net.Proof.net.Conn__SetReadDeadline", "Perennial.Proof.time.Link", "Perennial.Proof.math.rand.Link", "Net.Proof.net.DialTimeout", "Net.Proof.net.Conn__Close", "Perennial.Proof.sync.Link", "Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.scw.Link", "Proof.github_com.anishathalye.porcupine.Link", "Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WitnessLaw", "Proof.os.RemoveAbsentS", "Proof.os.Remove", "Proof.os.RemoveDirS", "Proof.os.OpenFileExclS", "Proof.os.File__Close", "Proof.os.File__SyncS", "Proof.os.RenameS", "Proof.net.ListenProto", "Net.Proof.net.Listen", "Net.Proof.net.Listener__Accept"]
EXTS["--etcdapi"] = "[HasExt Net.netExt]"
PKG_ASMS["--etcdapi"] = "[π : Net.NetProtoGS] [package_sem_net : net.Assumptions] [eg : EtcdGrove.bbolt_etcdapi.EtcdapiGS] [σ : Net.NetSlotGS]"
EXTRA_IMPORTS["--server"] += ["Proof.bytes.BufferLinked"]
# (#102 item 5) the auth queries' entry contract (`=server_query_entry_on`, a callee of `applyEntryNormal`)
EXTRA_IMPORTS["--server"] += ["Proof.go_etcd_io.etcd.server.v3.etcdserver.QueryEntryLinked"]
# (#102 item 7, 2026-12-22) the encoding/json model's `Marshal`/`Unmarshal` (`=` callees)
EXTRA_IMPORTS["--naming"] = ["Proof.encoding.json.Results"]
# (the continue token's `json.Marshal`, storage.EncodeContinue)
EXTRA_IMPORTS["--k8s-etcd3"] = EXTRA_IMPORTS.get("--k8s-etcd3", []) + [
    "Proof.encoding.json.Results", "Net.Proof.models_lab.jsoncodec.Linked"]
# (m1-adv, 2026-12-11) `netutil.stringsToURLs`' `url.Parse` (`=_root_.Perennial.net.url.Parse.wp`)
EXTRA_IMPORTS["--server"] += ["Proof.net.url.Results"]
for _k in ["--server", "--embed", "--deployment"]:
    EXTRA_IMPORTS[_k] += ["Proof.net.http.URLStringPlainLinked"]
# (2026-12-28) the protobuf model's text encoder, which the generated `PbModelText` methods call (`=` callees)
EXTRA_IMPORTS["--server"] += ["Net.Proof.models_lab.pbtext.Linked"]
# and the text methods of etcd's messages, linked (the stringers the expensive-request warnings log through)
for _m in ["--txn", "--apply"]:
    EXTRA_IMPORTS[_m] += ["Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.Linked"]
# (axioms, 2026-12-28) `redactToken`'s `=` callee
EXTRA_IMPORTS["--server"] += ["Proof.encoding.hex.Link"]
# (2026-12-28) `netutil.normalizeHost`'s `strings.Trim`, `net.ParseIP`, `IP.To4` and `IP.String`
EXTRA_IMPORTS["--server"] += ["Perennial.Proof.strings.Link", "Net.Proof.net.ParseIPLinked", "Net.Proof.net.IPStringLinked"]
# The lessor reads time through the linked clock primitives.
EXTRA_IMPORTS["--server"] += ["Proof.time.ClockAtomicLinked", "Proof.time.AddMonoInterim"]
# (2026-12-28) the merged snapshot's sender: the measured pipe and the snapshot's measured shares
EXTRA_IMPORTS["--server"] += ["Proof.io.PipeExactLinked",
                              "Proof.go_etcd_io.etcd.server.v3.storage.backend.SnapshotExactLinked"]
# (S5 stage B, 2026-12-06) `math/bits.Mul64` (Perennial's, an `=` callee) and `Div64` (proved here, 2026-12-07:
# until then an interim axiom), which `ServerConfig.LeaseLocalAckWindow` takes (`notes/perennial-changes.md`)
EXTRA_IMPORTS["--server"] += ["Perennial.Proof.math.bits.Link", "Proof.math.bits.Div64Linked"]
# (S5 stage B, 2026-12-07) the peer lease handler's `ServeHTTP`'s `=` callees: Perennial's `errors.AsType`,
# `LeaseKeepAliveRequest`'s and `LeaseKeepAliveResponse`'s proved `PbCodecOk`, net/http's `Request.Context`
EXTRA_IMPORTS["--server"] += ["Perennial.Proof.errors.Link",
                              "Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveRequestCodecOkLinked",
                              "Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveResponseCodecOkLinked",
                              "Proof.net.http.ReqContextInterim"]
# (T5(b), 2026-12-05) `LeaseInternalRequest`'s and `LeaseInternalResponse`'s proved `PbCodecOk` (`TimeToLiveHTTP`'s)
EXTRA_IMPORTS["--server"] += ["Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalRequestCodecOkLinked",
                              "Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalResponseCodecOkLinked"]
# (#37 S5, 2026-12-03) `raftpb.Entry`'s proved `PbCodecOk` (the `msgAppV2` codec's `=pbEntryC_codecOk_linked`)
# (#37 S5, 2026-12-03) `raftpb.Message`'s proved `PbCodecOk` (rafthttp's codecs' `=pbMessageC_codecOk_linked`)
EXTRA_IMPORTS["--server"] += ["Proof.go_etcd_io.raft.v3.PbEntryCodecOkLinked",
                              "Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.PbMessageCodecOkLinked"]
# (alarm-noax, 2026-12-05) `etcdserverpb.AlarmMember`'s proved `PbCodecOk` (the alarm backend's put and delete's
# `=pbAlarmMemC_codecOk_linked`)
EXTRA_IMPORTS["--server"] += ["Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMemberCodecOkLinked"]
# (bootstrap restart S1, 2026-11-29) walpb's `Snapshot.GetIndex` (no callees), which
# `newestSnapshotEntry` takes (`=` callee)
EXTRA_IMPORTS["--server"] += ["Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__GetIndex"]
# (B1 bridge, 2026-12-04) the WAL Link's results at the file extension's instances, which the restart's
# callees take as terms (`=_root_.Perennial.EtcdGrove.walfs.*`: `TouchDirAll.spec` (`.dir`), `IsDirWriteable`,
# `wal.Exist`, `wal.Unsaved`), and the WAL decoder's environment (`wal_decEnvSupply`, `wal.Unsaved`'s premise)
EXTRA_IMPORTS["--server"] += ["Proof.go_etcd_io.etcd.server.v3.storage.wal.Link",
                              "Proof.go_etcd_io.etcd.server.v3.storage.wal.DecEnvSupply"]
# (B1 bridge, 2026-12-04) `openWALFromSnapshot`'s WAL callees at the server's model (`=srvWal*_linked`)
EXTRA_IMPORTS["--server"] += ["Proof.go_etcd_io.etcd.server.v3.etcdserver.OpenWalLinked",
                              "Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__GetTerm"]
# (hNS H7 N3, 2026-12-08) `removeBackendDurably`'s os callees, taken as terms (`=…os.Remove.wp_proofAbsentS`,
# `wp_proofFileSncNFmt`, `errors.IsPathErrnoNotExist.wp_proof`)
EXTRA_IMPORTS["--server"] += ["Proof.os.RemoveAbsentS", "Proof.os.RemoveN", "Proof.errors.IsPathErrnoNotExist"]
# (wal-hdl-room step 4, 2026-12-06) the reopened WAL's slot, proved (`=wal.Reopen.specSrv.law_holds`)
EXTRA_IMPORTS["--server"] += ["Proof.go_etcd_io.etcd.server.v3.etcdserver.WalReopenLawHolds"]
# (#34, 2026-12-28) `wal.Create.specSrv`, over layer 1's no-error `Create` at the server's codec (`walRaftP_nil`)
EXTRA_IMPORTS["--server"] += ["Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.LawsHs"]
# (B1, 2026-12-04) `recoverSnapshot`'s protobuf callees, proved by pb37 (`=proto.*.wp_proof_linked`)
EXTRA_IMPORTS["--server"] += ["Proof.google_golang_org.protobuf.proto.ProtoWalSnapLinked"]
# (pin e94f33b50, 2026-11-25) `storage.syncDir`'s callees, proofs passed as terms (`=`)
EXTRA_IMPORTS["--server"] += ["Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir",
                              "Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.FsyncS", "Proof.os.File__SyncS"]
# (defrag landing 2a, 2026-12-18) the backend's `syncParentDir`: the same callees, as terms (`=`)
EXTRA_IMPORTS.setdefault("--backend", []).extend(["Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir",
                              "Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.FsyncS", "Proof.os.File__SyncS"])
# (#92 landing 2a-bis, 2026-12-18) `createDefragTmpDB`'s `os.CreateTemp` (as a term, `=`) and `os.File.Name`
EXTRA_IMPORTS["--backend"].extend(["Proof.os.CreateTempLinked"])
# (#26, 2026-11-24) `WithCancel(TODO())` over Perennial's context proofs (`=_root_.Perennial.context.*`)
EXTRA_IMPORTS["--client"] += ["Perennial.Proof.context.Link", "Perennial.Proof.sync.atomic.Link"]
# (#37 IRR step 2a-ii, 2026-12-05) `proto.Unmarshal` at `InternalRaftRequest` over the instance's linked decoder
# before its final freeze (`=InternalRaftRequest.wp_PbModelUnmarshalDec`)
for _m in ["--apply", "--server"]:
    EXTRA_IMPORTS.setdefault(_m, []).append(
        "Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequestUnmarshalDecLinked")
# (#81 nc2, 2026-12-03) grpc's `NewClient`, proved (`=EtcdGrove.grpc.wp_NewClient`)
EXTRA_IMPORTS["--client"] += ["Proof.google_golang_org.grpc.NewClientLinked"]
# (#102 item 12, 2026-12-22) `Client.Close` over grpc's `ClientConn.Close`, proved, and a context's `Err()`
EXTRA_IMPORTS["--client"] += ["Proof.google_golang_org.grpc.CloseLinked", "Proof.context.Link"]
# (perennial#759, 2026-12-23) `Duration.String` (`=` callee: Perennial's linked `time.Duration.wp_String`,
# the duration's text since perennial#778)
EXTRA_IMPORTS.setdefault("--cache", []).append("Perennial.Proof.time.Link")
# (net-swap, etcd-dist D2, 2026-11-22) `net.Listen`'s proof takes the part `Net/`'s `Listen` spec, its
# proof over the net extension
for _m in ["--common", "--cluster3"]:
    EXTRA_IMPORTS.setdefault(_m, []).append("Net.Proof.net.Listen")
# (k8s 7g) the maintainers' checker's trust-boundary axioms (`=`, `notes/k8s-7g-trust.md` §1) and
# `strconv.ParseUint`'s result (`Obj.SetResourceVersion`)
EXTRA_IMPORTS["--k8setcd3"] += ["Proof.reflect.DeepEqualK8s", "Proof.maps.Keys", "Proof.maps.Clone",
                                "Proof.maps.Equal", "Proof.github_com.google.go_cmp.cmp.Diff",
                                "Proof.k8s_io.apimachinery.pkg.api.meta.SetList",
                                "Perennial.Proof.strconv.Link"]
EXTRA_IMPORTS.setdefault("--common", []).extend(["Proof.flag.Link", "Proof.go_etcd_io.etcd.client.v3.ServeFromStart",
                             "Proof.go_etcd_io.etcd.client.v3.ClientPutGet"])
EXTRA_IMPORTS.setdefault("--linkv3p", []).append(
    "Proof.github_com.mit_pdos.etcd_grove.examples.etcd.partition.WatchWritesLinked")
# the checker of Antithesis's model: the budget laws (pure, defs modules) its proofs take (`=AntCheck.State.*`)
EXTRA_IMPORTS["--antcheck"] = ["Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Within." + m
                               for m in ["Combined", "GC", "ActionCfg", "Init0"]]
# the Antithesis harness: Perennial's `sync`, `time` and `strconv` results (`=` callees)
EXTRA_IMPORTS["--antithesis"] = ["Perennial.Proof.sync.Link", "Perennial.Proof.time.Link",
                                 "Perennial.Proof.strconv.Link",
                                 # (#37 S5, 2026-12-03) `raftpb.Message`'s proved `PbCodecOk` (`=pbMessageC_codecOk_linked`)
                                 "Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.PbMessageCodecOkLinked",
                                 # (2026-11-24) raft's `RawNode` API (its `wp_apiProof`s and laws)
                                 # and its start, `proto.Clone` at the message type
                                 "Proof.go_etcd_io.raft.v3.RawNodeApiLinked",
                                 # the harness's laws (`view_update`)
                                 "Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessLaws",
                                 # (parity B2) node.drain's and node.parallel's B2 phases, the
                                 # simulation's lemmas they take and raft's `MemoryStorage` instance
                                 "Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2SyncWp",
                                 "Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2SendWp",
                                 "Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2AdvWp",
                                 "Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2ParReqWp",
                                 "Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2ParWriteWp",
                                 "Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.SendXD",
                                 "Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.QuietD",
                                 "Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.MemP",
                                 "Proof.go_etcd_io.raft.v3.MemstorageInstance"]
EXTRA_IMPORTS["--authkv"] += ["Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.ClientOn",
                              "Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.WorkCallsLinked",
                              # (#81, 2026-12-03) `metadata.AppendToOutgoingContext`'s proof: `strings.ToLower`'s
                              # trust-boundary spec, Perennial's `context.WithValue` and `sync/atomic` (`=` callees)
                              "Proof.strings.ToLower", "Perennial.Proof.context.Results",
                              "Perennial.Proof.sync.atomic.Link"]
# The generated `kVClient.Put` takes that its two message models are protobuf's codec (K-a2)
EXTRA_IMPORTS.setdefault("--client", []).append("Proof.go_etcd_io.etcd.client.v3.MsgCodecLinked")
# (#81, freeze at birth, 2026-12-05) `cloneCompare`'s proof over `proto.ClonePb` and `Compare`'s proved
# `PbCodecOk` (`=pbCmpC_codecOk_linked`), in every mode that links it
for _m in ("--client", "--k8s", "--k8s-etcd3", "--authkv", "--leasing", "--concurrency", "--recipes",
           "--linkvtxn"):
    EXTRA_IMPORTS.setdefault(_m, []).append("Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompareCodecOkLinked")
# (#101 item 7, 2026-12-21) `GetStreamToGetResponse`'s proof over `RangeResponse`'s proved `PbMergeOk`
# (`=pbRangeRespC_mergeOk_linked`)
EXTRA_IMPORTS.setdefault("--client", []).append(
    "Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponseCodecOkLinked")
# The modes whose specs are stated over the clients' model of etcd (the class `EtcdModel`,
# `cache/v3/EtcdModel.lean`, the vertical slice's unit V1): their sections take it as a variable.
EM_MODES = {"--cache", "--concurrency", "--leasing", "--recipes", "--v3lock", "--v3election"}
if sys.argv[1:2] in (["--walfs"], ["--durable"], ["--wal-tester"]):
    # etcd's WAL over the per-byte Linux file extension: the callees read off the proofs' binders,
    # the results generic in the model parameters (`etc/link_walfs.py`); `--check` compares
    sys.dont_write_bytecode = True  # no etc/__pycache__
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import link_walfs  # noqa: E402
    import proof_roots  # noqa: E402  (Perennial's checkout as Lake resolves it)
    link_walfs.main(os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")),
                    proof_roots.PERENNIAL, sys.argv[0], check="--check" in sys.argv[2:],
                    cfg={"--durable": link_walfs.DURABLE, "--wal-tester": link_walfs.TESTER}.get(sys.argv[1]))
    sys.exit(0)
if sys.argv[1:2] in (["--kvraft"], ["--kvraft-udp"], ["--kvsimple"]):
    # kvraft's Link (the part KvRaft/): the callees read off the proofs' binders, the generic proofs
    # linked at the store's model parameters (`etc/link_kvraft.py`); `--check` compares
    sys.dont_write_bytecode = True  # no etc/__pycache__
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import link_kvraft  # noqa: E402
    import proof_roots  # noqa: E402
    link_kvraft.main(os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")),
                    proof_roots.PERENNIAL, sys.argv[0], check="--check" in sys.argv[2:],
                    udp=sys.argv[1] == "--kvraft-udp", simple=sys.argv[1] == "--kvsimple")
    sys.exit(0)
if sys.argv[1:2] in (["--hraft"], ["--hraft-snapstore"]):
    # hashicorp/raft's two Links (the part Hraft/, notes/dsv-hraft.md): dsverify-lab's generator,
    # ported (`etc/hraft-link.py`), which prints the one asked for
    import subprocess  # noqa: E402
    _here = os.path.dirname(os.path.abspath(__file__))
    sys.exit(subprocess.call([sys.executable, os.path.join(_here, "hraft-link.py"), "--stdout",
                              "raft" if sys.argv[1] == "--hraft" else "raft/examples/snapstore"]))
if sys.argv[1:2] == ["--hraftnet"]:
    # hraft's driver's Link (examples/hraftnet, rpctransport, service; notes/dsv-hraft.md, S5g): its
    # proofs' callees resolved through their namespaces and opens (`etc/hraftnet-link.py`)
    import subprocess  # noqa: E402
    _here = os.path.dirname(os.path.abspath(__file__))
    sys.exit(subprocess.call([sys.executable, os.path.join(_here, "hraftnet-link.py")]))
if sys.argv[1:2] == ["--hraft-ant"]:
    # (#68 H2) the traced hraft deployment's Link (examples/antithesis, tracer, collector; the checker's
    # is --hraft-check): resolved as the driver's (`etc/hraft-ant-link.py`)
    import subprocess  # noqa: E402
    _here = os.path.dirname(os.path.abspath(__file__))
    sys.exit(subprocess.call([sys.executable, os.path.join(_here, "hraft-ant-link.py")]))
if sys.argv[1:2] == ["--bbolt"]:
    # bbolt's Link: the callees read off the proofs' binders (`etc/link_bbolt.py`)
    sys.dont_write_bytecode = True  # no etc/__pycache__
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import link_bbolt  # noqa: E402
    import proof_roots  # noqa: E402  (Perennial's checkout as Lake resolves it)
    link_bbolt.main(os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")),
                    proof_roots.PERENNIAL, sys.argv[0], results_file="--results" in sys.argv[2:])
    sys.exit(0)
# mvcc's full tester (examples/mvccfull, F1 Draft, 2026-11-09; its other tables below)
LEAN_FIRST["--mvccfull"] = ("link-lean-first-mvccfull.txt",
                            "github_com.mit_pdos.etcd_grove.examples.mvccfull",
                            "github_com.mit_pdos.etcd_grove.examples.mvccfull.Assumptions",
                            "mvcc's full tester's proofs (`examples/mvccfull`)", ["", "Net"])
# Kubernetes' conditional authorization (KEP-5681: k8s.io/apiserver's pkg/authorization/{authorizer,
# union}) and its driver (examples/k8s/authz, 2026-11-19): the three packages' specs, the trust
# boundary of the opaque callees (axioms), Perennial's results as `=` terms
LEAN_FIRST["--k8s-authz"] = ("link-lean-first-k8s-authz.txt",
                             "k8s_io.apiserver.pkg.authorization.authorizer "
                             "k8s_io.apiserver.pkg.authorization.union "
                             "github_com.mit_pdos.etcd_grove.examples.k8s.authz",
                             "github_com.mit_pdos.etcd_grove.examples.k8s.authz.Assumptions",
                             "Kubernetes' conditional authorization's proofs (KEP-5681: `k8s.io/apiserver`'s "
                             "`pkg/authorization/{authorizer,union}`) and its driver's (`examples/k8s/authz`)",
                             [""])
NAMESPACED["--k8s-authz"] = "k8s_authz"
EXTRA_IMPORTS["--otel"] = ["GeneratedProof.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc"]
EXTRA_IMPORTS["--k8s-authz"] = ["Perennial.Proof.errors.Link", "Perennial.Proof.context.Link",
                                "Perennial.Proof.strings.Link", "Perennial.Proof.fmt.Link",
                                "Perennial.Proof.slices.Link"]
# Go's `flag` package (real start-up, 2026-12-24), with what its proofs need of `slices` and `strconv`
# that Perennial does not have: `slices.SortFunc` over a comparison right only on the slice's elements,
# `strconv.ParseUint` in base 0
LEAN_FIRST["--flag"] = ("link-lean-first-flag.txt", "_root_.Perennial.flag", "_root_.Perennial.flag.Assumptions",
                        "The proofs of Go's `flag` package", [""])
NAMESPACED["--flag"] = "flag"
EXTRA_IMPORTS["--flag"] = ["Perennial.Proof.strings.Link", "Perennial.Proof.math.bits.Link",
                           "Perennial.Proof.slices.Link", "Perennial.Proof.time.Link"]
# etcd's `pkg/v3/flags` (real start-up, 2026-12-24), over `--flag`'s results and zap's logger
LEAN_FIRST["--flags"] = ("link-lean-first-flags.txt", "go_etcd_io.etcd.pkg.v3.flags", "go_etcd_io.etcd.pkg.v3.flags.Assumptions",
                         "The proofs of etcd's flag values (`pkg/v3/flags`)", [""])
NAMESPACED["--flags"] = "flags"
EXTRA_IMPORTS["--flags"] = ["Perennial.Proof.strings.Link", "Perennial.Proof.sort.Link", "Proof.flag.Link", "Proof.os.EnvironLinked",
                            "Proof.go_etcd_io.etcd.client.pkg.v3.types.NewURLsLinked", "Proof.net.url.Results"]
# (2026-12-24, the etcd program's startup) `client/pkg/v3/transport`'s listeners over the net extension
# (`Proof/net/ListenerOk.lean`)
LEAN_FIRST["--transport"] = ("link-lean-first-transport.txt", "go_etcd_io.etcd.client.pkg.v3.transport",
                             "go_etcd_io.etcd.client.pkg.v3.transport.Assumptions",
                             "The proofs of the listeners of etcd's `client/pkg/v3/transport`", [""])
NAMESPACED["--transport"] = "transport"
EXTS["--transport"] = "[HasExt Net.netExt]"
PKG_ASMS["--transport"] = "[π : Net.NetProtoGS]"
EXTRA_IMPORTS["--transport"] = ["Net.Proof.net.Listen", "Net.Proof.net.ListenConfig__Listen", "Net.Proof.net.TCPConn__SetKeepAlive",
                                "Net.Proof.net.TCPConn__SetKeepAlivePeriod", "Perennial.Proof.time.Link",
                                "Proof.fmt.ErrorfWraps", "Proof.net.ListenerTcpLinked", "Proof.net.ListenErrLinked", "Proof.time.NowLoc"]
# (2026-12-24, the etcd program's startup) `github.com/soheilhy/cmux` over the net extension
LEAN_FIRST["--cmux"] = ("link-lean-first-cmux.txt", "github_com.soheilhy.cmux",
                        "github_com.soheilhy.cmux.Assumptions",
                        "The proofs of `github.com/soheilhy/cmux` (the port multiplexer of etcd's server)", [""])
NAMESPACED["--cmux"] = "cmux_links"
EXTS["--cmux"] = "[HasExt Net.netExt]"
PKG_ASMS["--cmux"] = "[π : Net.NetProtoGS]"
EXTRA_IMPORTS["--cmux"] = ["Perennial.Proof.bytes.Link", "Perennial.Proof.sync.Link", "Perennial.Proof.strings.Link"]
# (real start-up, 2026-12-24) the grpc gateway's compiled patterns, which the generated `gw` packages'
# initializers build
LEAN_FIRST["--gateway"] = ("link-lean-first-gateway.txt", "github_com.grpc_ecosystem.grpc_gateway.v2.runtime",
                           "github_com.grpc_ecosystem.grpc_gateway.v2.runtime.Assumptions",
                           "The grpc gateway's pattern compiler's proofs (`runtime`)", [""])
NAMESPACED["--gateway"] = "gatewayrt"
# (real start-up P9, P10, 2026-12-25) the in-process client and the lock and election services' registrations
LEAN_FIRST["--v3client"] = ("link-lean-first-v3client.txt",
                            "go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver.api.v3election "
                            "go_etcd_io.etcd.server.v3.etcdserver.api.v3lock go_etcd_io.etcd.server.v3.etcdserver "
                            "go_etcd_io.etcd.server.v3.proxy.grpcproxy",
                            "go_etcd_io.etcd.server.v3.etcdserver.api.v3client.Assumptions",
                            "The proofs of etcd's in-process client (`api/v3client`) and of the lock and election "
                            "services' registrations", [""])
NAMESPACED["--v3client"] = "v3client"
EXTS["--v3client"] = EXTS["--v3rpc"]
# (real start-up, 2026-12-24) what the initializer of protobuf's `reflect/protoregistry` calls
LEAN_FIRST["--pberrors"] = ("link-lean-first-pberrors.txt", "google_golang_org.protobuf.internal.errors",
                            "google_golang_org.protobuf.internal.errors.Assumptions",
                            "The proofs of protobuf's `internal/errors` (`New` and `format`)", [""])
NAMESPACED["--pberrors"] = "pberrors_links"
mode =LEAN_FIRST.get(sys.argv[1]) if len(sys.argv) > 1 else None
if mode is None:
    sys.exit(f"usage: etc/gen-link.py MODE [--skip-unproved] (modes: {' '.join(LEAN_FIRST)} {' '.join(PART_ALIASES)})")
if ALIAS:
    _base, _list, _part, _what = PART_ALIASES[ALIAS]
    sys.dont_write_bytecode = True  # no etc/__pycache__
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import importlib.util  # noqa: E402
    _spec = importlib.util.spec_from_file_location(
        "copy_part", os.path.join(os.path.dirname(os.path.abspath(__file__)), "copy-part.py"))
    _cp = importlib.util.module_from_spec(_spec)
    _spec.loader.exec_module(_cp)
    mode = (_list, _cp.rename(mode[1]), _cp.rename(mode[2]), _what, ["", _part])
    _top = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
    EXTRA_IMPORTS[sys.argv[1]] = [
        f"{_part}.{_cp.rename(m)}" if os.path.exists(os.path.join(_top, _part, *_cp.rename(m).split(".")) + ".lean")
        else m for m in EXTRA_IMPORTS.get(sys.argv[1], [])]
# The modes whose results rest on porcupine's `checkSingle`, which shares the model's state values
# in non-atomic invariants (`Shared.lean`) of iris-lean's camera `NaInvG GF`, not yet in
# Perennial's `allG`: their sections assume the instance (`notes/STATUS.md`, "Porcupine").
NA_MODES = {"--porcupine", "--porcupine-dag", "--lintest", "--perclient", "--lintest-counter", "--lintest-logkv", "--lintest-logkvcompact", "--lintest-logkvsnap", "--lintest-logkvrw", "--lintest-logkvappend", "--linkv3p",
            "--linkvtxn", "--linkvtxn-main", "--kvwitness", "--k8setcd3", "--etcdapi"}
# The modes whose store's storage model is a `def` made a local instance of the Link (kvreconf's
# `kvrStorageModel`, `KvrStorage.lean`): its specs are stated at it, and raft's results over any
# `[StorageModel GF]` are instantiated there.
LOCAL_INSTANCES = {}
# The modes whose blocked results take only the pending hypotheses they reach (k8s 7e-2,
# 2026-11-10: the etcd3 store's list path pends specs the compactor, linked into a closed
# result, does not reach); the others take every pending hypothesis
# (#34, 2026-12-28) the server's: `bootstrap`'s first start reaches neither the restart path's
# pending specs nor its torn-tail law
PER_FN_PENDING = {"--k8s-etcd3", "--antithesis", "--server"}
# (2026-11-26, the Antithesis harness, parity B1) the specs over the harness's storage registry
# (`[AntStor GF]`, `AntStorage.lean`) take it as a binder, beside the storage model; a result whose
# proof holds only at the registry's model (`attribute [local instance] antStorageModelNC`:
# `node.start`, over `NewRawNode`'s restart at that model), and every result linking one, is stated
# at that model (`letI : StorageModel GF := antStorageModelNC`), as `RunCluster`'s hypotheses take
# it (a caller taking such a hypothesis passes `=(fun [AntHarness.AntStor GF] => letI : … ; <result>)`);
# a pending spec over the registry is a hypothesis at every storage model and registry
ANT_STOR = "[AntStor GF]"
ANT_STOR_BINDER = "[AntHarness.AntStor GF]"
ANT_NC = "AntHarness.antStorageModelNC"
# The modes whose `@` callees with no Link of their own package are looked up in every imported Link
# (k8s 7e-4: the driver's `storage`/`labels`/`fields` callees, linked in the k8s etcd3 store's Link)
EXT_ANY_LINK = {"--k8setcd3"}
# The trusted assumptions a mode's linked proofs need beyond its package's, first (none since
# 2026-11-24: minibolt's were the layouts of `os.file` and `os.fileStat`, `os.file.FieldAssumptions`,
# which the Go-model overlays (S5) made translated).
PRE_VARS: dict = {}
# The section variables a mode's specs take besides the usual ones, last
EXTRA_VARS = {# (Q1 (c), 2026-11-05) `etcd3`'s package fact is the compactor registry, at its name
              "--k8s-etcd3": "variable [reg : EtcdGrove.k8s.CompactorRegistry]\n",
              "--k8setcd3": "variable [reg : EtcdGrove.k8s.CompactorRegistry]\n"}
# mvcc's full tester (examples/mvccfull, F1 Draft, 2026-11-09): its functions over mvcc's API
# (`=mvcc.api.*` callees, from mvcc's `ApiResults`), the lessor's (as the server's Link links them)
# and the backend's (`@`); the lessor's specs take the server's assumptions (`lessorApplyOk`,
# `etcdserver/SnapRO.lean`), a section variable (its `LEAN_FIRST` entry above); the lessor's
# `Leases` (`sort.Sort` for any `Less`, `=EtcdGrove.sort.«Sort».wp_anyLess`) and `time.Sleep`.
# (Until 2026-11-25 as mvcc's randomized tester's, examples/mvccrand, retired: #49.)
NAMESPACED["--mvccfull"] = "mvccfull"
EXTRA_IMPORTS["--mvccfull"] = ["Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults",
                               "Perennial.Proof.sort.Link", "Perennial.Proof.time.Link",
                               "Proof.sort.SortAnyLessLinked",
                               # (F1 Prove, 2026-11-10) `Compact`'s channel made (`compactChan.law`)
                               "Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiCompactChanResults",
                               # (P3, 2026-11-24) `absent`'s `errors.Is` (an `=` callee)
                               "Proof.errors.IsPathErrnoNotExist",
                               # (S5 stage A, 2026-12-06) as `--server`'s
                               "Proof.time.ClockAtomicLinked", "Proof.time.AddMonoInterim"]
EXTRA_VARS["--mvccfull"] = ("variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]\n"
                            "variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]\n")
# (prom-registry, route (b), 2026-11-22) prometheus's `Register` is proved over the real registry's
# `(*Registry).Register` (`=` callee of v3rpc's `prometheus_Register`)
EXTRA_IMPORTS.setdefault("--v3rpc", []).append(
    "Proof.github_com.prometheus.client_golang.prometheus.Registry__Register")
# (2026-12-28) the log interceptor's codecs (`proto.Size`), stringers and address
EXTRA_IMPORTS["--v3rpc"] += ["Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequestCodecOkLinked", "Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponseCodecOkLinked", "Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestCodecOkLinked", "Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked", "Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeRequestCodecOkLinked", "Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeResponseCodecOkLinked", "Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestCodecOkLinked", "Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseCodecOkLinked",
                              "Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.Linked", "Net.Proof.net.TCPAddr__String"]
# The section variables a mode's specs take at `HasLC.hasLC` only (the sections after the first,
# whose heap is at `HasLC.hasLC`). (k8s etcd3's, the premise `ContextReadErrs`, are gone: a theorem
# since ctx-leaf-fix, 2026-11-25.)
LC_EXTRA_VARS = {}
em = ((PRE_VARS.get(sys.argv[1], ""))
      + ("variable [EM : EtcdModel GF]\n" if sys.argv[1] in EM_MODES else "")
      + ("variable [NaInvG GF]\n" if sys.argv[1] in NA_MODES else "")
      + EXTRA_VARS.get(sys.argv[1], "")
      + "".join(f"\nattribute [local instance] {i}\n"
                for i in LOCAL_INSTANCES.get(sys.argv[1], [])))
# The storage registries a store's specs take (kvwitness's `KVStor`; kvreconf's `KvrStor` until 2026-11-24): passed on; a
# spec taking one is stated at the store's storage model, not at any `[StorageModel GF]`.
STOR_REGS = ["[KVStor GF]"]
# a registry as a pending hypothesis's binder, named in full (the Link opens the package's Go
# namespace, not the store's proof namespace)
STOR_QUAL = {}
cache = mode is not None
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.normpath(os.path.join(here, ".."))

# function name -> the module path below Spec/ and Proof/ (`go_etcd_io.raft.v3.tracker.NewInflights`)
# (a bare `<fn>` shared by two packages, as `Error` of `rpctypes` and `status`, is
# ambiguous: such a function is named `<last component of pkg>_<fn>` only; and if two packages
# share their last component too, as `cache/v3` and `client/v3` for `New`,
# `<last two components>_<fn>`)
# (`prefix`: the module root of a spec outside `Spec/`, a part's; none now)
where, prefix, ambiguous = {}, {}, set()
# every package's spec of a bare `<fn>` (module path, root prefix): an ambiguous bare name in a
# mode's list is the one of the mode's own packages (below)
candidates = {}
for mroot in (mode[4] if cache else [""]):
    spec_dir = os.path.join(root, mroot, "Spec")
    for dp, _, fs in os.walk(spec_dir):
        for f in fs:
            if f.endswith(".lean"):
                rel = os.path.relpath(os.path.join(dp, f), spec_dir)[:-len(".lean")]
                *pkg, stem = rel.split(os.sep)
                candidates.setdefault(stem, []).append(
                    (".".join(pkg + [stem]), mroot + "." if mroot else ""))
                qual = pkg[-1] + "_" + stem
                if qual in where and where[qual] == ".".join(pkg + [stem]) and prefix[qual] == "":
                    # the same Go function in a later root (a part's, as the server's
                    # `EtcdDeps` was, etcd's raft v3.7 under the verified raft's Go path): the
                    # later root's spec is the one this mode links
                    prefix[qual] = prefix[stem] = mroot + "."
                    continue
                if qual in where and where[qual] != ".".join(pkg + [stem]):
                    # two packages with the same last component (`cache/v3` and `client/v3`
                    # both have a `New`): each is named `<last two components>_<fn>`
                    # (`cache_v3_New`, `client_v3_New`), and `<last component>_<fn>` by neither
                    other = where[qual].split(".")
                    for opkg, ostem, oprefix in ((other[:-1], other[-1], prefix[qual]),
                                                 (pkg, stem, mroot + "." if mroot else "")):
                        q2 = opkg[-2] + "_" + opkg[-1] + "_" + ostem
                        where[q2], prefix[q2] = ".".join(opkg + [ostem]), oprefix
                        # (otel's two `internal/x`, 2026-12-24) and `<last three components>_<fn>`, for
                        # packages that share two
                        q3 = "_".join(opkg[-3:]) + "_" + ostem
                        where[q3], prefix[q3] = where[q2], oprefix
                    ambiguous.add(qual)
                    ambiguous.add(stem)
                    continue
                assert qual not in where, f"two specs for {qual}"
                where[qual] = ".".join(pkg + [stem])
                prefix[qual] = mroot + "." if mroot else ""
                if stem in where:
                    ambiguous.add(stem)
                where[stem], prefix[stem] = where[qual], prefix[qual]
for name in ambiguous:
    del where[name]
# An ambiguous bare `<fn>` in a mode's list (the apply package's `Apply`, which linkvtxn's `Apply`
# shares) is the function of the mode's own packages (`LEAN_FIRST`'s opens) if exactly one
# candidate is in one of them: the qualified names stay the only ones elsewhere.
own_pkgs = {p.removeprefix("_root_.Perennial.") for p in (mode[1] if cache else "").split()}
for name in ambiguous:
    own = [c for c in candidates.get(name, [])
           if ".".join(c[0].split(".")[:-1]) in own_pkgs]
    if len({c[0] for c in own}) == 1:
        where[name], prefix[name] = own[-1]


def spec_file(fn):
    return os.path.join(root, prefix[fn].rstrip("."), "Spec", *where[fn].split(".")) + ".lean"


# (#37 S4.3 batch E, 2026-12-03) mutually recursive functions: one proof module per recursive group
# (`etc/recursive-groups.txt`, `etc/recursive_groups.py`): a member's `wp_proof` is in its group's
# proof module, the proof module of the group's first member
sys.path.insert(0, here)
import recursive_groups  # noqa: E402
_group_of = recursive_groups.proof_module_of()


def proof_module(fn):
    # (#102 item 8, 2026-12-22) `<fn>+<S>` whose spec has a file of its own but whose `wp_proof<S>` is in
    # `<fn>`'s proof file (`kv.Get`'s `specO`, `Spec/.../kv__GetO.lean`, proved in `Proof/.../kv__Get.lean`)
    base = fn.partition("+")[0]
    if base != fn and where[fn] == where.get(base, "") + sfx(fn):
        own = f"{prefix[fn]}Proof.{where[fn]}"
        if not os.path.exists(os.path.join(root, *own.split(".")) + ".lean"):
            return f"{prefix[base]}Proof.{where[base]}"
    return _group_of.get(f"{prefix[fn]}Spec.{where[fn]}", f"{prefix[fn]}Proof.{where[fn]}")


def proof_path(fn):
    """The proof file of `fn` (its group's, for a member of a recursive group)."""
    return os.path.join(root, *proof_module(fn).split(".")) + ".lean"

fns, callees, external, pending = [], {}, set(), set()
# (2026-11-24, the Antithesis harness) a pending law: a line `?(<name> : <type>)` declares a hypothesis
# (a statement not proved yet, not a function's spec) of every result whose `=` callees name it
pending_laws = {}


def split_callees(cs):
    """The callees of a line: whitespace-separated, except inside parentheses (an `=(<term>)`
    callee is a term applied to arguments)."""
    out, cur, depth = [], "", 0
    for ch in cs:
        if ch.isspace() and depth == 0:
            if cur:
                out.append(cur)
            cur = ""
            continue
        depth += (ch == "(") - (ch == ")")
        cur += ch
    if cur:
        out.append(cur)
    return out
# the mode's functions and their callees (`etc/link-lean-first-<mode>.txt`)
with open(os.path.join(here, mode[0])) as f:
    for line in f:
        line = line.split("#")[0].strip()
        if not line:
            continue
        if line.startswith("?("):
            pending_laws[line[2:].partition(":")[0].strip()] = line[1:]
            continue
        fn, _, cs = line.partition(":")
        fn = fn.strip()
        if fn not in callees:
            fns.append(fn)
        if cs.strip() == "@":
            # linked in its own package's `Link.lean` (the btree): imported, not emitted
            external.add(fn)
            cs = ""
        elif cs.strip().startswith("@ "):
            # (k8s 7e-4, 2026-11-10) `@ <pending>...`: linked in its own package's `Link.lean` as a
            # result of its `links_pending` section, which takes those pending functions' specs as
            # hypotheses (k8s etcd3's `store.wp_GetList`, over `Client.GetAt`/`Client.List`): here
            # those functions are pending too (`?`), and the result is applied to their hypotheses
            external.add(fn)
            cs = cs.strip()[1:]
        if cs.strip() == "?":
            # specified, not proved yet (a later unit's): a hypothesis of the results that
            # reach it (`section links_pending`)
            pending.add(fn)
            cs = ""
        callees[fn] = split_callees(cs)
fns.sort()


def sfx(fn):
    """The second spec's suffix of `<fn>+<S>` (`Run`), `""` for a plain function."""
    return fn.partition("+")[2]


# `<fn>+<S>`: a second spec and proof of `<fn>`, in the same files, or in files of their own
# named `<fn><S>` (mvccfull's `pick+W`, `Spec/.../pickW.lean`: `pick.specW`, `pick.wp_proofW`)
for fn in list(fns) + [c for cs in callees.values() for c in cs]:
    base = fn.partition("+")[0]
    if sfx(fn) and base + sfx(fn) in where:
        where[fn], prefix[fn] = where[base + sfx(fn)], prefix[base + sfx(fn)]
    elif sfx(fn) and base in where:
        where[fn], prefix[fn] = where[base], prefix[base]

# `--skip-unproved`: leave out the functions with no proof file yet, and those reaching one
skipped = set()
if cache and "--skip-unproved" in sys.argv[2:]:
    def proved(fn):
        return fn in where and os.path.exists(proof_path(fn))
    skipped = {fn for fn in fns if not proved(fn)}
    changed = True
    while changed:
        changed = False
        for fn in fns:
            if fn not in skipped and any(c in skipped for c in callees[fn]):
                skipped.add(fn)
                changed = True
    fns = [fn for fn in fns if fn not in skipped]

spec = {}
in_eg = {}  # whether the spec is declared below `EtcdGrove` (`durable`'s are only below `Perennial`)
for fn in fns:
    src = open(spec_file(fn)).read()
    m = re.search(r"^abbrev ([\w.«»']+)\.spec\b", src, re.M)
    if m is None and sfx(fn):
        # a second spec in a file of its own (`<fn><S>.lean`), with no plain `spec` beside it
        m = re.search(r"^abbrev ([\w.«»']+)\.spec" + re.escape(sfx(fn)) + r"\b", src, re.M)
    # the namespaces below `EtcdGrove` the spec is declared in (`btree` for the btree's)
    nss = re.findall(r"^namespace (\S+)", src, re.M)
    inner = nss[nss.index("EtcdGrove") + 1:] if "EtcdGrove" in nss else []
    if "EtcdGrove" not in nss and "Perennial" in nss:
        # (#37 stage S3d) a spec declared below `Perennial` in a namespace of its own (`Net/`'s
        # `models_lab.pbcodec`): named with that namespace
        inner = nss[nss.index("Perennial") + 1:]
    spec[fn] = ".".join(inner + [m.group(1)])
    in_eg[fn] = "EtcdGrove" in nss

# The specs stated at `HeapGS HasLC.hasLC GF` (the ghost state holds an invariant), and the
# functions whose proof proves a spec stated at any `HasLC` only at `HasLC.hasLC` (PR #46's
# `makeEntries`, whose callees' specs are stated there): their results are stated there too.
def proved_at_haslc(fn):
    if fn in pending or fn in external or "+" in fn:
        return False
    pf = proof_path(fn)
    return os.path.exists(pf) and "[hG : HeapGS HasLC.hasLC GF]" in open(pf).read()


haslc = {fn for fn in fns
         if "HeapGS HasLC.hasLC" in open(spec_file(fn)).read() or proved_at_haslc(fn)}


# (#100, 2026-12-19) an external (`@`) callee whose Link states its result at `HasLC.hasLC` (in its
# `links_hasLC` section, as clientv3's `Cmp.Clone`): the functions linked over it are stated there too
def external_at_haslc(fn):
    parts = where[fn].split(".")[:-1]
    pre = prefix[fn]
    while parts and not os.path.exists(os.path.join(root, pre.rstrip("."), "Proof", *parts, "Link.lean")):
        parts = parts[:-1]
    lk = os.path.join(root, pre.rstrip("."), "Proof", *parts, "Link.lean")
    if not parts or not os.path.exists(lk):
        return False
    src = open(lk).read()
    i = src.find("section links_hasLC")
    sp = spec[fn].split(".")
    wp = ".".join(sp[:-1] + ["wp_" + sp[-1].strip("«»")])
    return i >= 0 and re.search(r"^theorem (\S+\.)?" + re.escape(wp) + r" :", src[i:], re.M) is not None


haslc |= {c for fn in fns for c in callees[fn] if c in external and external_at_haslc(c)}
# and the functions linked over such a result (their specs, at any `HasLC`, at `HasLC.hasLC`)
_grow = True
while _grow:
    _grow = False
    for fn in fns:
        if fn not in haslc and any(c in haslc for c in callees[fn]):
            haslc.add(fn)
            _grow = True


nsd = NAMESPACED.get(sys.argv[1])


def result(fn):
    """`a.b.M` ↦ `a.b.wp_M`, `F` ↦ `wp_F` (in a namespaced mode: relative to its namespace, a
    clientv3 function's with the prefix `v3.`)."""
    parts = spec[fn].split(".")
    last = parts[-1].strip("«»")
    if nsd:
        if parts[0] == nsd:
            parts = parts[1:]
        elif where[fn].split(".")[:-1] == ["go_etcd_io", "etcd", "client", "v3"]:
            parts = ["v3"] + parts
    return ".".join(parts[:-1] + [f"wp_{last}{sfx(fn)}"])


# functions whose `wp_proof` proves more than `<F>.spec`: the suffix of the theorem that gives `<F>.spec`
# (`grpc.Server.Serve.wp_proof` is an axiom over `specStop`)
WEAKER_PROOF = {"grpc_Server__Serve": "Spec"}


def specref(fn):
    """The spec's name as the Link refers to it: in a namespaced mode, below `EtcdGrove` (or, for a
    spec declared only below `Perennial`, from the root)."""
    if not nsd:
        return spec[fn]
    return f"EtcdGrove.{spec[fn]}" if in_eg[fn] else f"_root_.Perennial.{spec[fn]}"


def external_link(fn):
    """The `Link` module that links the external callee `fn`: its package's, or the nearest
    enclosing package's that has one (raft's `Link.lean` links `raftpb`'s functions too), in the
    module root of its spec (a part's, `RaftWitness/`)."""
    parts = where[fn].split(".")[:-1]
    pre = prefix[fn]
    while parts:
        if os.path.exists(os.path.join(root, pre.rstrip("."), "Proof", *parts, "Link.lean")):
            return pre + "Proof." + ".".join(parts + ["Link"])
        parts = parts[:-1]
    return pre + "Proof." + ".".join(where[fn].split(".")[:-1] + ["Link"])

# **Reuse**: the callees whose result a Link this one imports already defines (same full name):
# imported from there (`reused`: fn -> the Link's module), not emitted.
reused = {}
if cache:
    def link_file(mod):
        return os.path.join(root, *mod.split(".")) + ".lean"

    def link_namespace(src):
        nss = re.findall(r"^namespace (\S+)", src, re.M)
        inner = nss[nss.index("EtcdGrove") + 1:] if "EtcdGrove" in nss else []
        return ".".join(["EtcdGrove"] + inner)

    todo = sorted({external_link(fn) for fn in external}
                  | set(REUSES.get(sys.argv[1], [])))
    links, seen_links = [], set()
    while todo:
        mod = todo.pop(0)
        if mod in seen_links or not os.path.exists(link_file(mod)):
            continue
        seen_links.add(mod)
        src = open(link_file(mod)).read()
        links.append((mod, link_namespace(src), set(re.findall(r"^theorem (\S+)", src, re.M))))
        todo.extend(re.findall(r"^public import ((?:(?:RaftWitness|RaftTla|RaftNoAx)\.)?Proof\.\S+\.Link)$", src, re.M))
    here_ns = "EtcdGrove" + (f".{nsd}" if nsd else "")
    # an `@` callee's result named, in its Link, by the name `result` gives but in another
    # namespace than this one's (the client's `v3.clientv3.wp_New`, in `EtcdGrove.client`, called
    # from linkvtxn's): referred to with that namespace (`client.v3.clientv3.wp_New`)
    ext_ref = {}
    for fn in external:
        mod = external_link(fn)
        if not os.path.exists(link_file(mod)):
            # (k8s 7e-4, 2026-11-10) no Link of its package or above: linked in another imported
            # Link (the k8s etcd3 store's links `storage`'s, `labels`' and `fields`' functions), the
            # first that states its result in another namespace than this one's (only in the modes
            # of `EXT_ANY_LINK`: elsewhere such a callee keeps its bare name)
            for lmod, lns, lthms in (links if sys.argv[1] in EXT_ANY_LINK else []):
                lrel = lns[len("EtcdGrove."):] if lns.startswith("EtcdGrove.") else ""
                if lns != here_ns and lrel and result(fn) in lthms:
                    ext_ref[fn] = f"{lrel}.{result(fn)}"
                    break
            continue
        src = open(link_file(mod)).read()
        ns = link_namespace(src)
        rel = ns[len("EtcdGrove."):] if ns.startswith("EtcdGrove.") else ""
        if (ns != here_ns and rel and result(fn) in re.findall(r"^theorem (\S+)", src, re.M)
                and not result(fn).startswith(rel + ".")):
            ext_ref[fn] = f"{rel}.{result(fn)}"
    for fn in fns:
        if fn in external or fn in pending:
            continue
        full = f"{here_ns}.{result(fn)}"
        for mod, ns, thms in links:
            if any(f"{ns}.{t}" == full for t in thms):
                reused[fn] = mod
                break

order, seen = [], set()


def term_names(c):
    return set(re.findall(r"[\w.«»'_]+", c[1:]))


def eq_refs(c):
    """The functions of this mode whose results an `=` term names."""
    if "(" not in c:
        return []
    names = term_names(c)
    return [f for f in fns if f in spec and result(f) in names]


def visit(fn):
    if fn in seen:
        return
    seen.add(fn)
    for c in callees[fn]:
        if c.startswith("="):
            # a term naming results of this Link (`=(drainSend AntHarness.Recorder.wp_record …)`)
            for f in eq_refs(c):
                visit(f)
            continue
        visit(c)
    order.append(fn)


for fn in fns:
    visit(fn)

if cache:
    listfile, opens, assumptions, what, _ = mode
    # raft's assumptions as a section variable (`raftAsm`), in a mode whose package's are not
    # raft's: when a linked function's spec or proof takes them (since server Stage F,
    # `b1542227ac`, 2026-10-30, the files over raft's unified API declare `variable [raftAsm :
    # go_etcd_io.raft.v3.Assumptions]`: mvcc's `store.scheduleCompaction`), or an `@` callee's
    # `Link.lean` declares it (the txn and apply modes, through mvcc's results)
    RAFT_ASM = "go_etcd_io.raft.v3.Assumptions"
    RAFT_ASM_VAR = f"variable [raftAsm : {RAFT_ASM}]"

    def mentions_raft_asm(fn):
        if fn in reused or fn in external:
            link = (os.path.join(root, *reused[fn].split(".")) + ".lean" if fn in reused else
                    os.path.join(root, *external_link(fn).split(".")) + ".lean")
            return os.path.exists(link) and RAFT_ASM_VAR in open(link).read()
        files = [spec_file(fn), proof_path(fn)]
        return any(os.path.exists(f) and RAFT_ASM_VAR in open(f).read() for f in files)
    def imports_assumptions(cls, target, seen=None):
        """Whether the package assumptions `cls` include `target`'s: Goose's class has a field
        `import_<p>_Assumption : _root_.Perennial.<pkg>.Assumptions` for each imported package (the
        server's and v3rpc's reach raft's), an instance in the section."""
        seen = set() if seen is None else seen
        if cls == target:
            return True
        if cls in seen:
            return False
        seen.add(cls)
        code = os.path.join(root, "Code", *cls.split(".")[:-1]) + ".lean"
        if not os.path.exists(code):
            return False
        deps = re.findall(r"^  import_\w+_Assumption : _root_\.Perennial\.(\S+)$",
                          open(code).read(), re.M)
        return any(imports_assumptions(d, target, seen) for d in deps)
    raft_var = (RAFT_ASM_VAR + "\n" if not imports_assumptions(assumptions, RAFT_ASM)
                and any(mentions_raft_asm(fn) for fn in order) else "")
    out = [f"""/-
{what}, every proof instantiated with its
callees' results. All of them are Lean-first, listed with their callees in
`etc/{listfile}`. Generated by `etc/gen-link.py {ALIAS or sys.argv[1]}` -- do not edit by
hand.

`#print axioms` on a result is its trust base.""" + ("\n\n" + textwrap.fill(
        "Generated with `--skip-unproved`: not linked yet (no proof file, or reaching such a "
        "function): " + ", ".join(f"`{fn}`" for fn in sorted(skipped)) + ".", 96,
        break_on_hyphens=False) if skipped else "") + """
-/""", "module", ""]
    out.extend(dict.fromkeys(f"public import {proof_module(fn)}" for fn in fns
               if fn not in external and fn not in pending and fn not in reused))
    out.extend(f"public import {m}" for m in EXTRA_IMPORTS.get(sys.argv[1], []))
    out.extend(f"public import {prefix[fn]}Spec.{where[fn]}" for fn in fns if fn in pending)
    # an `@` callee whose package has no `Link.lean` of its own is linked by one of the other
    # imported Links (raft's links protobuf-go's `proto` axioms, which the store names)
    out.extend(sorted({"public import " + external_link(fn) for fn in external
                       if os.path.exists(os.path.join(root, *external_link(fn).split(".")) + ".lean")}
                      | {f"public import {mod}" for mod in reused.values()}))
    out.append(f"""
@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
""" + (f"namespace {nsd}\n" if nsd else "") + f"""
open Iris Iris.BI{(' ' + opens) if opens else ''}
""")
    out.append(f"""section links
{EXT_OPENS.get(sys.argv[1], "")}variable [GooseExts] [GooseSemantics] [GooseInterp]{(" " + EXTS[sys.argv[1]]) if sys.argv[1] in EXTS else ""}
variable [go_gctx : GoGlobalContext]
variable {{hlc : HasLC}} {{GF : BundledGFunctors}} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
{raft_var}variable [package_sem : {assumptions}]
{("variable " + PKG_ASMS[sys.argv[1]] + chr(10)) if sys.argv[1] in PKG_ASMS else ""}{em}""")
    def hyp(fn):
        return "h_" + fn.replace("+", "_")

    # the extensions the imported results need (`etc/link_exts.py`)
    sys.dont_write_bytecode = True  # no etc/__pycache__
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import link_exts  # noqa: E402
    import proof_roots  # noqa: E402

    # Compaction is linked at every loan flag for the backend constructor.
    # Keep the ordinary wp_Compaction result for callers using the default spec.
    compact = "applierV3backend__Compaction" if sys.argv[1] == "--apply" else None

    def arg(fn, c):
        if c.startswith("="):
            # a term given as is (`=http.respWrite_ok`): a boundary statement's axiom, or another
            # library's linked result, which no spec file of a mode names; `~` separates its arguments
            # (`=rnNewStorageOk_law_holds~raftpb.SnapshotMetadata.wp_GetIndex`, wal-nostorageok)
            t = f"({c[1:].replace('~', ' ')})" if "~" in c else c[1:]
            if sys.argv[1] in PER_FN_PENDING:
                # (parity B1) a result of `links_pending` the term names, applied to the pending
                # hypotheses it reaches
                for f in eq_refs(c):
                    if f in blocked and f not in pending and reach.get(f):
                        t = re.sub(r"(?<![\w.])" + re.escape(result(f)) + r"(?![\w.])",
                                   "(" + result(f) + " " + " ".join(hyp(p) for p in sorted(reach[f])) + ")", t)
            return t
        if c in pending:
            return hyp(c)
        if c in blocked:
            # a result of `links_pending`: applied to the pending hypotheses (section variables
            # are not applied automatically)
            return "(" + result(c) + " " + " ".join(
                [hyp(p) for p in sorted(reach[c])] + sorted(law_reach[c])) + ")"
        # a callee's result named like the theorem's last component (`leaseCache.wp_evalCmp`
        # calling `wp_evalCmp`; `bootstrappedRaft.wp_newRaftNode` calling `wp_newRaftNode`,
        # 2026-10-16) would resolve to the theorem itself: qualify it
        r = result(c)
        if fn == "newApplierV3Backend" and c == compact:
            return f"(fun loan => {r}At loan)"
        if c in ext_ref:
            return ext_ref[c]
        if "." in result(fn) and r == result(fn).split(".")[-1]:
            return f"EtcdGrove.{nsd}.{r}" if nsd else f"EtcdGrove.{r}"
        return r

    sm_memo = {}

    def needs_sm(fn, depth=0):
        if fn in sm_memo:
            return sm_memo[fn]
        sm_memo[fn] = False
        r = False
        for c in callees.get(fn, []):
            if depth > 50:
                break
            try:
                csrc = open(spec_file(c)).read()
            except Exception:
                continue
            # (2026-11-24, the Antithesis harness) an `@` callee whose result in its Link is at any
            # `[StorageModel GF]` (raft's `MemoryStorage` methods: their specs do not name it, their
            # proofs do), in a mode with no storage model of its own (`LOCAL_INSTANCES`)
            if (c in external and sys.argv[1] not in LOCAL_INSTANCES
                    and os.path.exists(os.path.join(root, *external_link(c).split(".")) + ".lean")
                    and re.search(r"^theorem " + re.escape(result(c)) + r" \[StorageModel GF\]",
                                  open(os.path.join(root, *external_link(c).split(".")) + ".lean").read(),
                                  re.M)):
                r = True
                break
            if (not any(r in csrc for r in STOR_REGS)
                    and ("[StorageModel GF]" in csrc or needs_sm(c, depth + 1))):
                r = True
                break
        sm_memo[fn] = r
        return r

    def emit_cache(fn):
        if sys.argv[1] == "--apply" and fn == "newApplierV3":
            # The chain needs the installed quota for LeaseGrant. Use the same
            # callees as wp_newQuotaApplierV3 with the stronger constructor.
            backend, quota, auth = callees[fn]
            new, *ops = (arg(quota, c) for c in callees[quota])
            args = (f"{arg(fn, backend)}\n"
                    f"    ({specref(quota)}.wp_proofWithQuota {new}\n"
                    f"      {' '.join(ops)})\n"
                    f"    {arg(fn, auth)}")
        else:
            args = " ".join(arg(fn, c) for c in callees[fn])
        body = f"{specref(fn)}.wp_proof{sfx(fn) or WEAKER_PROOF.get(fn, '')}" + (f" {args}" if args else "")
        # the specs with ghost state (the store's) take `[AllG GF]`
        src = open(spec_file(fn)).read()
        if fn in ant_nc:
            allg = (" [AllG GF]" if "[AllG GF]" in src and fn not in blocked else "") + " " + ANT_STOR_BINDER
            allg += "".join(" " + premise_binder(p) for p in SEM_PREMISES if p in premises[fn])
            return (f"theorem {result(fn)}{allg} :\n"
                    f"    letI : StorageModel GF := {ANT_NC}\n"
                    f"    {specref(fn)}.spec{sfx(fn)} (GF := GF) (hG := hG) := by\n"
                    f"  letI : StorageModel GF := {ANT_NC}\n"
                    f"  exact ({body} :\n      {specref(fn)}.spec{sfx(fn)} (GF := GF) (hG := hG))\n")
        allg = " [AllG GF]" if "[AllG GF]" in src and fn not in blocked else ""
        # the key-value store's specs take its storage registry
        allg += "".join(" " + r for r in STOR_REGS if r in src)
        # mvcc's index specs use the btree through the cache's interface (its assumptions), and
        # so does every result that links one of them
        allg += " [go_etcd_io.etcd.cache.v3.Assumptions]" if fn in cache_assumptions else ""
        # the client's watch specs are stated at the server's model (the watch slice's unit W-C:
        # `v3rpc.etcdModelOfServer`), under the v3rpc package's assumptions too
        allg += f" [{SRV_ASSUMPTIONS}]" if fn in srv_assumptions else ""
        # ... or, stated over any raft storage model, that (the store's transport); (raft-final,
        # 2026-10-29) also when a callee's result takes it (U8 v2's generic `MemoryStorage` specs
        # call the storage-model internals `firstIndex`, `limitSize`)
        # (2026-10-30) or when its proof is stated over one though its spec is not (kvreconf's
        # `validConf`, whose `=` callees, raft's importable `confchange` specs, take it)
        if not any(r in src for r in STOR_REGS) and (
                "[StorageModel GF]" in src or needs_sm(fn)
                or (fn not in pending and os.path.exists(proof_file(fn))
                    and "[StorageModel GF]" in open(proof_file(fn)).read()
                    and any(c.startswith("=") for c in callees[fn]))):
            allg += " [StorageModel GF]"
        # ... or over the `MemoryStorage` registry (the server's `NewServer`, 2026-10-16: its raft
        # storage is a `MemoryStorage`, `memStorageModel` under the registry's name)
        elif "[MemStorReg GF]" in src:
            allg += " [MemStorReg GF]"
        if sys.argv[1] == "--antithesis" and ANT_STOR in src:
            allg += " " + ANT_STOR_BINDER
        allg += "".join(" " + premise_binder(p) for p in SEM_PREMISES
                        if p in premises[fn] and premise_binder(p) not in em)
        extra = ""
        if sys.argv[1] == "--v3rpc" and fn == "NewMaintenanceServer":
            # Keep the sampled HashStorage contract as well as the ordinary constructor.
            args = " ".join("mvcc.api.watchableStore.HashStorage.wp_linked_answer"
                            if c == "=mvcc.api.mvccApi_watchableStore_HashStorage_wp_api"
                            else arg(fn, c) for c in callees[fn])
            extra = (f"theorem wp_NewMaintenanceServer_hash {link_exts.BINDERS['clockExt']}\n"
                     f"    [ThreadBoundLe GF (2 ^ 30)] :\n"
                     f"    {specref(fn)}.hashSpec (GF := GF) :=\n"
                     f"  {specref(fn)}.wp_proofHash {args}\n\n")
        if sys.argv[1] == "--v3rpc" and fn == "Server":
            # Register the constructor's receiver with arbitrary extra evidence.
            args = " ".join("hNewM" if c == "NewMaintenanceServer" else arg(fn, c) for c in callees[fn])
            extra = (f"theorem wp_Server_withMaintenanceOpts {link_exts.BINDERS['clockExt']}{allg}\n"
                     f"    (optOk : GoInterface → IProp GF)\n"
                     f"    (hopt : ∀ v, optOk v ⊢ ∃ k : SrvOptKind, ⌜k.unary = [] ∧ k.stream = []⌝ ∗ grpcSrvOpt v k)\n"
                     f"    (P : Loc → v3rpc.GrpcCfg GF → IProp GF)\n"
                     f"    (R : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF)\n"
                     f"    (hNewM : v3rpc.Server.constructMaintenance P R) :\n"
                     f"    v3rpc.Server.withMaintenanceOpts optOk P R :=\n"
                     f"  {specref(fn)}.wp_proof optOk hopt P R {args}\n\n"
                     f"theorem wp_Server_withMaintenance {link_exts.BINDERS['clockExt']}{allg}\n"
                     f"    (P : Loc → v3rpc.GrpcCfg GF → IProp GF)\n"
                     f"    (R : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF)\n"
                     f"    (hNewM : v3rpc.Server.constructMaintenance P R) :\n"
                     f"    v3rpc.Server.withMaintenance P R :=\n"
                     f"  wp_Server_withMaintenanceOpts _ EtcdGrove.v3rpc.srvOpt_neutral P R hNewM\n\n")
            body = f"{specref(fn)}.plain wp_NewMaintenanceServer (wp_Server_withMaintenance _ _)"
        if fn == "EtcdServer__ApplyLeasePrimary+At":
            # The linked callback is polymorphic in the installed lease row.
            return (f"theorem {result(fn)}{allg}\n"
                    f"    (recorded : Bool) (row : LeaseSpenderRow GF) (hr : recorded = false → row = spRow) :\n"
                    f"    {specref(fn)}.specAt (GF := GF) (hG := hG) recorded row :=\n"
                    f"  {body}\n")
        if fn == compact:
            # Put the explicit loan before the clock instances, as in wp_proof.
            name = result(fn)
            ref = specref(fn)
            # Wrap the argument list before the first law, preserving proof argument order.
            split = next(i for i, c in enumerate(callees[fn]) if c.startswith("="))
            calls = " ".join(arg(fn, c) for c in callees[fn][:split])
            laws = " ".join(arg(fn, c) for c in callees[fn][split:])
            extra = (f"theorem {name}At (loan : Bool) {link_exts.BINDERS['clockExt']}{allg} :\n"
                     f"    {ref}.specAt (GF := GF) (hG := hG) loan :=\n"
                     f"  {ref}.wp_proof loan {calls}\n    {laws}\n\n")
            body = f"{name}At false"
        return (f"{extra}theorem {result(fn)}{allg} :\n    {specref(fn)}.spec{sfx(fn)} (GF := GF) (hG := hG) :=\n"
                f"  {body}\n")

    # an `=` callee declared in one of the mode's extra imports under the cache's assumptions (a
    # section variable there: mvcc's `ApiResults.lean`, whose API results the txn proofs take)
    extra_srcs = [open(link_file(m)).read() for m in EXTRA_IMPORTS.get(sys.argv[1], [])
                  if os.path.exists(link_file(m))]

    def eq_needs_cache(c):
        if not c.startswith("="):
            return False
        last = c[1:].split(".")[-1]
        return any("variable [go_etcd_io.etcd.cache.v3.Assumptions]" in src
                   and re.search(r"^theorem " + re.escape(last) + r"\b", src, re.M)
                   for src in extra_srcs)

    cache_assumptions = set()
    for fn in order:
        if fn in reused:
            # a callee whose result an imported Link defines: as an `@` callee, the cache's
            # assumptions if that result takes them
            if re.search(r"^theorem " + re.escape(result(fn)) +
                         r" \[go_etcd_io\.etcd\.cache\.v3\.Assumptions\]",
                         open(link_file(reused[fn])).read(), re.M):
                cache_assumptions.add(fn)
            continue
        if fn in external:
            # an `@` callee whose result (in its own package's `Link.lean`) takes the cache's
            # assumptions (mvcc's range read and write path, through the index's btree): so does
            # every result linking it
            link = os.path.join(root, prefix[fn].rstrip("."), "Proof",
                                *where[fn].split(".")[:-1], "Link.lean")
            # the result as that Link names it: in its own namespace (the txn package's
            # `wp_Txn`, which a namespaced mode calls `txn.wp_Txn`)
            names = {result(fn), result(fn).split(".", 1)[-1]}
            if os.path.exists(link) and any(re.search(
                    r"^theorem " + re.escape(n) +
                    r" \[go_etcd_io\.etcd\.cache\.v3\.Assumptions\]", open(link).read(), re.M)
                    for n in names):
                cache_assumptions.add(fn)
            continue
        if ("variable [go_etcd_io.etcd.cache.v3.Assumptions]" in open(spec_file(fn)).read()
                or any(c in cache_assumptions or eq_needs_cache(c) for c in callees[fn])):
            cache_assumptions.add(fn)

    # the semantic premises each result takes (`SEM_PREMISES`): its proof's, or a callee's
    def proof_file(fn):
        return proof_path(fn)

    def premise_binder(p):
        return "[" + p + "]"

    def eq_premises(c):
        """The semantic premises of an `=` callee declared in one of the mode's extra imports: those
        among that module's section variables (`RnNewStorageLinked.lean`'s `os` field assumptions)."""
        if not c.startswith("="):
            return set()
        last = c[1:].split("~")[0].split(".")[-1]
        ps = set()
        for src in extra_srcs:
            if re.search(r"^theorem " + re.escape(last) + r"\b", src, re.M):
                vs = "\n".join(l for l in src.splitlines() if l.startswith("variable "))
                ps |= {p for p in SEM_PREMISES if premise_binder(p) in vs}
        return ps

    premises = {}
    for fn in order:
        ps = set()
        if fn in reused or fn in external:
            link = (link_file(reused[fn]) if fn in reused else
                    os.path.join(root, *external_link(fn).split(".")) + ".lean")
            names = {result(fn), result(fn).split(".", 1)[-1]}
            if os.path.exists(link):
                src = open(link).read()
                for n in names:
                    m = re.search(r"^theorem " + re.escape(n) + r"( \[[^:]*):", src, re.M)
                    if m:
                        ps |= {p for p in SEM_PREMISES if premise_binder(p) in m.group(1)}
        else:
            if fn not in pending and os.path.exists(proof_file(fn)):
                src = open(proof_file(fn)).read()
                vs = "\n".join(l for l in src.splitlines() if l.startswith("variable "))
                ps |= {p for p in SEM_PREMISES
                       if (premise_binder(p) in vs if p in SEM_VARIABLE_ONLY else
                           re.search(r"^theorem \S+\.wp_proof" + re.escape(sfx(fn)) + r"\s+(?:\[[^\]]*\]\s*)*"
                                     + re.escape(premise_binder(p)), src, re.M) if p in SEM_THEOREM_ONLY else
                           premise_binder(p.split(".")[-1]) in src or premise_binder(p) in src)}
            for c in callees[fn]:
                ps |= premises.get(c, set())
                ps |= eq_premises(c)
        premises[fn] = ps

    # the results whose specs take the v3rpc package's assumptions besides the mode's (the
    # client's watch specs, at the server's model), and every result linking one of them
    srv_assumptions = set()
    if assumptions != SRV_ASSUMPTIONS:
        for fn in order:
            if fn in reused or fn in external:
                continue
            if (f"variable [srv_sem : {SRV_ASSUMPTIONS}]" in open(spec_file(fn)).read()
                    or any(c in srv_assumptions for c in callees[fn])):
                srv_assumptions.add(fn)

    # the results that reach a pending function, and the pending functions themselves: emitted
    # last, with the pending specs as hypotheses
    blocked = set(pending)
    for fn in order:
        if any(c in blocked for c in callees[fn]) or any(
                c.startswith("=") and (term_names(c) & set(pending_laws)
                                       or any(f in blocked for f in eq_refs(c)))
                for c in callees[fn]):
            blocked.add(fn)
    # the pending functions each blocked result reaches (k8s 7e-2, 2026-11-10): a result takes
    # only those as hypotheses, so that adding a pending function does not change the statements of
    # the results that do not reach it (the compactor's, linked into a closed result)
    reach = {fn: {fn} for fn in pending}
    for fn in order:
        if fn in blocked and fn not in pending:
            reach[fn] = set().union(*(reach.get(c, set()) for c in callees[fn]),
                                    # (parity B1) and those of the results an `=` term names
                                    *(reach.get(f, set()) for c in callees[fn]
                                      if c.startswith("=") for f in eq_refs(c)))
    # and the pending laws (`?(h_law : …)`) it reaches
    law_reach = {fn: set() for fn in pending}
    for fn in order:
        if fn in blocked and fn not in pending:
            law_reach[fn] = set().union(*(law_reach.get(c, set()) for c in callees[fn]),
                                        *((term_names(c) & set(pending_laws)) for c in callees[fn]
                                          if c.startswith("=")),
                                        *(law_reach.get(f, set()) for c in callees[fn]
                                          if c.startswith("=") for f in eq_refs(c)))
    if sys.argv[1] not in PER_FN_PENDING:
        reach = {fn: set(pending) for fn in reach}
        law_reach = {fn: set(pending_laws) for fn in law_reach}
    # the results stated at the harness registry's storage model (`ANT_NC`): a proof stated only
    # there, and every result linking one
    ant_nc = set()
    if sys.argv[1] == "--antithesis":
        for fn in order:
            if fn in external or fn in pending or fn in reused:
                continue
            pf = proof_file(fn)
            if ((os.path.exists(pf) and "attribute [local instance] antStorageModelNC" in open(pf).read())
                    or any(c in ant_nc for c in callees[fn])):
                ant_nc.add(fn)

    generic = [fn for fn in order if fn not in haslc and fn not in external and fn not in blocked
               and fn not in reused]
    special = [fn for fn in order if fn in haslc and fn not in external and fn not in blocked
               and fn not in reused]
    assert all(c not in haslc for fn in generic for c in callees[fn]), [(fn, c) for fn in generic for c in callees[fn] if c in haslc]
    out.extend(emit_cache(fn) for fn in generic)
    out.append("end links\n")
    if special:
        out.append(f"""/-! The specs stated at `HeapGS HasLC.hasLC GF`: those using channels, `sync.Once` or
`context` (Perennial states them there: their invariants need later credits). -/
section links_hasLC
variable [GooseExts] [GooseSemantics] [GooseInterp]{(" " + EXTS[sys.argv[1]]) if sys.argv[1] in EXTS else ""}
variable [go_gctx : GoGlobalContext]
variable {{GF : BundledGFunctors}} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
{raft_var}variable [package_sem : {assumptions}]
{("variable " + PKG_ASMS[sys.argv[1]] + chr(10)) if sys.argv[1] in PKG_ASMS else ""}{em}{LC_EXTRA_VARS.get(sys.argv[1], "")}""")
        out.extend(emit_cache(fn) for fn in special)
        out.append("end links_hasLC\n")
    later = [fn for fn in order if fn in blocked and fn not in pending and fn not in external]
    if later:
        # a pending spec over the ghost state (`[AllG GF]`) takes it as a section variable; one over
        # a store's storage registry (`STOR_REGS`) is a hypothesis at every registry (`∀ [KvrStor
        # GF], …`), as the store's results are stated at any
        def pend_src(fn):
            return open(spec_file(fn)).read()
        pend_allg = any("[AllG GF]" in pend_src(fn) for fn in pending)
        hyps = ("variable [AllG GF]\n" if pend_allg else "") + "\n".join(
            [f"variable ({hyp(fn)} : "
             + "".join(f"∀ {STOR_QUAL.get(r, r)}, " for r in STOR_REGS if r in pend_src(fn))
             + (f"∀ [StorageModel GF] {ANT_STOR_BINDER}, " if sys.argv[1] == "--antithesis"
                and ANT_STOR in pend_src(fn) else "")
             + f"{specref(fn)}.spec{sfx(fn)} (GF := GF) (hG := hG))"
             for fn in sorted(pending)]
            + [f"variable {pending_laws[n]}" for n in sorted(pending_laws)])
        names = " ".join([hyp(fn) for fn in sorted(pending)] + sorted(pending_laws))
        # one `include` of every pending hypothesis for the section; in a `PER_FN_PENDING` mode,
        # each result includes the hypotheses it reaches
        per_fn = (sys.argv[1] in PER_FN_PENDING
                  and any(reach[fn] != set(pending) or law_reach[fn] != set(pending_laws)
                          for fn in later))
        include_line = "" if per_fn else f"include {names}"
        out.append(f"""/-! The results that reach a function specified but not proved yet (a later unit's):
its spec is a hypothesis (`h_<fn>`) of each of them. -/
section links_pending
variable [GooseExts] [GooseSemantics] [GooseInterp]{(" " + EXTS[sys.argv[1]]) if sys.argv[1] in EXTS else ""}
variable [go_gctx : GoGlobalContext]
variable {{GF : BundledGFunctors}} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
{raft_var}variable [package_sem : {assumptions}]
{("variable " + PKG_ASMS[sys.argv[1]] + chr(10)) if sys.argv[1] in PKG_ASMS else ""}{em}{LC_EXTRA_VARS.get(sys.argv[1], "")}{hyps}
{include_line}
""")
        out.extend((("include " + " ".join([hyp(p) for p in sorted(reach[fn])]
                                           + sorted(law_reach[fn])) + " in\n")
                    if per_fn else "") + emit_cache(fn) for fn in later)
        out.append("end links_pending\n")
    out.append((f"end {nsd}\n" if nsd else "") + "end EtcdGrove\nend Perennial")
    print(link_exts.add_ext_binders("\n".join(out), root, proof_roots.PERENNIAL))
    sys.exit(0)
