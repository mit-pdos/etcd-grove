/-
**The interim bootstrap axiom at `etcd_safe`'s deployment shape** (2026-11-25; `notes/etcd-dist-plan.md` §16.3):
`bootstrap(cfg)`'s spec at a first start of a member whose initial cluster has up to `etcd_dist.typed.maxMembers` (1000)
entries of one peer URL each, the other members' peer URLs on other machines (`Spec/.../etcdserver/bootstrapDist.lean`). It replaces the
Iris premise `bootstrapContract` (inside `etcdstart.bootPremise`) on `etcd_safe`'s line: the member boots derive
the contract from it (`etcd_dist.bootPremiseDist_of_specDist`, `dist/BootDist.lean`). **Interim: retired when #34
proves `bootstrap` at these clusters** (its restated spec, with the round tripper's contract), as
`bootstrap.specDist_of_spec` of that result. Go evidence: `examples/axiomcx/bootstrapdist`.

**Why an axiom and not a theorem.** `bootstrap`'s Go is translated with its body, and #34 proves it over its
callees' specs (`bootstrap.wp_proof`), but at `bootstrap.spec`, which is false at this shape (the ledger, B4:
`isMemberBootstrapped` sends `GET /members` to the other members through the round tripper, a right
`bootstrap.spec`'s precondition does not give, and its callee spec `isMemberBootstrapped.spec` is over the
single-process `http.HttpNet`, not the peer addresses across machines). What a proof is missing: #34's restated
spec (`bootstrap.spec` with the round-tripper contract, of which this statement is the instance at `etcd_safe`'s
shape), and `isMemberBootstrapped`'s GETs proved over S5's cross-machine net/http (the client side of
`httpProtoAtG`'s raft protocol), which does not exist yet. A Go model or trusted code would not be smaller: the
code is already translated and its first-start path proved over its callees' specs (`wp_bootstrap`, with
#34's open callee hypotheses, B1), so a model would restate
`bootstrap`'s whole first start (backend, WAL, cluster, raft's start) as new trusted code, where this axiom is
`bootstrap.spec`'s reviewed triple with the four shape premises and the one network right added.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **Interim trust boundary: `bootstrap(cfg)` at a first start of a member of `etcd_safe`'s deployment**
(`bootstrap.specDist`; interim, retired when #34 proves `bootstrap` at these clusters). It is `bootstrap.spec`
(#34's, reviewed with `bootOk`) at the clusters of up to `etcd_dist.typed.maxMembers` (1000) members of one peer URL
each, with the round tripper's contract `etcd_dist.bootRTOk` for the requests to the other members.
**The size bound** (raised from 64 to `etcd_dist.typed.maxMembers` = 1000 on 2026-11-27, the project lead's approval, rule 41;
delta review survives, `notes/axiom-review/bootstrap-dist.md`): `bootstrap.spec` itself allows up to `2 ^ 58` entries
(`bootGo.initMapOk`, `BootValues.lean`), and `etcd_dist.bootstrap.specDist_of_spec` (`dist/BootDist.lean`) derives
this statement from it without using the bound; the Go argument below names no bound on the cluster's size.

Why it is true of Go (`server/etcdserver/bootstrap.go:53-160` at the etcd pin `e94f33b50`): at a first start
(`wal.Exist` false in the fresh WAL area) `bootstrap` touches the data and member directories, makes the snapshot
directory and the snapshotter, makes the round tripper (`rafthttp.NewRoundTripper`, peer TLS empty:
`bootCfgOk`'s `tlsEmpty`; an error returned), opens the backend, and builds the cluster
(`bootstrapNewClusterNoWAL`): `VerifyBootstrap` (`advertiseMatchesCluster`: this member's one URL equals its
entry's, so `URLStringsEqual` answers `true` with no DNS, and `Sort` of a one-element slice writes nothing),
`NewClusterFromURLsMap`, then `isMemberBootstrapped`, which sends `GET <url>/members` to each other member's
peer URL (`http://a`, `a`'s HTTP protocol a raft network's `raftProto`, `bootRTOk`; no proxy) through an `http.Client` with the
bootstrap timeout: a dial refused, a timeout, a body that does not parse or a member list without this member
make it answer `false` (the boot goes on), and a list where this member has client URLs makes `bootstrap`
return an error (`member %s has already been bootstrapped`); the answer keeps `raftProto`, whose `/members` clause (#84 track A, O-2) excludes a list with a `null` element (etcd's
peer handler meets it, `NewPeerHandler_dist`). The axiom ties `γ` to this configuration only by pure premises (`γ.vs`
its ids), so that member may have been started from another configuration; the axiom needs only that the answer
keeps the clause, as etcd's does: any etcd member's `/members` is
`cluster.Members()`'s `Clone`s, never `null` (`membership/cluster.go:123-131`; scratch evidence in
`notes/axiom-review/s5-cluster-index.md`: strangers answered by a real three-member cluster boot or get "has
already been bootstrapped", no panic). Then
`bootstrapNewWAL` creates the WAL, `Finalize` sets the cluster's id and backend, and `bootstrapRaftFromCluster`
builds raft's start (one conf change per member, `json.Marshal(cl.Member(id))` as its context). Each step
either returns an error (`bootstrap` closing what it opened) or leaves what `bootOk` names at Go's id, contexts
and directory (`bootGo`), as #34's stage proofs check down to the callees still open (`bootstrap.wp_proof`).
**What the round-tripper contract carries** (the review, `notes/axiom-review/bootstrap-dist.md`): a `/members`
answer that is not etcd's (a list with a `null` element) panics `bootstrap` (a nil `*Member` in
`membership.NewClusterFromMembers`, `membership/cluster.go:101`, via `cluster_util.go:122`;
`nonissues/etcd-bootstrap-members-null-panic.md`). The axiom relies on `bootRTOk` for both routes to such an
answer: every answer at a peer address keeps `raftProto` (#84 S4, 2026-12-04: `httpProtoAtG a (raftProto (netRh γn))`,
set once per address by the start; until then the opaque `httpPeerSvc`, which only etcd's peer handler wrote), whose
`/members` clause excludes a `null` element (#84 track A, O-2), and no proxy redirects the GET (`noProxyEnv`; the
transport's `Proxy` is `http.ProxyFromEnvironment`, `client/pkg/v3/transport/transport.go:42`). `addrOk` of each
address (inside `httpProtoAtG`'s `addrProto`) makes the dialed address the one named (`canonicalAddr` of a
plain `http://d.d.d.d:p`). The Go test `examples/axiomcx/bootstrapdist` (at the pin) boots three members of this shape through `NewServer`:
the first with its peers unreachable (`isMemberBootstrapped` answers `false`, the boot succeeds), the other two
after a `GET /members` answered by the first's peer handler; one whose peer accepts and never answers (the GET
times out, the boot succeeds); and two errors, returned without a panic: a data directory that is a file, and a
peer listing this member with client URLs (`has already been bootstrapped`); and the two panics `bootRTOk`
excludes (`TestNullMemberAtPeer`: a stand-in at the peer address; `TestProxyNull`: an HTTP proxy).

**The consistent index's rows** (bootstrap restart S4-A, 2026-12-02; reviewed by etcd-grove-03, #50
7360750935). The post's index is at the pair predicate `srvCIP cl γA.reg γA.dn` (until then `srvCITriple0 cl`),
which admits a pair at raft term `0` only when the index is a boot index, with the boot ended (`bootEnded γA`)
and the protocol's names carrying the boot flag and dead count (`ApplyNames.bt`, `.dn`). Why it holds of Go:
- every load of the index in `bootstrap` runs before `SetRaftTerm` (`bootstrap.go:273`, `:491`, `:629`), at
  raft term `0`. Each reads the stored index of the backend `ci` names at the time, which is that backend's
  opened index: the boot index.
- a retired backend is closed before the swap that retires it (`recoverSnapshot`, `bootstrap.go:490`), and
  `Close` waits for the backend's run loop (`backend.go:483-488`). No commit hook of a retired backend runs
  after the swap, so the dead backends' mirrors are fixed.
- after `bootstrap` returns, the only `SetBackend` is `applySnapshot`'s (`server.go:1083-1091`), which runs
  after the boot has ended, and it is not a boot swap. The boot's end is the post's `bootEnded`.
**The apply thread's state in a restart** (AR-9, 2026-12-02, the coordinator's decision, #50 7360985100;
a weakening of the post). `bootOkR`'s `Hthr` is `∃ k, applyThread γA ⟨k, γA.m0.1, 0, false⟩` with
`k = γA.m0.1 ∨ k = 0` and the load's supply `ciLoadSup` (until then `k = γA.m0.1` only). Why it holds of
Go: a restart with a backend file reloads the index from it (`recoverSnapshot`: `ci.ConsistentIndex()` after the
swap only `if beExist`), the loaded state `k = γA.m0.1`; one without swaps in the snapshot's backend and
loads nothing, and nothing loads it before the apply loop, so `k = 0`, with the stored pair (`srvCIPair`)
and the boot index (`bootIdx`) that the boot minted for its load. A fresh start's `bootOk` is unchanged.
No statement changes beyond what `bootOk` and `bootOkR` carry. **The restart directories' row** (AR-10 graceful
rows, step 2, 2026-12-03; coordinator-E's OK #50 7394149881; review `notes/axiom-review/restartdirs-bootstrap-posts.md`):
`bootOk`'s post now also gives `srvRestartDirs cfg.DataDir'`, both directories' claims (`bootFs.restartDir`). True of Go:
at a first start `bootstrap` creates and touches the data and member directories (`TouchDirAll`), `IsDirWriteable`
removes both `.touch` files, and nothing after writes them again or needs the whole call key (only a mkdir, rmdir or
directory rename would); the claims come from the fresh data directory's whole claim by proved splits, the shared call
key divided 1/2 + 1/4 + 1/4. (F1, 2026-12-04) `bootOk`'s `Hsdo` carries `snap.snapDirOwn`'s no-directory fact: at a first start `bootstrapSnapshot` makes `member/snap` empty (`TouchDirAll`, `bootstrap.go:243`), its probe creates and removes only the file `.touch`, and nothing later in `bootstrap` names an entry of it but `db`; the stage proof derives the fact from `TouchDirAll`'s committed bound (`bootSnap.snapDir_carve`; `notes/axiom-review/snapdirown-nodir.md`). (F1 option 2, 2026-12-04, coordinator-E #50 7426054433, 7427334283) It carries the claim's name-length fact too (every name of it holding something, in any crash keeping its committed entries, is at most 255 bytes): after the carve every claimed name but `.touch` (6 bytes) is absent, which `bootstrapSnapshot.wp_proof` proves; ext4 on configuration C refuses longer components (`notes/axiom-review/snapdir-pin.md`). (#88 B9, 2026-12-05, coordinator-E's OK #88 7437441933) The backend's `isBolt` in the post now holds, under `metalock`, the committed version's synced mark (`metaR`'s `syncedB B C.txid`): exactly what the proved `bolt.Open` mints, and true of the translated bbolt fork only by its F1 fix (`upamanyus/bbolt@9084601`: `writeMeta` holds `metalock` across the meta's `fdatasync`) and `Open`'s sync of the whole file before mapping it (c5a6065/2f6fcff). A pin bump that drops either breaks a bbolt proof, not this axiom silently. Review: `notes/axiom-review/bootstrap-synced.md` (survives). -/
axiom bootstrap.wp_proof_dist [π : Net.NetProtoGS] : bootstrap.specDist (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
