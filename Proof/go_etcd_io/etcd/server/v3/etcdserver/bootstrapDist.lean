/-
**The interim bootstrap axiom at `etcd_safe`'s deployment shape** (2026-11-25; `notes/etcd-dist-plan.md` §16.3):
`bootstrap(cfg)`'s spec at a first start of a member whose initial cluster has up to `etcd_dist.typed.maxMembers` (1000)
entries of one peer URL each, the other members' peer URLs on other machines (`Spec/.../etcdserver/bootstrapDist.lean`). It replaces the
Iris premise `bootstrapContract` (inside `etcdstart.bootPremise`) on `etcd_safe`'s line: the member boots derive
the contract from it (`etcd_dist.bootPremiseDist_of_specDist`, `dist/BootDist.lean`). **Interim: retired when #34
proves `bootstrap` at these clusters** (its restated spec, with the round tripper's contract). Its first-start
leftovers (`wal.bootResLeftD`, the B4 widening of 2026-12-04) are **INTERIM** too: retired by #85's proof of the
first-start path over `bootResLeftD`; since the widening `bootstrap.specDist_of_spec` (which derived this statement
from `bootstrap.spec`) is gone. Go evidence: `examples/axiomcx/bootstrapdist`.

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
(`bootGo.initMapOk`, `BootValues.lean`), and `etcd_dist.bootstrap.specDist_of_spec` (`dist/BootDist.lean`, until
the B4 widening) derived this statement from it without using the bound; the Go argument below names no bound on
the cluster's size.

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
key divided 1/2 + 1/4 + 1/4. (F1, 2026-12-04) `bootOk`'s `Hsdo` carries `snap.snapDirOwn`'s no-directory fact: at a first start `bootstrapSnapshot` makes `member/snap` empty (`TouchDirAll`, `bootstrap.go:243`), its probe creates and removes only the file `.touch`, and nothing later in `bootstrap` names an entry of it but `db`; the stage proof derives the fact from `TouchDirAll`'s committed bound (`bootSnap.snapDir_carve`; `notes/axiom-review/snapdirown-nodir.md`). (F1 option 2, 2026-12-04, coordinator-E #50 7426054433, 7427334283) It carries the claim's name-length fact too (every name of it holding something, in any crash keeping its committed entries, is at most 255 bytes): after the carve every claimed name but `.touch` (6 bytes) is absent, which `bootstrapSnapshot.wp_proof` proves; ext4 on the stock-ext4 configuration refuses longer components (`notes/axiom-review/snapdir-pin.md`). (#88 B9, 2026-12-05, coordinator-E's OK #88 7437441933) The backend's `isBolt` in the post now holds, under `metalock`, the committed version's synced mark (`metaR`'s `syncedB B C.txid`): exactly what the proved `bolt.Open` mints, and true of the translated bbolt fork only by its F1 fix (`upamanyus/bbolt@9084601`: `writeMeta` holds `metalock` across the meta's `fdatasync`) and `Open`'s sync of the whole file before mapping it (c5a6065/2f6fcff). A pin bump that drops either breaks a bbolt proof, not this axiom silently. Review: `notes/axiom-review/bootstrap-synced.md` (survives)
**A first start's leftovers** (B4 S1, 2026-12-04, **INTERIM: retired by #85's proof of the first-start path over
`bootResLeftD`**; approved by the project lead and by Upamanyu, #50 2026-12-04; `notes/etcd-crash-b4-trusted.md`
§2.1, §3). The precondition's `wal.bootRes cfg` is widened to `wal.bootResLeftD cfg` (`BootLeft.lean`; `wal.bootRes`
is an instance, `wal.bootRes_bootResLeftD`): given the WAL area fresh (a `wal.tmp` leftover allowed) or holding exactly
what `wal.Create` wrote, and the data directory holding at most `member/`, `member/snap/`, `.touch` probes and a
`member/snap/db` that (with no WAL) is absent, an interrupted bbolt `init`, the empty database or the meta bucket
alone (and with the blank WAL any bbolt database), or at either `blank` what a crash inside bbolt's `init` leaves
(`bbolt.fileInitC`; hF0e, 2026-12-07, coordinator-E #84 7469955283, review `notes/axiom-review/hf0e-dbleft-init.md`), `bootstrap` takes the first-start branch and either returns an
error or returns the same `bootOk` as on fresh areas: a new member over a backend with an empty meta bucket and a new
WAL. Why: with a blank WAL, `wal.Exist` is true (`wal/util.go:36`), `Unsaved` reads `Create`'s three records (CRC,
metadata, snapshot at index 0) and then the preallocated zeros as `io.EOF` (`unsaved.go:36-94`) and returns
`(true, nil)`; `removeBackendDurably` (`bootstrap.go:285`) removes `db` (or finds none) and syncs `member/snap`;
`Discard` (`unsaved.go:103`) renames the WAL to `wal.tmp` and syncs; `haveWAL = false` (`bootstrap.go:76-100`). Now
the WAL is absent in both cases. `TouchDirAll` accepts existing directories and syncs their parents
(`fileutil.go:50-61`), `IsDirWriteable` truncates and removes any `.touch`. `bootstrapSnapshot`'s removals match none
of the leftovers. `bootstrapBackend` (`bootstrap.go:308`): bbolt's writable `Open` initializes an `initLeft` file
again (`needsInit`, bbolt `8ca0aa7` `db.go:823-866`; `TestOpen_InterruptedInit`, `issues/bbolt-init-not-crash-safe.md`)
and opens a database file as it is; a `fileInitC` file it initializes again unless it is `init`'s whole image or both
metas validate over their pages, and both of those are `init`'s empty database at txid 1 (with the blank WAL the file is
removed unread, above; `Unsaved`'s error arm, which would keep the WAL, is excluded by the WAL area's `NoIoErr`); `CreateMetaBucket` is `CreateBucketIfNotExists` (`backend/batch_tx.go:137`), so an existing
empty meta bucket is the same result; `beExist` makes `schema.Validate` run (`:345`), which on no storage version and
term 0 warns and returns `nil` (`schema/schema.go:35-44,92-107`); `recoverSnapshot` is skipped (no WAL). The rest of
the fresh branch reads nothing of the leftovers (`Finalize` with no WAL only sets the id and the backend,
`:560-563`; `databaseFileMissing` runs only with a WAL). `Create` removes a `wal.tmp` (`wal.go:141-147`). So the
backend after `bootstrap` holds the same data as on a fresh start, and the WAL is a new one. (B4 S17, 2026-12-04, Frans;
Upamanyu #50 7416967665, conditional; a widening of the 2026-12-04 text, INTERIM until #85's proof of the fresh
branch, which covers this case) A third case, a blank WAL whose name may not be durable (`walAreaUnnamedA`, a crash in `Create`'s
rename-to-fsync window or after one of its two error-after-rename arms: `cleanupWAL`'s, which moves the WAL aside to
`wal.broken.*`, and `renameWAL`'s `OpenDir` failure after a successful rename (`wal.go:376-379`), which `Create`
returns before the `cleanupWAL` defer is installed, leaving the WAL at `dir`) with the data directory's pre-`Create`
leftovers: `Exist` true
takes the blank-WAL path above (`Discard` needs no durable name), `Exist` false the fresh one over a pre-`Create` `db`,
whose `Create` removes a `wal.tmp` (a `wal.broken.*` stays, as after a fresh start's `cleanupWAL`). **Later edits inside `bootResLeftD`** (each narrows the precondition, so the trusted claim is weaker; none changes this file's text): (B4 S7, 2026-12-04, coordinator-E #50 7410146978) `snapLeft` adds that no name of `member/snap` outside `snap.snapDirNames` is a directory in any state a crash keeps (nothing a first start runs makes a directory there); (B4-R gap 3(a), 2026-12-05, etcd-grove-03 #50 7435169240) the WAL leftovers' rows (`walFilesRC`, `walAreaUnnamedA`) say nothing was purged (`d.pur = 0`), and so does the opened WAL's row `walHistH` in the posts `bootOk`/`bootOkR`, which claims more: true of Go because only a purge raises `pur` (`PurgeDefs.lean`), a crash keeps `0`, and the server never purges (`srvMonitorsOff`: `MaxWALFiles = 0` on every start path); (hNT, 2026-12-05, etcd-grove-03 #50 7436806235, 7437563977) the leftover WAL's rows (`walAreaBlankA` through `walFilesRC`, `walAreaUnnamedA`) carry the clean-incarnation token `walCleanI a.dir i` in place of `□ (walTornI a.dir i -∗ False)`, which it gives (`walCleanI_not_torn`): the token is the WAL layer's ghost record that `Create` wrote the incarnation with zeroed tails (F-Z), and a crash of a WAL with an empty history keeps it (`walCrashCl`). **Nothing purged** (B4-R gap 3(a), 2026-12-05; coordinator-E #50 7437778064): the opened WAL's row `walHistH` in the post says `d.pur = 0`. This is true with `MaxWALFiles = 0`, which every covered deployment sets (`srvMonitorsOff`: `MaxWALFiles ↦□ 0` on every start path), so the server never purges: only a purge raises `pur` (`PurgeDefs.lean`), and a crash keeps it at `0`. If a deployment enables purging, this post must be revisited. **Widened** (F12 (D1), 2026-12-10, coordinator-E #84 7580423727; ledger "F12 (D1) step 4 of the plan"): `memberAreasLeft` gains case (D), the named blank WAL whose first `Save` may be torn, not known clean (`walAreaTornA`), beside any data leftovers: the precondition gains a case, so the axiom claims more; Go discards the WAL (`Unsaved` `true`) or ends in an error return or `openWALFromSnapshot`'s `Fatal` before `catchUpWithBackend` (`TestTornFirstSaveMidSector`, WT-1). **Narrowed** (F12 (D1) dfix, 2026-12-10,
coordinator-E #84 7594476060; ledger "F12 (D1) dfix (a)"): (D)'s data side is `bootLeft.dataAreaLeftAD a d γ.cl`, its
`db` absent or a durable database with well-formed meta keys at a pair `0` or committed (`bootLeft.dbWF`), in place of
any database: Go's `haveWAL` path reads the meta keys and panics on a `consistent_index` shorter than 8 bytes
(`TestDfixMalformedCIPanics`).
**The claim key's row (obligation for whoever proves `bootstrap`, #84; lease timing S5 stage B step 4, #90, ledger 2026-12-08 "Step 4, A2b", A2b/A2c as coded).** The post carries the claim-key row `Hck` (and the batch lock's `metaTMR` its half): a fresh `γA.ph.ck` allocated at the open of the backend the post returns (a restart's `recoverSnapshot` can replace the backend), its halves at the claim the hook keys see in `D`'s `Meta` (`claimOfP d.P D`, `claimNum (dget D Meta leasePrimaryClaimKeyBytes)` for `KBReal.P`); at a first start (`bootOk`) `Meta` is empty, so `W64 0`. **The open-value keys' flag** (claim tie step 4, G1(a) part 2): the post's backend row (`newPostK`/`newPostKM`, `bootBackend`'s) carries `okCl` from the open of the returned backend, at `0`, with that open's `D` recorded (`okCl γ P D`), an obligation of the same proof. These axioms' text does not change with it: their meaning does, through `newPostKM` and `KBReal.P`.

**Over every reading `Q`** (etcd-grove#94 pinH, interp-reach, 2026-12-16; ledger of that date, "bootstrap axioms
over `Q`"; coordinator-E #94 7786436695): stated for every reading `Q` of the HTTP boundary's sealed predicates
(`bootstrap.specDistQ`), with net/http's and transport's `Assumptions` (which pin the bodies the premises speak of to the
table), the returned round tripper's fact `transport.peerRtOkP Q` (the `Prt` slot of `bootOk`) from the premise
`bootstrap.rtQ Q` (`transport.NewTimeoutTransport.implOk`'s statement at `Q`; `rafthttp.NewRoundTripper`,
`bootstrap.go:71`). Until then `bootstrap.specDist` itself, now the theorem `bootstrap.wp_distLit`
(`BootstrapLitLinked.lean`, the axiom at `Q := httpPredsLit`). Go lines at the etcd pin `319645612`.

**`bootstrap` sends on `prt` here**, hence the premise `bootstrap.peerGetQ Q` (`Client.Get` at an `*http.Transport`,
`io.ReadAll` of the body, its `Close`, at `Q`). `bootstrapNewClusterNoWAL` (`bootstrap.go:406-407`) calls
`isMemberBootstrapped(…, prt, …)` (`:460`), which calls `getClusterFromRemotePeers` over `getRemotePeerURLs(cl, member)`
(`cluster_util.go:41-42`), the other members' peer URLs (`:131-140`), non-empty at a cluster of several members; it
builds `&http.Client{Transport: rt, …}` (`:73-74`) and sends `cc.Get(u + "/members")` for each (`:80-82`).
-/
axiom bootstrap.wp_proof_dist [π : Net.NetProtoGS] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]
    [_root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.Assumptions] [_root_.Perennial.net.http.Assumptions] :
    bootstrap.specDistQ (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
