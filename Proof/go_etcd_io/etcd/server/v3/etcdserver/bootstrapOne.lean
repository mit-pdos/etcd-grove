/-
**The interim bootstrap axiom** (2026-11-24; `notes/decisions.md`, "The interim bootstrap axiom at one
member"): `bootstrap(cfg)`'s spec at a one-member initial cluster of one peer URL
(`Spec/.../etcdserver/bootstrapOne.lean`), the one form of `bootstrap`'s contract the one-member
examples' closed theorems use (`etcdstart.premises`). **Interim: retired when #34 proves `bootstrap`**
(`bootstrap.wp_proof` linked with no hypothesis left, `etc/link-lean-first-server.txt`'s
`etcdserver_bootstrap`), as `bootstrap.specOne_of_spec` of that result (`BootOneDefs.lean`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapOne

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **Interim trust boundary: `bootstrap(cfg)` at a one-member initial cluster of one peer URL**
(`bootstrap.specOne`; interim, retired when #34 proves `bootstrap`). Until 2026-11-24 its content was
the closed theorems' Iris premise `etcdstart.premises` (`bootstrapContract` at every such
configuration); it is `bootstrap.spec` (#34's, reviewed with `bootOk`, `notes/bootstrap-proof-plan.md`)
at the one-member configurations.

Why it is true of Go (`server/etcdserver/bootstrap.go:53-130` at the etcd pin): at a first start
(`NewCluster`, the WAL area fresh, `wal.Exist` false) `bootstrap` touches the data and member
directories (`fileutil.TouchDirAll`, `:64`, `:68`), makes the snapshot directory and the snapshotter
(`bootstrapSnapshot`, `:214-257`), opens the backend in the free backend file and creates its meta bucket
(`bootstrapBackend`), builds the cluster from the initial map (`bootstrapNewClusterNoWAL`:
`VerifyBootstrap`, `NewClusterFromURLsMap`, `isMemberBootstrapped`, which with no other member sends no
request and answers `false`), creates the WAL in its fresh area (`bootstrapNewWAL`, `wal.Create`), finalizes
the cluster (`SetID`, `SetBackend`) and builds raft's start (`bootstrapRaftFromCluster`: one conf change
per member, `json.Marshal(cl.Member(id))` as its context, `raftConfig`). Each step either returns an
error (`bootstrap` then closes what it opened and returns it) or leaves what `bootOk` names, at Go's id
(`computeMemberID`), contexts and directory (`bootGo`, `BootValues.lean`); #34's stage proofs
(`bootstrap.wp_proof` over its callees, `Proof/.../etcdserver/bootstrap*.lean`) check this down to the
callees still open: `advertiseMatchesCluster`, `isMemberBootstrapped`, `MemberIDs`/`MemberByName`/`Member`
under `clusterMem`, `zap.Logger.Named`, the WAL metadata's marshal, `wal.Create` in the fresh area, the
cluster rows (`bootClusterRows`), the file-system laws, `bootstrapBackend`'s two laws, and
`bootstrapSnapshot`'s link. The restriction to one member of one URL is what makes it true of Go where
the unrestricted spec is not (the spec file's header).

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
key divided 1/2 + 1/4 + 1/4. (F1, 2026-12-04) `bootOk`'s `Hsdo` carries `snap.snapDirOwn`'s no-directory fact: at a first start `bootstrapSnapshot` makes `member/snap` empty (`TouchDirAll`, `bootstrap.go:243`), its probe creates and removes only the file `.touch`, and nothing later in `bootstrap` names an entry of it but `db`; the stage proof derives the fact from `TouchDirAll`'s committed bound (`bootSnap.snapDir_carve`; `notes/axiom-review/snapdirown-nodir.md`). (F1 option 2, 2026-12-04, coordinator-E #50 7426054433, 7427334283) It carries the claim's name-length fact too (every name of it holding something, in any crash keeping its committed entries, is at most 255 bytes): after the carve every claimed name but `.touch` (6 bytes) is absent, which `bootstrapSnapshot.wp_proof` proves; ext4 on the stock-ext4 configuration refuses longer components (`notes/axiom-review/snapdir-pin.md`). (#88 B9, 2026-12-05, coordinator-E's OK #88 7437441933) The backend's `isBolt` in the post now holds, under `metalock`, the committed version's synced mark (`metaR`'s `syncedB B C.txid`): exactly what the proved `bolt.Open` mints, and true of the translated bbolt fork only by its F1 fix (`upamanyus/bbolt@9084601`: `writeMeta` holds `metalock` across the meta's `fdatasync`) and `Open`'s sync of the whole file before mapping it (c5a6065/2f6fcff). A pin bump that drops either breaks a bbolt proof, not this axiom silently. Review: `notes/axiom-review/bootstrap-synced.md` (survives) **Nothing purged** (B4-R gap 3(a), 2026-12-05; coordinator-E #50 7437778064): the opened WAL's row `walHistH` in the post says `d.pur = 0`. This is true with `MaxWALFiles = 0`, which every covered deployment sets (`srvMonitorsOff`: `MaxWALFiles ↦□ 0` on every start path), so the server never purges: only a purge raises `pur` (`PurgeDefs.lean`), and a crash keeps it at `0`. If a deployment enables purging, this post must be revisited.
**The claim key's row (obligation for whoever proves `bootstrap`, #84; lease timing S5 stage B step 4, #90, ledger 2026-12-08 "Step 4, A2b", A2b/A2c as coded).** The post carries the claim-key row `Hck` (and the batch lock's `metaTMR` its half): a fresh `γA.ph.ck` allocated at the open of the backend the post returns (a restart's `recoverSnapshot` can replace the backend), its halves at the claim the hook keys see in `D`'s `Meta` (`claimOfP d.P D`, `claimNum (dget D Meta leasePrimaryClaimKeyBytes)` for `KBReal.P`); at a first start (`bootOk`) `Meta` is empty, so `W64 0`. **The open-value keys' flag** (claim tie step 4, G1(a) part 2): the post's backend row (`newPostK`/`newPostKM`, `bootBackend`'s) carries `okCl` from the open of the returned backend, at `0`, with that open's `D` recorded (`okCl γ P D`), an obligation of the same proof. These axioms' text does not change with it: their meaning does, through `newPostKM` and `KBReal.P`.

**Over every reading `Q`** (etcd-grove#94 pinH, interp-reach, 2026-12-16; ledger of that date, "bootstrap axioms
over `Q`"; coordinator-E #94 7786436695): stated for every reading `Q` of the HTTP boundary's sealed predicates
(`bootstrap.specOneQ`), with net/http's and transport's `Assumptions` (which pin the bodies the premises speak of to the
table), the returned round tripper's fact `transport.peerRtOkP Q` (the `Prt` slot of `bootOk`) from the premise
`bootstrap.rtQ Q` (`transport.NewTimeoutTransport.implOk`'s statement at `Q`; `rafthttp.NewRoundTripper`,
`bootstrap.go:71`). Until then `bootstrap.specOne` itself, now the theorem `bootstrap.wp_oneLit`
(`BootstrapLitLinked.lean`, the axiom at `Q := httpPredsLit`). Go lines at the etcd pin `319645612`.

**`bootstrap` never sends on `prt` here.** The round tripper is made (`bootstrap.go:71`) and passed to
`bootstrapCluster` (`:121`), which at a first start with no WAL and `NewCluster` calls `bootstrapNewClusterNoWAL`
(`:406-407`); its one use of `prt` is `isMemberBootstrapped(…, cfg.Name, prt, …)` (`:460`), which calls
`getClusterFromRemotePeers(lg, getRemotePeerURLs(cl, member), timeout, false, rt)` (`cluster_util.go:41-42`).
At a cluster of one member `getRemotePeerURLs` returns nothing: it skips the member named `local` and appends the
peer URLs of the others (`cluster_util.go:131-140`), so the loop `for _, u := range urls` that sends `cc.Get`
(`cluster_util.go:80-82`) runs no iteration, and no request is sent on `prt`. Otherwise `prt` is only stored in the
result (`bootstrap.go:152`). Hence no premise on the HTTP client's calls (unlike `wp_proofUnserved`, `wp_proof_dist`).
-/
axiom bootstrap.wp_proofOne [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]
    [_root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.Assumptions] [_root_.Perennial.net.http.Assumptions] :
    bootstrap.specOneQ (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
