/-
(bootstrap restart S5, 2026-12-03, eighth session; #34's restart plan, `notes/bootstrap-restart-s5.md`, the Handoff)
**`bootstrap(cfg)` at a crash restart whose backend is at or above the WAL's base** (`bootstrapCrashContract`'s first
case), for a form `Fw` of the WAL's files: the core the crash contract's first case is assembled from. Not a separate
Go function: `bootstrap`'s `haveWAL` branch (`bootstrap.go:53-160` at the etcd pin), stated so that only
`bootstrapBackend` (`bootstrapBackend.specRestartAt Fw`, a binder of the proof) depends on the files' form: the other
callees take the files nothing purged, maybe torn (`walFilesRT`, which `Fw` must open to, and close back from at the
same incarnation for the probes before `bootstrapBackend`: `walFilesOpens Fw`, which `walFilesRT` and `walFilesR` meet). The crash contract's
first case is its instance at `Fw := walFilesRT` (S6, 2026-12-03: at `nt` false, over `bootstrapBackend.specRestartT`;
until then with `bootstrapBackend.tornObl`); the graceful restart's at `walFilesR`.

The statement is the crash contract's first case, word for word, with `srvFilesRTA`'s files at `Fw`, its premises
those of the interim law `bootstrapCrashContract.law` (`CrashInterim.lean`, deleted 2026-12-03 once the contract was
proved, `bootstrapCrashContract_of_core`) on the raft names, stated from the
package's initialization (as `bootstrap.specRestart`), and `[ReceiptBoundLe GF (2 ^ 60)]` (`bootstrapBackend`'s;
A3). (Tenth session) Renamed `bootstrap.specRestartBranchAt`; `bootstrap.specRestartBranch` is its instance at
`walFilesR` (a `Prop`, for the server's link). One premise beyond the interim law's, **`0 < γ.cl.bootLen` (G13;
decided 2026-12-03: the crash contract's first case carries it)**: the probes (`wal.Exist`, `wal.Unsaved`) answer as a restart needs only on files whose commit is above `0`,
and the contract gives `γ.cl.bootLen ≤ σ.commit` but nothing makes `γ.cl.bootLen` positive (at `i = 0`, `bootLen ≤ i`
forces it to `0`); the callers have it (`srvRaftLogInv_bootLen_pos`). Proved in `Proof/.../bootstrapRestartBranch.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootValues
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendRestartAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapTakeRestart

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

universe u

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- See the file header. (S6, 2026-12-03, `notes/bootstrap-restart-s6.md`) Parametrized as
`bootstrapBackend.specRestartAt` is, by `nt` (the files not torn) and, for a family indexed by `X`, the torn law's
input `Ph x` and the revival's token `Tk x`: when the files may be torn (`nt` false) the snapshot directory's opens
succeed (`snapOpensOk`), and the pre gives some `x` with `□ Ph x` at the data directory and the revival's take at
`Tk x` (for pair indices above the backend's `i` and the files' base). -/
abbrev bootstrap.specRestartBranchAt (nt : Bool) (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    {X : Type u} (Ph : X → GoString → IProp GF) (Tk : X → w64 → IProp GF)
    -- (2026-12-28) the boot's meta-read modes covered (every one, or `true` alone: the graceful restart's)
    (rdOk : Bool → Prop := fun _ => True) : Prop :=
  ∀ [ReceiptBoundLe GF (2 ^ 60)] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ps : List w64)
    (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel) (D : backend.Data)
    (M : GMap Loc MemStorNamesRec) (a : WalA GF) (Rk : IProp GF)
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool) (C : IProp GF),
    -- the files' form opens to the files nothing purged, maybe torn, and closes back at the same incarnation
    walFilesOpens Fw → rdOk rd →
    -- the interim law's premises on the raft names
    γ.vs = ps → γ.vs = bootGo.ps U cfg.InitialClusterToken' →
    ps ≠ [] → ps.Nodup → W64 0 ∉ ps → id ∈ ps → srvBootLogOk ps γ.boot →
    -- (G13, tenth session; reported, see the file header) the cluster's bootstrap log is not empty
    0 < γ.cl.bootLen →
    -- (G12c, S6, 2026-12-03, provisional) the cluster's bootstrap log the server's (the contract's)
    γ.cl.bootLen = γ.boot.length →
    id = bootGo.id cfg U → bootGo.idRaftOk cfg U →
    (∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) →
    -- the crash contract's first case
    σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem.lookup f).map
          apply.MemberM.peerURLs =
        ((memBoot (γ.boot.take (min (uint.nat i) γ.boot.length))).lookup f).map apply.MemberM.peerURLs) ∧
      -- (#84 (ii), 2026-12-05) and voters (`committed_voters`: the lock invariant's `allVoters` at `Finalize`)
      membership.allVoters (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem ∧
      (clusterVerLogOk L ∧
        -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at the log an image of its members
        membership.clusterImageOk (restModel (W64 0) γ.boot L).bk
          (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem) ∧ (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      threadBound GF ≤ backend.rdPoolN →
    -- (S6) the files maybe torn: a revival's recovery opens a `.snap.db`
    (nt = false → storage.snapOpensOk) →
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot i L D ∧ imageStOk (kvModel γk A) (crevOf γk A) ∧ mvcc.svKeyOk D⌝ ∗
      mvcc.api.mvccImage D (kvModel γk A) (crevOf γk A) u) -∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        -- (AR-10 graceful, 2026-12-03; until then the premise `M = ∅`) the registered storages' cells: the
        -- rebuilt storage is not one of them (`bootRaftBuiltR_fresh`), given back on success
        bootCfgRO cfg U ∗ memStorRegAuth M ∗ memStorCells M ∗
        ((∃ cid : w64, ⌜a.dir = srvWalDirOf cfg.DataDir'⌝ ∗ Fw a id cid σ Hs) ∗
          backend.fileHolds (config.backendPathOf cfg.DataDir') D) ∗
        (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        srvRestartDirs cfg.DataDir' ∗
        -- (F1 option 2, 2026-12-04) the snapshot directory's handle at the binders: the prefix's (a crash image's) or
        -- the open one (a graceful stop's), `bootstrapSnapshot`'s restart arm's; the open one back on success
        -- (row 6b-2, 2026-12-19) with a capability `C`: the prefix's publication's, or the caller's lent
        (snapDirPre (config.snapDirOf cfg.DataDir') γd img Rm C ∨
          snapDirReopen (config.snapDirOf cfg.DataDir') γd img Rm C) ∗
        -- (S6) the torn law's input and the revival's take
        (∃ x : X, □ Ph x cfg.DataDir' ∗
          (∀ j : w64, ⌜uint.Z i < uint.Z j ∧ uint.Z σ.base.index' < uint.Z j⌝ -∗ Tk x j -∗ Rk -∗ £ 1 -∗
            |NC={⊤}=> ∃ (Dj : backend.Data) (Rj : IProp GF),
              storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Dj Rj ∗
              ⌜metaIs Dj (j, metaTermOf Dj) ∧ mvcc.svKeyOk Dj⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair γ.cl j (metaTermOf Dj)))) ∗
        -- (AR-10 graceful, 2026-12-04) what the take spends (the snapshot directory's removal counter), given back
        -- on success: the revival happens only on torn files, after which `bootstrap` does not return
        Rk ∗ threadTok ∗
        -- (d6 §13.10) the caller's link and row
        Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootOkR cfg γ id N dir σ Hs i L D M b (Lk := Lk) (rd := rd) (Ir := Ir) ∗
          memStorCells M ∗ Rk ∗ snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm ∗ snapDirAll γd ∗ C) }}

/-- **The core at the files not torn** (`walFilesR`) and (2026-12-28) the read mode `true`, a graceful restart's: the
instance the server's link proves from `bootstrapBackend.specRestartR`. -/
abbrev bootstrap.specRestartBranch : Prop :=
  bootstrap.specRestartBranchAt (GF := GF) (hG := hG) true walFilesR (X := Unit) (fun _ _ => iprop(True))
    (fun _ _ => iprop(False)) (fun rd => rd = true)

/-- (bootstrap restart S5, 2026-12-03, eleventh session) **`bootstrap(cfg)` at a crash restart whose backend is behind
the WAL's base** (`bootstrapCrashContract`'s second case, the `.snap.db` recovery: `uint.nat i < σ.b = uint.nat j`),
for a form `Fw` of the WAL's files, as `bootstrap.specRestartBranchAt` for the first case: `bootstrapBackend`
(`bootstrapBackend.specRestartAt Fw`) takes its recovery arm (`recoverSnapshot` opens `<j>.snap.db` in place of the
backend), the rest at `(σ, j, Ls, Ds)`.

The statement is the crash contract's second case, with `srvFilesRTA`'s files at `Fw` and the interim law's premises
on the raft names (as the first case's core), and G14's two premises (written when G14 was reported; the contract's
second case has carried them since G14's decision, 2026-12-03, twelfth session): the old backend's meta keys well
formed at the stored term (`metaIs D (i, metaTermOf D)`, here a separate premise beside the consistent index
`dget … ciKeyBytes = encMeta i` it implies; `bootstrapCrashContract.recover_of_core` passes `.1`) and its stored pair
committed or its index `0` (`⌜i = 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)`, the contract's wand at the same place). `bootstrapBackend` opens the old backend before `recoverSnapshot` replaces it, and its spec
takes both for the data it opens (the open's hooks keep `metaTMR`, and `UnsafeReadConsistentIndex` panics on a term
value shorter than 8 bytes); the contract's second case gives only the consistent index of `D`. The crash image has
both (`srvCrashImageAt`: `imageRestAt … i … D` and its pair row). No `0 < γ.cl.bootLen` (G13): `i < σ.b ≤ σ.commit`
makes the commit positive. Proved in `Proof/.../bootstrapRestartBranch.lean`. -/
abbrev bootstrap.specRestartRecoverAt (nt : Bool) (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    {X : Type u} (Ph : X → GoString → IProp GF) (Tk : X → w64 → IProp GF)
    -- (2026-12-28) the boot's meta-read modes covered (every one, or `true` alone: the graceful restart's)
    (rdOk : Bool → Prop := fun _ => True) : Prop :=
  ∀ [ReceiptBoundLe GF (2 ^ 60)] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ps : List w64)
    (σ : StorContents) (Hs : WalHist) (i : w64) (D : backend.Data) (j : w64) (Ls : List EntryModel)
    (Ds : backend.Data) (M : GMap Loc MemStorNamesRec) (R' : IProp GF) (a : WalA GF) (Rk : IProp GF)
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool) (C : IProp GF),
    walFilesOpens Fw → rdOk rd →
    -- the interim law's premises on the raft names
    γ.vs = ps → γ.vs = bootGo.ps U cfg.InitialClusterToken' →
    ps ≠ [] → ps.Nodup → W64 0 ∉ ps → id ∈ ps → srvBootLogOk ps γ.boot →
    id = bootGo.id cfg U → bootGo.idRaftOk cfg U →
    (∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) →
    -- (G14, eleventh session; the contract's since its decision) the old backend's meta keys at its stored term
    (metaIs D (i, metaTermOf D) ∧ mvcc.svKeyOk D) →
    -- (G12c, S6, 2026-12-03, provisional) the cluster's bootstrap log the server's (the contract's)
    γ.cl.bootLen = γ.boot.length →
    -- the crash contract's second case
    uint.nat i < σ.b ∧ uint.nat j = σ.b ∧
      backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta i ∧
      walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧ γ.cl.bootLen ≤ σ.b ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧ N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot Ls).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      -- (#84 (ii), 2026-12-05) and voters (`committed_voters`: the lock invariant's `allVoters` at `Finalize`)
      membership.allVoters (restModel (W64 0) γ.boot Ls).mem ∧
      (clusterVerLogOk Ls ∧
        -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at the log an image of its members
        membership.clusterImageOk (restModel (W64 0) γ.boot Ls).bk (restModel (W64 0) γ.boot Ls).mem) ∧ (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧ D ≠ ∅ ∧
      threadBound GF ≤ backend.rdPoolN →
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    -- (G14) the old backend's stored pair
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot j Ls Ds ∧ imageStOk (kvModel γk A) (crevOf γk A) ∧ mvcc.svKeyOk Ds⌝ ∗
      mvcc.api.mvccImage Ds (kvModel γk A) (crevOf γk A) u) -∗
    (⌜j = W64 0⌝ ∨ srvCIPair γ.cl j (metaTermOf Ds)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        -- (AR-10 graceful, 2026-12-03; until then the premise `M = ∅`) the registered storages' cells: the
        -- rebuilt storage is not one of them (`bootRaftBuiltR_fresh`), given back on success
        bootCfgRO cfg U ∗ memStorRegAuth M ∗ memStorCells M ∗
        ((∃ cid : w64, ⌜a.dir = srvWalDirOf cfg.DataDir'⌝ ∗ Fw a id cid σ Hs) ∗
          backend.fileHolds (config.backendPathOf cfg.DataDir') D) ∗
        (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Ds R' ∗
        srvRestartDirs cfg.DataDir' ∗
        -- (F1 option 2, 2026-12-04) the snapshot directory's handle at the binders: the prefix's (a crash image's) or
        -- the open one (a graceful stop's), `bootstrapSnapshot`'s restart arm's; the open one back on success
        -- (row 6b-2, 2026-12-19) with a capability `C`: the prefix's publication's, or the caller's lent
        (snapDirPre (config.snapDirOf cfg.DataDir') γd img Rm C ∨
          snapDirReopen (config.snapDirOf cfg.DataDir') γd img Rm C) ∗
        -- (S6) the torn law's input and the revival's take (as the first case's, at the old backend's index `i`)
        (∃ x : X, □ Ph x cfg.DataDir' ∗
          (∀ j' : w64, ⌜uint.Z i < uint.Z j' ∧ uint.Z σ.base.index' < uint.Z j'⌝ -∗ Tk x j' -∗ Rk -∗ £ 1 -∗
            |NC={⊤}=> ∃ (Dj : backend.Data) (Rj : IProp GF),
              storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j') Dj Rj ∗
              ⌜metaIs Dj (j', metaTermOf Dj) ∧ mvcc.svKeyOk Dj⌝ ∗ (⌜j' = W64 0⌝ ∨ □ srvCIPair γ.cl j' (metaTermOf Dj)))) ∗
        -- (AR-10 graceful, 2026-12-04) as the first case's
        Rk ∗ threadTok ∗
        -- (d6 §13.10) the caller's link and row
        Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootOkR cfg γ id N dir σ Hs j Ls Ds M b (Lk := Lk) (rd := rd) (Ir := Ir) ∗ R' ∗
          memStorCells M ∗ Rk ∗ snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm ∗ snapDirAll γd ∗ C) }}

/-- **The core's first case at the files maybe torn** (`walFilesRT`, the crash contract's files). (S6, 2026-12-03)
At `nt` false, indexed by a snapshot directory's handle (its names, images and removal resources): the torn law's
input the handle at the data directory (F1 option 2, 2026-12-04: the bare one, `snapDirInvB`, which the prefix's handle
gives too), the revival's token `snapSaved`. The server's link proves it from
`bootstrapBackend.specRestartT` and `bootstrapWALFromSnapshot.specTorn` (in place of `bootstrapBackend.tornObl`). -/
abbrev bootstrap.specRestartBranchT : Prop :=
  bootstrap.specRestartBranchAt (GF := GF) (hG := hG) false walFilesRT
    (X := GName × (w64 → backend.Data → IProp GF) × (w64 → IProp GF))
    (fun x dd => snapDirInvB (config.snapDirOf dd) x.1 x.2.1 x.2.2) (fun x => snapSaved x.1)

/-- **The core's second case at the files not torn** (`walFilesR`) and the read mode `true`, from
`bootstrapBackend.specRestartR`. -/
abbrev bootstrap.specRestartRecover : Prop :=
  bootstrap.specRestartRecoverAt (GF := GF) (hG := hG) true walFilesR (X := Unit) (fun _ _ => iprop(True))
    (fun _ _ => iprop(False)) (fun rd => rd = true)

/-- **The core's second case at the files maybe torn** (`walFilesRT`). (S6, 2026-12-03) As the first case's
(`bootstrap.specRestartBranchT`): at `nt` false, indexed by a snapshot directory's handle. The server's link proves
it from `bootstrapBackend.specRestartT` and `bootstrapWALFromSnapshot.specTorn`. -/
abbrev bootstrap.specRestartRecoverT : Prop :=
  bootstrap.specRestartRecoverAt (GF := GF) (hG := hG) false walFilesRT
    (X := GName × (w64 → backend.Data → IProp GF) × (w64 → IProp GF))
    (fun x dd => snapDirInvB (config.snapDirOf dd) x.1 x.2.1 x.2.2) (fun x => snapSaved x.1)

/-- (bootstrap restart S5, 2026-12-03, eleventh session) **The crash contract's first case from the core** at the
crash contract's files (`walFilesRT`): for the deployment's names (the former interim law `bootstrapCrashContract.law`'s
premises), from the package's initialization (as `bootstrap.specRestart`) and `[ReceiptBoundLe GF (2 ^ 60)]` (A3).
The contract's G13 conjunct (`0 < γ.cl.bootLen`) is the core's extra premise; `srvFilesRTA` unfolds to the core's
files at `walFilesRT`. With the server link's `wp_bootstrapRestartBranchT` (over `bootstrapBackend.specRestartT`; S6), this is
the first case of `bootstrapCrashContract`; the second is `bootstrapCrashContract.recover_of_core`, both
`bootstrapCrashContract_of_core` (`notes/bootstrap-restart-s5.md`). -/
theorem bootstrapCrashContract.kept_of_core [ReceiptBoundLe GF (2 ^ 60)]
    (h : bootstrap.specRestartBranchT (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ps : List w64)
    (Hvs : γ.vs = ps) (Hvsb : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hpsne : ps ≠ []) (Hpsnd : ps.Nodup) (Hps0 : W64 0 ∉ ps) (Hidps : id ∈ ps) (Hlog : srvBootLogOk ps γ.boot)
    (Hid : id = bootGo.id cfg U) (HidOk : bootGo.idRaftOk cfg U)
    (Hdir : ∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
      bootstrapCrashContract.kept cfg U γ id N dir := by
  iintro #Hpkg
  unfold bootstrapCrashContract.kept
  imodintro
  iintro %σ %Hs %i %L %D %M %a %γd %γm %c %g %C %Hp
  obtain ⟨h1, h2, h3, h4, h5, hpos, hbl, h7, h8, h9, h10, hso, h11, h12, hvot, h13, h14, h15, h16⟩ := Hp
  -- (#84 item 3 (b)) the bootstrap-log bound at this boot member (`id ∈ ps = γ.vs`)
  have Hidv : id ∈ γ.vs := Hvs ▸ Hidps
  replace h4 := h4 Hidv
  have hc := h cfg U γ id N dir ps σ Hs i L D M a (monoNatAuthOwn γm 1 c) γd (srvImageM γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) TLink.triv (fun _ => iprop(True)) false
    (cond g (snap.defragTmpOwn (config.snapDirOf cfg.DataDir')) C)
    walFilesRT_opens trivial Hvs Hvsb Hpsne Hpsnd
    Hps0 Hidps Hlog hpos hbl Hid HidOk Hdir ⟨h1, h2, h3, h4, h5, h7, h8, h9, h10, h11, h12, hvot, h13, h14, h16⟩
    (fun _ => hso)
  ihave Hc := hc $$ Hpkg
  unfold srvFilesRTA
  -- (S6, P5(b)/(d)) the contract's handle (at the images and the removal counter) gives the core's, its torn law's
  -- input, and the revival's take (`srvSnapTake`); `snapOpensOk` the core's premise
  iintro Himg Hpair %Φ
  ihave Hc2 := Hc $$ Himg Hpair %Φ
  icases Hc2 with #Hc2
  iintro !> ⟨Hzap, Hfg, Hvoff, Hro, Hreg, Hfiles, Harea, Htp, Hdirs, ⟨%hsd, Hpre, Hγm⟩, Htok⟩ HΦ
  -- (F1 option 2, 2026-12-04) the prefix's handle for `bootstrapSnapshot`, its bare one for the torn law and the take
  icases snapDirArm_split _ _ _ _ g C $$ Hpre with ⟨#Hh, Hpre⟩
  -- (AR-10 graceful, 2026-12-03) the core's cells: the crash contract's registry is empty (`M = ∅`)
  ihave HMc : memStorCells (GF := GF) M $$ []
  · rw [h15]; iapply memStorCells_empty
  -- (AR-10 graceful, 2026-12-04) the core's held resource `Rk` is the counter, which the revival's take spends
  -- (`srvSnapTake`) and the core gives back on success
  iapply Hc2 $$ [Hzap Hfg Hvoff Hro Hreg HMc Hfiles Harea Htp Hdirs Htok Hγm Hpre]
  · iframe Hzap Hfg Hvoff Hro Hreg HMc Hfiles Harea Htp Hdirs Htok
    isplitl [Hpre]
    · iexact Hpre
    isplitr
    · iexists (γd, srvImageM γ, fun j => monoNatLbOwn γm (uint.nat j + 1))
      isplitr
      · iintro !>; iexact Hh
      iintro %j' %hj' Hsv Hγm' Hlc
      ihave Htk := srvSnapTake (config.snapDirOf cfg.DataDir') γ γd γm c i σ.base.index' hsd.2 $$ Hh Hγm'
      ihave H := Htk $$ %j' %hj' Hsv Hlc
      iexact H
    isplitl [Hγm]
    · iexact Hγm
    isplitr
    · itrivial
    · iintro %_; itrivial
  inext
  iintro %b %err ⟨Htt, Hb⟩
  iapply HΦ
  iframe Htt
  icases Hb with (%Herr | ⟨%Herr, Hok, -, Hγm, #Hsdo, HAll, HC⟩)
  · ileft; ipureintro; exact Herr
  iright
  iframe Hok Hγm Hsdo HAll
  isplitr
  · ipureintro; exact Herr
  iapply snapDirArm_join; iexact HC

/-- (bootstrap restart S5, 2026-12-03, twelfth session) **The crash contract's second case from the core** at the crash
contract's files (`walFilesRT`), as `bootstrapCrashContract.kept_of_core` for the first: the contract's G14 conjunct
`metaIs D (i, metaTermOf D)` is the core's separate premise (and its `.1` the core's consistent-index conjunct), the
contract's G14 wand the core's. With the server link's `wp_bootstrapRestartRecoverT` (over
`bootstrapBackend.specRestartT`; S6), this is the second case of `bootstrapCrashContract`. -/
theorem bootstrapCrashContract.recover_of_core [ReceiptBoundLe GF (2 ^ 60)]
    (h : bootstrap.specRestartRecoverT (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ps : List w64)
    (Hvs : γ.vs = ps) (Hvsb : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hpsne : ps ≠ []) (Hpsnd : ps.Nodup) (Hps0 : W64 0 ∉ ps) (Hidps : id ∈ ps) (Hlog : srvBootLogOk ps γ.boot)
    (Hid : id = bootGo.id cfg U) (HidOk : bootGo.idRaftOk cfg U)
    (Hdir : ∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
      bootstrapCrashContract.recover cfg U γ id N dir := by
  iintro #Hpkg
  unfold bootstrapCrashContract.recover
  imodintro
  iintro %σ %Hs %i %D %j %Ls %Ds %M %R' %a %γd %γm %c %g %C %Hp
  obtain ⟨h1, h2, hmeta, h4, h5, hbl, hbb, h6, h7, h8, h9, h10, h11, h12, h13, hvot, h14, h15, h16, h17, h18⟩ := Hp
  -- (#84 item 3 (b)) the bootstrap-log bounds at this boot member (`id ∈ ps = γ.vs`)
  have Hidv : id ∈ γ.vs := Hvs ▸ Hidps
  replace h5 := h5 Hidv
  replace hbb := hbb Hidv
  have hc := h cfg U γ id N dir ps σ Hs i D j Ls Ds M R' a (monoNatAuthOwn γm 1 c) γd (srvImageM γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) TLink.triv (fun _ => iprop(True)) false
    (cond g (snap.defragTmpOwn (config.snapDirOf cfg.DataDir')) C)
    walFilesRT_opens trivial Hvs Hvsb Hpsne Hpsnd Hps0
    Hidps Hlog
    Hid HidOk Hdir hmeta hbl
    ⟨h1, h2, hmeta.1.1, h4, h5, hbb, h6, h7, h8, h9, h10, h11, h12, h13, hvot, h14, h15, h16, h18⟩
  ihave Hc := hc $$ Hpkg
  unfold srvFilesRTA
  -- (S6, F2) the contract's handle (at the images and the removal counter, the counter at most `σ.b + 1` in both
  -- of `snapRowB2`'s second case's disjuncts) gives the core's, its torn law's input, and the revival's take
  -- (`srvSnapTake` at the WAL's base index, below every pair the revival takes)
  iintro HpairD Himg Hpair %Φ
  ihave Hc2 := Hc $$ HpairD Himg Hpair %Φ
  icases Hc2 with #Hc2
  iintro !> ⟨Hzap, Hfg, Hvoff, Hro, Hreg, Hfiles, Harea, Htp, Hsh, Hdirs, ⟨%hsd, Hpre, Hγm⟩, Htok⟩ HΦ
  -- (F1 option 2, 2026-12-04) the prefix's handle for `bootstrapSnapshot`, its bare one for the torn law and the take
  icases snapDirArm_split _ _ _ _ g C $$ Hpre with ⟨#Hh, Hpre⟩
  have hc' : c ≤ uint.nat σ.base.index' + 1 := hsd.2
  -- (AR-10 graceful, 2026-12-03) the core's cells: the crash contract's registry is empty (`M = ∅`)
  ihave HMc : memStorCells (GF := GF) M $$ []
  · rw [h17]; iapply memStorCells_empty
  -- (AR-10 graceful, 2026-12-04) the core's held resource `Rk` is the counter, given back on success
  iapply Hc2 $$ [Hzap Hfg Hvoff Hro Hreg HMc Hfiles Harea Htp Hsh Hdirs Htok Hγm Hpre]
  · iframe Hzap Hfg Hvoff Hro Hreg HMc Hfiles Harea Htp Hsh Hdirs Htok
    isplitl [Hpre]
    · iexact Hpre
    isplitr
    · iexists (γd, srvImageM γ, fun j => monoNatLbOwn γm (uint.nat j + 1))
      isplitr
      · iintro !>; iexact Hh
      iintro %j' %hj' Hsv Hγm' Hlc
      ihave Htk0 := srvSnapTake (config.snapDirOf cfg.DataDir') γ γd γm c σ.base.index' σ.base.index' hc' $$ Hh Hγm'
      ihave H := Htk0 $$ %j' [] Hsv Hlc
      · ipureintro; exact ⟨hj'.2, hj'.2⟩
      iexact H
    isplitl [Hγm]
    · iexact Hγm
    isplitr
    · itrivial
    · iintro %_; itrivial
  inext
  iintro %b %err ⟨Htt, Hb⟩
  iapply HΦ
  iframe Htt
  icases Hb with (%Herr | ⟨%Herr, Hok, HR', -, Hγm, #Hsdo, HAll, HC⟩)
  · ileft; ipureintro; exact Herr
  iright
  iframe Hok HR' Hγm Hsdo HAll
  isplitr
  · ipureintro; exact Herr
  iapply snapDirArm_join; iexact HC

/-- (bootstrap restart S5, 2026-12-03, twelfth session) **The crash contract from the core**, both cases: for the
deployment's names (the former interim law `bootstrapCrashContract.law`'s premises), from the package's initialization and
`[ReceiptBoundLe GF (2 ^ 60)]` (A3), over the core's two cases at the crash contract's files (`walFilesRT`). The
server's link proves the two from `bootstrapBackend.specRestartT` (S6; `wp_bootstrapRestartBranchT`,
`wp_bootstrapRestartRecoverT`) and links this as `wp_bootstrapCrashContract` (`bootstrap.specCrashContract`). -/
theorem bootstrapCrashContract_of_core [ReceiptBoundLe GF (2 ^ 60)]
    (hk : bootstrap.specRestartBranchT (GF := GF) (hG := hG))
    (hr : bootstrap.specRestartRecoverT (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ps : List w64)
    (Hvs : γ.vs = ps) (Hvsb : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hpsne : ps ≠ []) (Hpsnd : ps.Nodup) (Hps0 : W64 0 ∉ ps) (Hidps : id ∈ ps) (Hlog : srvBootLogOk ps γ.boot)
    (Hid : id = bootGo.id cfg U) (HidOk : bootGo.idRaftOk cfg U)
    (Hdir : ∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
      bootstrapCrashContract cfg U γ id N dir := by
  iintro #Hpkg
  unfold bootstrapCrashContract
  ihave Hk := (bootstrapCrashContract.kept_of_core hk cfg U γ id N dir ps Hvs Hvsb Hpsne Hpsnd Hps0 Hidps Hlog Hid
    HidOk Hdir) $$ Hpkg
  ihave Hr := (bootstrapCrashContract.recover_of_core hr cfg U γ id N dir ps Hvs Hvsb Hpsne Hpsnd Hps0 Hidps Hlog Hid
    HidOk Hdir) $$ Hpkg
  isplitl [Hk]
  · iexact Hk
  · iexact Hr

/-- (bootstrap restart S5, 2026-12-03, twelfth session) **The crash contract, as the server's link proves it**
(`wp_bootstrapCrashContract`, from `bootstrap.wp_proofCrashContract` over the core's two cases at `walFilesRT`): for
every deployment's names satisfying the former interim law `bootstrapCrashContract.law`'s premises, `bootstrapCrashContract`
from the package's initialization (the law's statement with `isPkgInit` in place of `emp`, and
`[ReceiptBoundLe GF (2 ^ 60)]`). `NewServer.wp_proofC` takes it (in place of `NewServer.specC`'s former premise
`#HbootC`). -/
abbrev bootstrap.specCrashContract : Prop :=
  ∀ [ReceiptBoundLe GF (2 ^ 60)] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ps : List w64),
    γ.vs = ps → γ.vs = bootGo.ps U cfg.InitialClusterToken' →
    ps ≠ [] → ps.Nodup → W64 0 ∉ ps → id ∈ ps → srvBootLogOk ps γ.boot →
    id = bootGo.id cfg U → bootGo.idRaftOk cfg U →
    (∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) →
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
      bootstrapCrashContract cfg U γ id N dir


/-- (AR-10 graceful, 2026-12-04, `notes/bootstrap-restart-s5.md`, "Retiring `bootstrap.wp_proofRestart`") **The
graceful contract's first case from the core** at the files maybe torn (`walFilesRT`, as the crash contract's
`kept_of_core`): the core's held resource `Rk` is the snapshot directory's removal counter, which the revival's take
(`srvSnapTake`) spends and the core gives back on success; the registry's cells are the contract's. -/
theorem bootstrapRestartContract.kept_of_core [ReceiptBoundLe GF (2 ^ 60)]
    (h : bootstrap.specRestartBranchT (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ps : List w64)
    (Hvs : γ.vs = ps) (Hvsb : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hpsne : ps ≠ []) (Hpsnd : ps.Nodup) (Hps0 : W64 0 ∉ ps) (Hidps : id ∈ ps) (Hlog : srvBootLogOk ps γ.boot)
    (Hid : id = bootGo.id cfg U) (HidOk : bootGo.idRaftOk cfg U)
    (Hdir : ∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f))
    (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel) (D : backend.Data)
    (M : GMap Loc MemStorNamesRec) (a : WalA GF) (γd γm : GName) (c : Nat) (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool)
    (g : Bool) (C : IProp GF)
    (Hp : σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧ γ.cl.bootLen ≤ uint.nat i ∧ 0 < γ.cl.bootLen ∧
      γ.cl.bootLen = γ.boot.length ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧ N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot L).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      -- (#84 (ii), 2026-12-05) and voters (`committed_voters`: the lock invariant's `allVoters` at `Finalize`)
      membership.allVoters (restModel (W64 0) γ.boot L).mem ∧
      (clusterVerLogOk L ∧
        -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at the log an image of its members
        membership.clusterImageOk (restModel (W64 0) γ.boot L).bk (restModel (W64 0) γ.boot L).mem) ∧ (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      threadBound GF ≤ backend.rdPoolN) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot i L D ∧ imageStOk (kvModel γk A) (crevOf γk A) ∧ mvcc.svKeyOk D⌝ ∗
      mvcc.api.mvccImage D (kvModel γk A) (crevOf γk A) u) -∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗ memStorCells M ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        srvRestartDirs cfg.DataDir' ∗
        (⌜γ.snapLoc id = some γd ∧ c ≤ uint.nat i + 1⌝ ∗
          -- (F1 option 2, 2026-12-04) the prefix's handle (a crash image's) or the open one (a graceful stop's)
          -- (row 6b-2, 2026-12-19) a crash image's pinned handle with the caller's publication `C` (`g = false`),
          -- or a graceful stop's open handle with the defragmentation names (`g = true`)
          (⌜g = false⌝ ∗ snapDirPre (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
              (fun j => monoNatLbOwn γm (uint.nat j + 1)) C ∨
            ⌜g = true⌝ ∗ snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
              (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ snapDirAll γd ∗
              snap.defragTmpOwn (config.snapDirOf cfg.DataDir')) ∗
          monoNatAuthOwn γm 1 c) ∗
        threadTok ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootOkR cfg γ id N dir σ Hs i L D M b (Lk := Lk) (rd := rd) (Ir := Ir) ∗
          memStorCells M ∗ monoNatAuthOwn γm 1 c ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ snapDirAll γd ∗
          (⌜g = false⌝ ∗ C ∨ ⌜g = true⌝ ∗ snap.defragTmpOwn (config.snapDirOf cfg.DataDir'))) }} := by
  iintro #Hpkg
  obtain ⟨h1, h2, h3, h4, h5, h6, hpos, hbl, h7, h8, h9, h10, hso, h11, h12, hvot, h13, h14, h16⟩ := Hp
  have hc := h cfg U γ id N dir ps σ Hs i L D M a (monoNatAuthOwn γm 1 c) γd (srvImageM γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) Lk Ir rd
    (cond g (snap.defragTmpOwn (config.snapDirOf cfg.DataDir')) C)
    walFilesRT_opens trivial Hvs Hvsb Hpsne Hpsnd
    Hps0 Hidps Hlog hpos hbl Hid HidOk Hdir ⟨h1, h2, h3, h4, h5, h7, h8, h9, h10, h11,
      -- (F12 (A1)) past the boot log the applied prefix is the whole boot log
      by rw [restModelAt_min_full _ _ _ _ (by omega), take_min_full γ.boot _ _ rfl (by omega)]; exact h12,
      by rw [restModelAt_min_full _ _ _ _ (by omega)]; exact hvot,
      by rw [restModelAt_min_full _ _ _ _ (by omega)]; exact h13, h14, h16⟩
    (fun _ => hso)
  ihave Hc := hc $$ Hpkg
  unfold srvFilesRTA
  iintro Himg Hpair %Φ
  ihave Hc2 := Hc $$ Himg Hpair %Φ
  icases Hc2 with #Hc2
  iintro !> ⟨Hzap, Hfg, Hvoff, Hro, Hreg, HMc, Hfiles, Harea, Htp, Hdirs, ⟨%hsd, Hpre, Hγm⟩, Htok, HLB, HIr⟩ HΦ
  -- (F1 option 2, 2026-12-04) the handle (the prefix's or the open one) for `bootstrapSnapshot`, its bare one for the
  -- torn law and the take
  icases snapDirArm_split _ _ _ _ g C $$ Hpre with ⟨#Hh, Hpre⟩
  iapply Hc2 $$ [Hzap Hfg Hvoff Hro Hreg HMc Hfiles Harea Htp Hdirs Htok Hγm Hpre HLB HIr]
  · iframe Hzap Hfg Hvoff Hro Hreg HMc Hfiles Harea Htp Hdirs Htok HLB HIr
    isplitl [Hpre]
    · iexact Hpre
    isplitr
    · iexists (γd, srvImageM γ, fun j => monoNatLbOwn γm (uint.nat j + 1))
      isplitr
      · iintro !>; iexact Hh
      iintro %j' %hj' Hsv Hγm' Hlc
      ihave Htk := srvSnapTake (config.snapDirOf cfg.DataDir') γ γd γm c i σ.base.index' hsd.2 $$ Hh Hγm'
      ihave H := Htk $$ %j' %hj' Hsv Hlc
      iexact H
    iexact Hγm
  inext
  iintro %b %err ⟨Htt, Hb⟩
  iapply HΦ
  iframe Htt
  icases Hb with (%Herr | ⟨%Herr, Hok, HMc, Hγm, #Hsdo, HAll, HC⟩)
  · ileft; ipureintro; exact Herr
  iright
  iframe Hok HMc Hγm Hsdo HAll
  isplitr
  · ipureintro; exact Herr
  iapply snapDirArm_join; iexact HC

/-- (AR-10 graceful, 2026-12-04) **The graceful contract's second case from the core** (the `.snap.db` recovery), as
the crash contract's `recover_of_core`: the counter (at most the WAL's base plus one) the core's held resource, given
back on success. -/
theorem bootstrapRestartContract.recover_of_core [ReceiptBoundLe GF (2 ^ 60)]
    (h : bootstrap.specRestartRecoverT (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ps : List w64)
    (Hvs : γ.vs = ps) (Hvsb : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hpsne : ps ≠ []) (Hpsnd : ps.Nodup) (Hps0 : W64 0 ∉ ps) (Hidps : id ∈ ps) (Hlog : srvBootLogOk ps γ.boot)
    (Hid : id = bootGo.id cfg U) (HidOk : bootGo.idRaftOk cfg U)
    (Hdir : ∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f))
    (σ : StorContents) (Hs : WalHist) (i : w64) (D : backend.Data) (j : w64) (Ls : List EntryModel)
    (Ds : backend.Data) (M : GMap Loc MemStorNamesRec) (R' : IProp GF) (a : WalA GF) (γd γm : GName) (c : Nat) (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool)
    (g : Bool) (C : IProp GF)
    (Hp : uint.nat i < σ.b ∧ uint.nat j = σ.b ∧ (metaIs D (i, metaTermOf D) ∧ mvcc.svKeyOk D) ∧
      walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧ γ.cl.bootLen = γ.boot.length ∧ γ.cl.bootLen ≤ σ.b ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧ N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot Ls).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      -- (#84 (ii), 2026-12-05) and voters (`committed_voters`: the lock invariant's `allVoters` at `Finalize`)
      membership.allVoters (restModel (W64 0) γ.boot Ls).mem ∧
      (clusterVerLogOk Ls ∧
        -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at the log an image of its members
        membership.clusterImageOk (restModel (W64 0) γ.boot Ls).bk (restModel (W64 0) γ.boot Ls).mem) ∧ (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧ D ≠ ∅ ∧
      threadBound GF ≤ backend.rdPoolN) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot j Ls Ds ∧ imageStOk (kvModel γk A) (crevOf γk A) ∧ mvcc.svKeyOk Ds⌝ ∗
      mvcc.api.mvccImage Ds (kvModel γk A) (crevOf γk A) u) -∗
    (⌜j = W64 0⌝ ∨ srvCIPair γ.cl j (metaTermOf Ds)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗ memStorCells M ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Ds R' ∗
        srvRestartDirs cfg.DataDir' ∗
        (⌜γ.snapLoc id = some γd ∧ c ≤ σ.b + 1⌝ ∗
          -- (F1 option 2, 2026-12-04) the prefix's handle (a crash image's) or the open one (a graceful stop's)
          -- (row 6b-2, 2026-12-19) a crash image's pinned handle with the caller's publication `C` (`g = false`),
          -- or a graceful stop's open handle with the defragmentation names (`g = true`)
          (⌜g = false⌝ ∗ snapDirPre (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
              (fun j => monoNatLbOwn γm (uint.nat j + 1)) C ∨
            ⌜g = true⌝ ∗ snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
              (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ snapDirAll γd ∗
              snap.defragTmpOwn (config.snapDirOf cfg.DataDir')) ∗
          monoNatAuthOwn γm 1 c) ∗
        threadTok ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootOkR cfg γ id N dir σ Hs j Ls Ds M b (Lk := Lk) (rd := rd) (Ir := Ir) ∗ R' ∗
          memStorCells M ∗ monoNatAuthOwn γm 1 c ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ snapDirAll γd ∗
          (⌜g = false⌝ ∗ C ∨ ⌜g = true⌝ ∗ snap.defragTmpOwn (config.snapDirOf cfg.DataDir'))) }} := by
  iintro #Hpkg
  obtain ⟨h1, h2, hmeta, h4, h5, hbl, hbb, h6, h7, h8, h9, h10, h11, h12, h13, hvot, h14, h15, h16, h18⟩ := Hp
  have hc := h cfg U γ id N dir ps σ Hs i D j Ls Ds M R' a (monoNatAuthOwn γm 1 c) γd (srvImageM γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) Lk Ir rd
    (cond g (snap.defragTmpOwn (config.snapDirOf cfg.DataDir')) C)
    walFilesRT_opens trivial Hvs Hvsb Hpsne
    Hpsnd Hps0 Hidps Hlog Hid HidOk Hdir hmeta hbl
    ⟨h1, h2, hmeta.1.1, h4, h5, hbb, h6, h7, h8, h9, h10, h11, h12, h13, hvot, h14, h15, h16, h18⟩
  ihave Hc := hc $$ Hpkg
  unfold srvFilesRTA
  iintro HpairD Himg Hpair %Φ
  ihave Hc2 := Hc $$ HpairD Himg Hpair %Φ
  icases Hc2 with #Hc2
  iintro !> ⟨Hzap, Hfg, Hvoff, Hro, Hreg, HMc, Hfiles, Harea, Htp, Hsh, Hdirs, ⟨%hsd, Hpre, Hγm⟩, Htok, HLB, HIr⟩ HΦ
  -- (F1 option 2, 2026-12-04) the handle (the prefix's or the open one) for `bootstrapSnapshot`, its bare one for the
  -- torn law and the take
  icases snapDirArm_split _ _ _ _ g C $$ Hpre with ⟨#Hh, Hpre⟩
  have hc' : c ≤ uint.nat σ.base.index' + 1 := hsd.2
  iapply Hc2 $$ [Hzap Hfg Hvoff Hro Hreg HMc Hfiles Harea Htp Hsh Hdirs Htok Hγm Hpre HLB HIr]
  · iframe Hzap Hfg Hvoff Hro Hreg HMc Hfiles Harea Htp Hsh Hdirs Htok HLB HIr
    isplitl [Hpre]
    · iexact Hpre
    isplitr
    · iexists (γd, srvImageM γ, fun j => monoNatLbOwn γm (uint.nat j + 1))
      isplitr
      · iintro !>; iexact Hh
      iintro %j' %hj' Hsv Hγm' Hlc
      ihave Htk := srvSnapTake (config.snapDirOf cfg.DataDir') γ γd γm c σ.base.index' σ.base.index' hc' $$ Hh Hγm'
      ihave H := Htk $$ %j' [] Hsv Hlc
      · ipureintro; exact ⟨hj'.2, hj'.2⟩
      iexact H
    iexact Hγm
  inext
  iintro %b %err ⟨Htt, Hb⟩
  iapply HΦ
  iframe Htt
  icases Hb with (%Herr | ⟨%Herr, Hok, HR', HMc, Hγm, #Hsdo, HAll, HC⟩)
  · ileft; ipureintro; exact Herr
  iright
  iframe Hok HR' HMc Hγm Hsdo HAll
  isplitr
  · ipureintro; exact Herr
  iapply snapDirArm_join; iexact HC

/-- (AR-10 graceful, 2026-12-04) **The graceful contract from the core**, both cases, for the deployment's names (the
crash contract's `bootstrapCrashContract_of_core`'s premises). The server's link proves `bootstrap.specRestart` from
it (`wp_bootstrapRestartContract`, over `wp_bootstrapRestartBranchT` and `wp_bootstrapRestartRecoverT`). -/
theorem bootstrapRestartContract_of_core [ReceiptBoundLe GF (2 ^ 60)]
    (hk : bootstrap.specRestartBranchT (GF := GF) (hG := hG))
    (hr : bootstrap.specRestartRecoverT (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ps : List w64)
    (Hvs : γ.vs = ps) (Hvsb : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hpsne : ps ≠ []) (Hpsnd : ps.Nodup) (Hps0 : W64 0 ∉ ps) (Hidps : id ∈ ps) (Hlog : srvBootLogOk ps γ.boot)
    (Hid : id = bootGo.id cfg U) (HidOk : bootGo.idRaftOk cfg U)
    (Hdir : ∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
      bootstrapRestartContract cfg U γ id N dir := by
  iintro #Hpkg
  unfold bootstrapRestartContract
  isplitl
  · imodintro
    iintro %σ %Hs %i %L %D %M %a %γd %γm %c %Lk %Ir %rd %g %C %Hp
    iapply (bootstrapRestartContract.kept_of_core hk cfg U γ id N dir ps Hvs Hvsb Hpsne Hpsnd Hps0 Hidps Hlog Hid
      HidOk Hdir σ Hs i L D M a γd γm c Lk Ir rd g C Hp)
    iexact Hpkg
  · imodintro
    iintro %σ %Hs %i %D %j %Ls %Ds %M %R' %a %γd %γm %c %Lk %Ir %rd %g %C %Hp
    iapply (bootstrapRestartContract.recover_of_core hr cfg U γ id N dir ps Hvs Hvsb Hpsne Hpsnd Hps0 Hidps Hlog Hid
      HidOk Hdir σ Hs i D j Ls Ds M R' a γd γm c Lk Ir rd g C Hp)
    iexact Hpkg

end spec

end EtcdGrove
end Perennial
