/-
(bootstrap restart S5, 2026-12-03, eighth session; #34's restart plan, `notes/bootstrap-restart-s5.md`, the Handoff)
**`bootstrap(cfg)` at a crash restart whose backend is at or above the WAL's base** (`bootstrapCrashContract`'s first
case), for a form `Fw` of the WAL's files: the core the crash contract's first case is assembled from. Not a separate
Go function: `bootstrap`'s `haveWAL` branch (`bootstrap.go:53-160` at the etcd pin), stated so that only
`bootstrapBackend` (`bootstrapBackend.specRestartAt Fw`, a binder of the proof) depends on the files' form: the other
callees take the files nothing purged, maybe torn (`walFilesRT`, which `Fw` must open to, and close back from at the
same incarnation for the probes before `bootstrapBackend`: `walFilesOpens Fw`, which `walFilesRT` and `walFilesR` meet). The crash contract's
first case is its instance at `Fw := walFilesRT` with `bootstrapBackend.tornObl`; the graceful restart's at
`walFilesR`.

The statement is the crash contract's first case, word for word, with `srvFilesRTA`'s files at `Fw`, its premises
those of the interim law `bootstrapCrashContract.law` (`CrashInterim.lean`) on the raft names, stated from the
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

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- See the file header. -/
abbrev bootstrap.specRestartBranchAt (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) : Prop :=
  ∀ [ReceiptBoundLe GF (2 ^ 60)] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ps : List w64)
    (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel) (D : backend.Data)
    (M : GMap Loc MemStorNamesRec) (a : WalA GF),
    -- the files' form opens to the files nothing purged, maybe torn, and closes back at the same incarnation
    walFilesOpens Fw →
    -- the interim law's premises on the raft names
    γ.vs = ps → γ.vs = bootGo.ps U cfg.InitialClusterToken' →
    ps ≠ [] → ps.Nodup → W64 0 ∉ ps → id ∈ ps → srvBootLogOk ps γ.boot →
    -- (G13, tenth session; reported, see the file header) the cluster's bootstrap log is not empty
    0 < γ.cl.bootLen →
    id = bootGo.id cfg U → bootGo.idRaftOk cfg U →
    (∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) →
    -- the crash contract's first case
    σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧ γ.cl.bootLen ≤ uint.nat i ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot L).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      clusterVerLogOk L ∧ (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧ M = ∅ ∧
      threadBound GF ≤ backend.rdPoolN →
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot i L D ∧ imageStOk (kvModel γk A) (crevOf γk A)⌝ ∗
      mvcc.api.mvccImage D (kvModel γk A) (crevOf γk A) u) -∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗
        ((∃ cid : w64, ⌜a.dir = srvWalDirOf cfg.DataDir'⌝ ∗ Fw a id cid σ Hs) ∗
          backend.fileHolds (config.backendPathOf cfg.DataDir') D) ∗
        (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        srvRestartDirs cfg.DataDir' ∗
        (∃ (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF),
          snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm) ∗
        threadTok }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootOkR cfg γ id N dir σ Hs i L D M b) }}

/-- **The core at the files not torn** (`walFilesR`): the instance the server's link proves from
`bootstrapBackend.spec` (`bootstrapBackend.specRestartAt_R`). -/
abbrev bootstrap.specRestartBranch : Prop := bootstrap.specRestartBranchAt (GF := GF) (hG := hG) walFilesR

/-- (bootstrap restart S5, 2026-12-03, eleventh session) **`bootstrap(cfg)` at a crash restart whose backend is behind
the WAL's base** (`bootstrapCrashContract`'s second case, the `.snap.db` recovery: `uint.nat i < σ.b = uint.nat j`),
for a form `Fw` of the WAL's files, as `bootstrap.specRestartBranchAt` for the first case: `bootstrapBackend`
(`bootstrapBackend.specRestartAt Fw`) takes its recovery arm (`recoverSnapshot` opens `<j>.snap.db` in place of the
backend), the rest at `(σ, j, Ls, Ds)`.

The statement is the crash contract's second case, word for word, with `srvFilesRTA`'s files at `Fw` and the interim
law's premises on the raft names (as the first case's core), and **two premises beyond the contract's (G14,
reported)**: the old backend's meta keys well formed at the stored term (`metaIs D (i, metaTermOf D)`, which implies
the contract's `dget … ciKeyBytes = encMeta i`) and its stored pair committed or its index `0` (`⌜i = 0⌝ ∨ srvCIPair
γ.cl i (metaTermOf D)`). `bootstrapBackend` opens the old backend before `recoverSnapshot` replaces it, and its spec
takes both for the data it opens (the open's hooks keep `metaTMR`, and `UnsafeReadConsistentIndex` panics on a term
value shorter than 8 bytes); the contract's second case gives only the consistent index of `D`. The crash image has
both (`srvCrashImageAt`: `imageRestAt … i … D` and its pair row). No `0 < γ.cl.bootLen` (G13): `i < σ.b ≤ σ.commit`
makes the commit positive. Proved in `Proof/.../bootstrapRestartBranch.lean`. -/
abbrev bootstrap.specRestartRecoverAt (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) : Prop :=
  ∀ [ReceiptBoundLe GF (2 ^ 60)] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ps : List w64)
    (σ : StorContents) (Hs : WalHist) (i : w64) (D : backend.Data) (j : w64) (Ls : List EntryModel)
    (Ds : backend.Data) (M : GMap Loc MemStorNamesRec) (R' : IProp GF) (a : WalA GF),
    walFilesOpens Fw →
    -- the interim law's premises on the raft names
    γ.vs = ps → γ.vs = bootGo.ps U cfg.InitialClusterToken' →
    ps ≠ [] → ps.Nodup → W64 0 ∉ ps → id ∈ ps → srvBootLogOk ps γ.boot →
    id = bootGo.id cfg U → bootGo.idRaftOk cfg U →
    (∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) →
    -- (G14, eleventh session; reported, see the docstring) the old backend's meta keys at its stored term
    metaIs D (i, metaTermOf D) →
    -- the crash contract's second case
    uint.nat i < σ.b ∧ uint.nat j = σ.b ∧
      backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta i ∧
      walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧ N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot Ls).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      clusterVerLogOk Ls ∧ (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧ D ≠ ∅ ∧ M = ∅ ∧
      threadBound GF ≤ backend.rdPoolN →
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    -- (G14) the old backend's stored pair
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot j Ls Ds ∧ imageStOk (kvModel γk A) (crevOf γk A)⌝ ∗
      mvcc.api.mvccImage Ds (kvModel γk A) (crevOf γk A) u) -∗
    (⌜j = W64 0⌝ ∨ srvCIPair γ.cl j (metaTermOf Ds)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗
        ((∃ cid : w64, ⌜a.dir = srvWalDirOf cfg.DataDir'⌝ ∗ Fw a id cid σ Hs) ∗
          backend.fileHolds (config.backendPathOf cfg.DataDir') D) ∗
        (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Ds R' ∗
        srvRestartDirs cfg.DataDir' ∗
        (∃ (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF),
          snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm) ∗
        threadTok }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootOkR cfg γ id N dir σ Hs j Ls Ds M b ∗ R') }}

/-- **The core's first case at the files maybe torn** (`walFilesRT`, the crash contract's files): the server's link
proves it from `bootstrapBackend.tornObl`, an explicit hypothesis (the torn arm's obligation, (W)/(S)'s). -/
abbrev bootstrap.specRestartBranchT : Prop := bootstrap.specRestartBranchAt (GF := GF) (hG := hG) walFilesRT

/-- **The core's second case at the files not torn** (`walFilesR`), from `bootstrapBackend.spec`. -/
abbrev bootstrap.specRestartRecover : Prop := bootstrap.specRestartRecoverAt (GF := GF) (hG := hG) walFilesR

/-- **The core's second case at the files maybe torn** (`walFilesRT`), from `bootstrapBackend.tornObl`. -/
abbrev bootstrap.specRestartRecoverT : Prop := bootstrap.specRestartRecoverAt (GF := GF) (hG := hG) walFilesRT

/-- (bootstrap restart S5, 2026-12-03, eleventh session) **The crash contract's first case from the core** at the
crash contract's files (`walFilesRT`): for the deployment's names (the interim law `bootstrapCrashContract.law`'s
premises), from the package's initialization (as `bootstrap.specRestart`) and `[ReceiptBoundLe GF (2 ^ 60)]` (A3).
The contract's G13 conjunct (`0 < γ.cl.bootLen`) is the core's extra premise; `srvFilesRTA` unfolds to the core's
files at `walFilesRT`. With the server link's `wp_bootstrapRestartBranchT` (over `bootstrapBackend.tornObl`), this is
the first case of `bootstrapCrashContract`; the second (`bootstrapCrashContract.recover`) waits for G14
(`notes/bootstrap-restart-s5.md`). -/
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
  iintro %σ %Hs %i %L %D %M %a %Hp
  obtain ⟨h1, h2, h3, h4, h5, h6, hpos, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := Hp
  have hc := h cfg U γ id N dir ps σ Hs i L D M a walFilesRT_opens Hvs Hvsb Hpsne Hpsnd Hps0 Hidps Hlog hpos Hid
    HidOk Hdir ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  ihave Hc := hc $$ Hpkg
  unfold srvFilesRTA
  iexact Hc

end spec

end EtcdGrove
end Perennial
