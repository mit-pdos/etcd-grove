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
`walFilesR` (a `Prop`, for the server's link). One premise beyond the interim law's, **`0 < γ.cl.bootLen` (G13,
reported)**: the probes (`wal.Exist`, `wal.Unsaved`) answer as a restart needs only on files whose commit is above `0`,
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

end spec

end EtcdGrove
end Perennial
