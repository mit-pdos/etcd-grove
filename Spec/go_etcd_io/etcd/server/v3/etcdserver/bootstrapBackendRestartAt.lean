/-
(bootstrap restart S5, 2026-12-03, seventh session; `notes/bootstrap-restart-s5.md`, "The torn arm") **`bootstrapBackend`'s
restart arm at a form `Fw` of the WAL's files**: `bootstrapBackend.spec`'s `haveWAL = true` case with `Fw a id cid σ
Hs` in place of `walFilesR a id cid σ Hs` (pre and post), everything else as there.

At `Fw := walFilesR` (nothing purged, not torn) it is `bootstrapBackend.spec`'s restart arm
(`bootstrapBackend.specRestartAt_R`). At `Fw := walFilesRT` (maybe torn: what the crash contract's files are) it is
**the torn arm's obligation** of `bootstrap`'s restart (`bootstrapBackend.tornObl`): the one step of the restart that
needs the files not torn is `bootstrapBackend`'s `recoverSnapshot` (on a torn incarnation
`ValidSnapshotEntries`' list is any list, so the recovery branch may be taken at a pair above the backend's index
with no `.snap.db` held; `RestartSnaps.lean`'s header). Not a hypothesis of any linked result: the restart's core
(`bootstrap.specRestartBranch`) is stated for every `Fw` below `walFilesRT` with this spec. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- See the file header. -/
abbrev bootstrapBackend.specRestartAt (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster)
    (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp) (D : backend.Data) (m0 : MetaCI)
    (Ds : backend.Data) (ms : MetaCI) (R' : IProp GF),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos cl ∗
      ⌜a.dir = cfg.DedicatedWALDir' ∧ a.dir ≠ [] ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧
        Fs.PathFits a.dir ∧ (uint.Z m0.1 < uint.Z σ.base.index' → storage.snapOpensOk) ∧ metaIs D m0 ∧
        ms.1 = σ.base.index' ∧ (uint.Z m0.1 < uint.Z σ.base.index' → metaIs Ds ms)⌝ ∗
      backend.fileHolds (config.backendPathOf cfg.DataDir') D ∗
      (⌜m0.1 = W64 0⌝ ∨ □ srvCIPair cl m0.1 m0.2) ∗
      Fw a id cid σ Hs ∗ walAreaHeld a qp ∗
      (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
        snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R') ∗
      □ (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗ ⌜ms.1 = W64 0⌝ ∨ □ srvCIPair cl ms.1 ms.2) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      ⌜err ≠ GoInterface.nil⌝ ∨
      (⌜err = GoInterface.nil⌝ ∗ walAreaHeld a qp ∗ Fw a id cid σ Hs ∗
        ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data),
          bkl ↦ bk ∗ ⌜(bk.beExist' = false → D = ∅) ∧ bootBackendDataR γA Dn⌝ ∗
          (∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1)
            ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) ∗
          bootBackendRowsR cfg bk γA cil d cl ∗ bootBackendNew cl N γA d Dn ∗ backend.wbTok d.γB ∗
          ((⌜uint.Z σ.base.index' ≤ uint.Z m0.1 ∧ Dn = D ∧ γA.m0 = m0⌝ ∗
              (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
                snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R')) ∨
           (⌜uint.Z m0.1 < uint.Z σ.base.index' ∧ Dn = Ds ∧ γA.m0 = ms⌝ ∗ R' ∗
              renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index')
                (config.backendPathOf cfg.DataDir')))) }}

/-- **The non-torn restart arm is `bootstrapBackend.spec`'s.** -/
theorem bootstrapBackend.specRestartAt_R (h : bootstrapBackend.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specRestartAt (GF := GF) (hG := hG) walFilesR := by
  intro _ _ cfg N cl a id cid σ Hs qp D m0 Ds ms R' h1 h2 h3 h4
  exact h cfg true (some ⟨a, id, cid, σ, Hs, qp, D, m0, Ds, ms, R'⟩) N cl h1 h2 h3 h4

/-- **The torn arm's obligation** (see the file header): `bootstrapBackend`'s restart arm on files that may be torn.
Not proved; what is left of the crash contract's case 1 besides its WAL area's facts
(`notes/bootstrap-restart-s5.md`, the seventh session's handoff).

**False of Go as stated; nothing may discharge it** (S6's inventory, 2026-12-03, #50 7372079009,
`notes/bootstrap-restart-s6.md`): a received snapshot at `j` above the commit is saved (`SaveSnapshot`, synced), the
next `Save` (commit ≥ `j`) is torn; on restart `ValidSnapshotEntries` keeps `j`, `recoverSnapshot` renames
`<j>.snap.db` onto `db`, and `bootstrapBackend` succeeds with the snapshot at `j`, not at `σ.base` as this post says
(the restart then `Fatal`s in `openWALFromSnapshot`: a safe run, so the crash contract is not refuted). Until S6
restates it (P1: a torn success case at a dangling pair; approved, #50 7372090987), `wp_bootstrapCrashContract`,
proved over it, says nothing about torn crashes. (S6) Its replacement for the crash contract's case 1 is
`bootstrapBackend.specRestartT` (`bootstrapBackendRestartT.lean`, proved), which the core takes at P3; until then both
cases still take this hypothesis, and case 2 keeps it until its handle is decided (F2). -/
abbrev bootstrapBackend.tornObl : Prop := bootstrapBackend.specRestartAt (GF := GF) (hG := hG) walFilesRT

end spec

end EtcdGrove
end Perennial
