/-
(bootstrap restart S6, 2026-12-03, P1: `notes/bootstrap-restart-s6.md`) **`bootstrapBackend`'s restart arm on the crash
contract's files, maybe torn** (`bootstrapBackend.specRestartT`): the torn arm's statement that replaces
`bootstrapBackend.tornObl` (`bootstrapBackendRestartAt.lean`, false of Go as stated) for the crash contract's first case.
Proved: `bootstrapBackend.wp_proofRestartT` (`Proof/.../bootstrapBackendRestartT.lean`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendRestartAt
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.recoverSnapshot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRO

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

/-- (bootstrap restart S6, 2026-12-03, P1: `notes/bootstrap-restart-s6.md`) **`bootstrapBackend`'s restart arm on the
crash contract's files, maybe torn** (`walFilesRT`): `specRestartAt walFilesRT`'s pre and post, with what the torn arm
needs, and the torn outcome.
* Premises: a backend file (`D ≠ ∅`: the torn law reads the opened backend's meta keys), the member's WAL directory
  (`srvWalDirOf`), `storage.snapOpensOk` (a revival's recovery opens a `.snap.db`), and the removal counter's bound
  (`snapRowB2`'s: at most the backend's index plus one, or the files' base index plus one).
* Pre: the member's snapshot directory's handle at a removal counter `γm` (`snapRmM γm`), the counter's authority at
  `c`, and what the directory's images give (`img j Dj`: the file's meta keys at `j`, and the index's pair fact): what
  a revival needs to take the `.snap.db` of a torn newest pair above the backend's index (`snapDir_take`,
  `snapRmM_take`) and make its backend's names. The counter is not given back (it may be raised by the take).
* Post: `specRestartAt walFilesRT`'s, and (the files torn) a backend whose snapshot is at a pair `s` above the files'
  base index, with the files torn: everything after `bootstrapBackend` in the restart refutes it
  (`bootstrapWALFromSnapshot.torn_false`), so the new backend's resources are dropped. -/
abbrev bootstrapBackend.specRestartT : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster)
    (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp) (D : backend.Data) (m0 : MetaCI)
    (Ds : backend.Data) (ms : MetaCI) (R' : IProp GF)
    (γd : GName) (img : w64 → backend.Data → IProp GF) (γm : GName) (c : Nat),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  D ≠ ∅ → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' → storage.snapOpensOk →
  (c ≤ uint.nat m0.1 + 1 ∨ c ≤ uint.nat σ.base.index' + 1) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos cl ∗
      ⌜a.dir = cfg.DedicatedWALDir' ∧ a.dir ≠ [] ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧
        Fs.PathFits a.dir ∧ (uint.Z m0.1 < uint.Z σ.base.index' → storage.snapOpensOk) ∧ metaIs D m0 ∧
        ms.1 = σ.base.index' ∧ (uint.Z m0.1 < uint.Z σ.base.index' → metaIs Ds ms)⌝ ∗
      backend.fileHolds (config.backendPathOf cfg.DataDir') D ∗
      (⌜m0.1 = W64 0⌝ ∨ □ srvCIPair cl m0.1 m0.2) ∗
      walFilesRT a id cid σ Hs ∗ walAreaHeld a qp ∗
      (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
        snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R') ∗
      □ (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗ ⌜ms.1 = W64 0⌝ ∨ □ srvCIPair cl ms.1 ms.2) ∗
      -- (S6) the revival's inputs
      snapDirInvH (config.snapDirOf cfg.DataDir') γd img (snapRmM γm) ∗
      □ (∀ (j : w64) (Dj : backend.Data), img j Dj -∗
        ⌜metaIs Dj (j, metaTermOf Dj)⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair cl j (metaTermOf Dj))) ∗
      monoNatAuthOwn γm 1 c }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      ⌜err ≠ GoInterface.nil⌝ ∨
      (⌜err = GoInterface.nil⌝ ∗ walAreaHeld a qp ∗ walFilesRT a id cid σ Hs ∗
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
                (config.backendPathOf cfg.DataDir')))) ∨
      -- (S6) the files torn: a snapshot at a pair above the files' base index
      (⌜err = GoInterface.nil⌝ ∗ walAreaHeld a qp ∗ walFilesTorn a id cid σ Hs ∗
        ∃ (bk : bootstrappedBackend) (s : w64 × w64), bkl ↦ bk ∗ ⌜uint.Z σ.base.index' < uint.Z s.1⌝ ∗
          ∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some s.1, some s.2, []⟩, []⟩) }}

end spec

end EtcdGrove
end Perennial
