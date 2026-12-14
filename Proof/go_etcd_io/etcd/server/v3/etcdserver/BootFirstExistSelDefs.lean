/- Lean-first (no Rocq counterpart).
I-B, I-F, I-L. **Selected-owner first-start `bootstrapBackend(cfg, false)` contract**
(`bootstrapBackend.specFirstExistSel`, twin of `bootstrapBackend.specFirstExist` in `BootFirstExistLaws.lean`):
* `mf : ApplyNames → ApplyPhys → BModeF` depends on the freshly allocated `(γ0, π0)` before open (for `pendingMd`).
* Uses `storage.OpenBackend.specIn` (passing `∃ path, γB.db.ns = dbNs path` to `kbIcMR`) and `bootOpenLawRP`.
* Uses `consistentIndex.SetBackend.specNC` with a caller-supplied `SwapAu0` trading `dghostVar π0.wr 1 false`
  (deposited in `mf`'s `KB` during open) for `ghostVar γ0.cur (1/4) (futPhys π0 γB)`, leaving
  `bootBackendRowsQ ... (1/4)`.
* Exposes `γ0`, `π0`, and `γA = γ0.withPh (futPhys π0 d.γB)` in the postcondition so the caller can construct
  `selectedWriterB` and `selectedRunCode` at the actual returned `γA`.
* Returns `£ 1 ∗ £ 1` (from `wp_apply (lc := 3) wp_with_defer`, spending `£ 1` in open and keeping `£ 2` for
  the fresh `.ropen → .running` sync + `runPinB` deposit).
Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFirstExistLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootOpenLaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetBackendNC

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

section firstExistSel
open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-B, I-F, I-L. **Selected-owner first-start `bootstrapBackend(cfg, false)` contract**:
uses `OpenBackend.specIn` (`bootOpenLawRP`), `SetBackend.specNC` with caller-supplied `SwapAu0`,
returns `bootBackendRowsQ ... (1/4)`, exposes `γ0`, `π0`, `γA = γ0.withPh (futPhys π0 d.γB)`,
and returns two later credits (`£ 1 ∗ £ 1`). -/
abbrev bootstrapBackend.specFirstExistSel (E_swap : CoPset) (rd : Bool) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat)
    (cl : Cluster)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (HkOk : (backend.BNames → backend.Data → IProp GF) → Prop)
    (Fx : IProp GF)
    (mf : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF)
    (D0 : backend.Data)
    (Qc0 Qo0 Qs0 Qo0Out Qs0Out : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (xb : Prop),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  bootQMono Q →
  ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; Fx ∗ ⌜(b = false → D0 = ∅) ∧ (b = true → xb)⌝ }}) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      srvTermPos cl ∗
      (⌜bkImage.bkPreImage D0⌝ ∗ Fx ∗
        (Fx -∗ £ 1 -∗ ∀ (γ0 : ApplyNames) (π0 : ApplyPhys),
          inv applyN (consInv γ0 TRow.triv Lk) -∗
          ghostVar γ0.cur (1 : Qp).half γ0.ph -∗
          dghostVar π0.wr (DFrac.own 1) false -∗
          ∀ (P : backend.BParams) (W Pk : backend.BNames → IProp GF),
            backend.newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0
              (Qc0 γ0 π0) (Qo0 γ0 π0) P W Pk (mf γ0 π0)) ∗
        bootOpenLawRP cl (bootP (storage.openLimit cfg)) mf D0 Lk Ir Q Pr HkOk ∗
        (∀ γB : backend.BNames, Q γB (W64 0)) ∗
        (∀ γ0 π0, bootSyncLaw (mf γ0 π0) (Qo0 γ0 π0) (Qs0 γ0 π0)) ∗
        □ (∀ (γ0 : ApplyNames) (π0 : ApplyPhys) (γB : backend.BNames) (io : Fs.Ino) (gx : GName)
            (Hk : backend.BNames → backend.Data → IProp GF) (b : Bool),
          inv applyN (consInv γ0 TRow.triv Lk) -∗
          storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
            (fun _ => mvcc.api.mvccW gx)
            (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
              (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
            cfg.UnsafeNoFsync' (bootQoS b (Qo0 γ0 π0) (Qs0 γ0 π0)) io (mf γ0 π0)
            (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk -∗
          ghostVar γ0.st (1 : Qp).half (⟨W64 0, W64 0, W64 0, false⟩ : ApplyState) -∗
          |NC={⊤ \ ↑ciN, E_swap}=>
            applyThread γ0 ⟨W64 0, W64 0, W64 0, false⟩ ∗ dghostVar π0.wr (DFrac.own 1) false ∗
            (ghostVar γ0.cur (1 : Qp).half.half (futPhys π0 γB) ={E_swap, ⊤ \ ↑ciN}=∗
              storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
                (fun _ => mvcc.api.mvccW gx)
                (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
                  (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
                cfg.UnsafeNoFsync' (bootQoS b (Qo0Out γ0 π0) (Qs0Out γ0 π0)) io (mf γ0 π0)
                (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk))) ∗
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        ⌜err ≠ GoInterface.nil ∧ xb⌝ ∨
        ⌜err = GoInterface.nil⌝ ∗
        ∃ (bk : bootstrappedBackend) (γ0 : ApplyNames) (π0 : ApplyPhys) (γA : ApplyNames)
          (cil : Loc) (d : mvcc.KBReal) (D : backend.Data) (i0 : Fs.Ino)
          (Hk : backend.BNames → backend.Data → IProp GF),
          bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ γA = γ0.withPh (futPhys π0 d.γB) ∧
            d.P = bootP (storage.openLimit cfg) ∧ bootBackendData γA d D
            ∧ (bk.beExist' = false → D0 = ∅) ∧ (bk.beExist' = true → xb)⌝ ∗ ⌜HkOk Hk⌝ ∗
          bootBackendRowsQ cfg bk γA (1 : Qp).half.half cil d cl (Lk := Lk) (rd := rd)
            (Hp := storage.openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
              (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
              (bootQoS bk.beExist' (Qo0Out γ0 π0) (Qs0Out γ0 π0)) i0 (mf γ0 π0)
              (fun _ => Pr γA) (fun _ => Hk d.γB)) ∗
          bootBackendNewM cl N γA d D ((mf γ0 π0).at i0).tagOf (Ir := Ir) (Q := Q) (Pr := Pr γA) (Hk := Hk d.γB) ∗
            backend.wbTok d.γB ∗ £ 1 ∗ £ 1 }}

end firstExistSel

section preImageLemmas
open go_etcd_io.etcd.server.v3.etcdserver

theorem bkPreImage_dgetSel {D : backend.Data} (h : bkImage.bkPreImage D) (n k : GoString) :
    backend.dget D n k = none := by
  rcases h with rfl | rfl
  · rfl
  · unfold backend.dget; rw [GMap.lookup_insert_eq_iff]; split <;> rfl

theorem bkPreImage_lookupSel {D : backend.Data} (h : bkImage.bkPreImage D) (n : GoString) :
    (D.lookup n).getD ∅ = ∅ := by
  rcases h with rfl | rfl
  · rfl
  · rw [GMap.lookup_insert_eq_iff]; split <;> rfl

theorem bkPreImage_metaIsSel {D : backend.Data} (h : bkImage.bkPreImage D) :
    metaIs D (W64 0, W64 0) := by
  unfold metaIs; rw [bkPreImage_dgetSel h, bkPreImage_dgetSel h]; exact ⟨rfl, rfl⟩

theorem bkPreImage_rkSel {D : backend.Data} (h : bkImage.bkPreImage D) :
    metaRaftTermOf D = none := by
  unfold metaRaftTermOf; rw [bkPreImage_dgetSel h]

end preImageLemmas

end EtcdGrove
end Perennial
