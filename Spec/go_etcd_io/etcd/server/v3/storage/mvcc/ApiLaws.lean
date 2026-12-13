/-
**Laws of the API's vocabulary** (mvccfull's Probe, 2026-11-09, the unfold list): what a client of
`Restore` and of the lessor's range deleter used to get by unfolding `hookRun` and `mvccDeleter`. In
a module of its own, so that adding them leaves `Api` (and its importers) as they were.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc
namespace api

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section hookLaws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- (D67 step 3b) **A hook's run from its plain triple**, at any lent read `BL` (framed through): for a hook that
does not read. -/
theorem hookRun_of_triple (P : IProp GF) (f : GoFunc) (Pre Q : IProp GF)
    (BL : Loc → backend.RView → IProp GF) (hf : f ≠ func.nil) :
    iprop(□ {{ P ∗ Pre }} (App (Val #f) (Val #())) {{ RET #(); Q }}) ⊢ hookRun P f Pre Q BL := by
  unfold hookRun; rw [if_neg hf]
  iintro #H !> %rtx %rv !> %Φ ⟨HP, Hpre, HR⟩ HΦ
  iapply H $$ [HP Hpre]
  · iframe
  inext
  iintro HQ
  iapply HΦ
  iframe

/-- (D67 step 3b) **A hook's run at the default `BL` is its plain triple.** -/
theorem hookRun_triple (P : IProp GF) (f : GoFunc) (Pre Q : IProp GF) (hf : f ≠ func.nil) :
    hookRun P f Pre Q ⊢ iprop(□ {{ P ∗ Pre }} (App (Val #f) (Val #())) {{ RET #(); Q }}) := by
  unfold hookRun; rw [if_neg hf]
  iintro #H !> %Φ !> ⟨HP, Hpre⟩ HΦ
  iapply H $$ %Loc.null %((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf)) [HP Hpre]
  · iframe
  inext
  iintro ⟨HQ, -⟩
  iapply HΦ $$ HQ

/-- (D67 step 3b) **A hook's run, not `nil`, is its lent triple.** -/
theorem hookRun_some (P : IProp GF) (f : GoFunc) (Pre Q : IProp GF) (BL : Loc → backend.RView → IProp GF)
    (hf : f ≠ func.nil) :
    hookRun P f Pre Q BL = iprop(□ ∀ (rtx : Loc) (rv : backend.RView), {{ P ∗ Pre ∗ BL rtx rv }}
      (App (Val #f) (Val #())) {{ RET #(); Q ∗ BL rtx rv }}) := by
  unfold hookRun; rw [if_neg hf]

/-- (D67 step 3b) **A hook's run, not `nil`, gives its lent triple** (the arm `LockInsideApply` takes, at
`BL := backend.rtHeldBL` of the locked backend). -/
theorem hookRun_lent (P : IProp GF) (f : GoFunc) (Pre Q : IProp GF) (BL : Loc → backend.RView → IProp GF)
    (hf : f ≠ func.nil) :
    hookRun P f Pre Q BL ⊢ iprop(□ ∀ (rtx : Loc) (rv : backend.RView), {{ P ∗ Pre ∗ BL rtx rv }}
      (App (Val #f) (Val #())) {{ RET #(); Q ∗ BL rtx rv }}) := by
  rw [hookRun_some P f Pre Q BL hf]

/-- (D67 step 3b) **A hook's run at the default lends any read** (the hook does not read: framed through; `nil`
ignores `BL`). For the boundary of a caller not yet ported to the real read. -/
theorem hookRun_lend (P : IProp GF) (f : GoFunc) (Pre Q : IProp GF) (BL : Loc → backend.RView → IProp GF) :
    hookRun P f Pre Q ⊢ hookRun P f Pre Q BL := by
  by_cases hf : f = func.nil
  · unfold hookRun; rw [if_pos hf, if_pos hf]
  · iintro H
    ihave H := hookRun_triple P f Pre Q hf $$ H
    iapply hookRun_of_triple P f Pre Q BL hf $$ H

end hookLaws

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **With no hook, the hook's run is the caller's view shift.** -/
theorem hookRun_nil (P Pre Q : IProp GF) {BL : Loc → backend.RView → IProp GF} :
    hookRun P func.nil Pre Q BL ⊣⊢ iprop(P ∗ Pre ={⊤}=∗ Q) := by
  unfold hookRun; simp only [↓reduceIte]; exact .rfl

instance mvccDeleter_persistent (rd : GoFunc) (γ : MvccName) :
    Persistent (mvccDeleter (GF := GF) rd γ) := by
  unfold mvccDeleter; infer_instance

/-- **A range deleter from its triple**: `rd`, not `nil`, writes as the store's `Write` does. -/
theorem mvccDeleter_intro (rd : GoFunc) (γ : MvccName) :
    iprop(⌜rd ≠ func.nil⌝ ∗ □ ∀ (q : Qp) (B : MvccStorage) (P Pre Q : IProp GF) (f : GoFunc)
        (R : MvccState → IProp GF),
      {{ mvccReaders γ 1 ∗ mvccBackend γ q B P ∗ hookIs B f ∗ Pre ∗ hookRun P f Pre Q (storageBL B) ∗
          AU <{ ∃∃ (σ : MvccState), mvccState γ σ }> @ ⊤ \ ↑mvccN, ∅
            <{ ⌜σ.pending = none⌝ ∗ mvccState γ σ, COMM R σ }> }}
        (App (Val #rd) (Val #()))
      {{ (t : GoInterface), RET #t; mvccBackend γ q B P ∗
          (∃ (trace : Loc) (σ : MvccState), mvccTxn t γ trace (.write σ []) ∗ R σ) ∗ Q }}) ⊢
    mvccDeleter rd γ := by
  unfold mvccDeleter; exact .rfl

end laws

end api
end mvcc
end EtcdGrove
end Perennial
