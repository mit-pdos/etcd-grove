/-
Proof of the spec of the same name (the auth plan's S4, 2026-10-24). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__commitRevision
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__Revision
public import Proof.ReceiptTactics

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- The one operation commitRevision needs from the held batch transaction. -/
def auth.saveRevisionOp (ti : GoInterfaceOk) (Lk : AuthState → IProp GF → IProp GF)
    (RbA : AuthState → AuthWr → IProp GF) : IProp GF :=
  iprop(□ (∀ (st : AuthState) (X : IProp GF) (rev : w64),
    {{ Lk st X ∗ ⧗ 1 ∗ RbA st (.saveRev rev) }}
      (App (Val #(methods ti.ty go!"UnsafeSaveAuthRevision" ti.v)) (Val #rev))
    {{ RET #(); Lk { st with revision := uint.nat rev } X }}))

instance auth.saveRevisionOp_persistent (ti : GoInterfaceOk) (Lk : AuthState → IProp GF → IProp GF)
    (RbA : AuthState → AuthWr → IProp GF) : Persistent (saveRevisionOp ti Lk RbA) := by
  unfold saveRevisionOp; infer_instance

/-- Updating the in-memory revision and saving it only need the current
session. The caller decides when to close the batch and return its resources. -/
theorem auth.authStore.commitRevision.wp_proofSave
    (h_Revision : auth.authStore.Revision.spec (GF := GF) (hG := hG)) :
    ∀ (st : Loc) (R : IProp GF) (M : AuthMode)
    (ti : GoInterfaceOk) (Lk : AuthState → IProp GF → IProp GF)
    (sta : AuthState) (X : IProp GF)
    (hs : List AuthState) (st0 : AuthState)
    (RbA : AuthState → AuthWr → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      saveRevisionOp ti Lk RbA ∗ Lk sta X ∗ authOwnF M hs ∗ capNext M hs (bump sta) ∗
      saveRevRb RbA M sta ∗
      ⌜histLast M hs st0 ∧ sta.revision = st0.revision ∧ sta.revision + 1 < 2 ^ 64 ∧
        (M.isOn = true → M ≠ .any → permKeysOk sta) ∧ (M.isOn = false → M ≠ .any → sta.enabled = false)⌝ }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"commitRevision"))
      (Val #(GoInterface.ok ti)))
  {{ RET #(); ∃ rev : Nat, ⌜revAfter M sta rev⌝ ∗ Lk { sta with revision := rev } X ∗
      authOwnF M (hs ++ [bump sta]) }} := by
  intro st R M ti Lk sta X hs st0 RbA
  wp_start as ⟨#Hinv, #Hlk, HLk, Hown, #Hcap, #HRb, %Hp⟩
  obtain ⟨Hlast, Hsrev, Hfit, Hk, Hoff⟩ := Hp
  ihave #Hatomic : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  ihave #Hinv' := Hinv
  iunfold authInv at Hinv'
  icases Hinv' with ⟨%Hst, #Hrevinv, -⟩
  iunfold saveRevisionOp at Hlk
  wp_auto
  wp_apply_core sync.atomic.wp_AddUint64 $$ [] [-Hatomic]
  · iexact Hatomic
  iinv Hrevinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iunfold revInv at Hi
  icases Hi with ⟨%r, Hr, -, Hc, Hf⟩
  iexists r
  iframe Hr
  iintro Hr
  -- the atomic's old value is the latest state's revision (`on γa`); the step's state appended
  ihave H := revCur_agree M hs r $$ Hown Hc
  icases H with ⟨Hown, Hc, %Hagree⟩
  have hr' : M ≠ .any → uint.nat (r + W64 1) = (bump sta).revision := by
    intro h2
    have := Hagree st0 Hlast h2
    simp only [bump]
    rw [← Hsrev] at this
    word
  imod (authOwnF_revCur_append M hs (bump sta) r (r + W64 1) Hk (fun h =>
      Hoff h (by intro e; subst e; cases h)) hr') $$ Hown Hc Hcap with ⟨Hown, Hc, #Hv⟩
  imod (authOwnF_revFresh M (hs ++ [bump sta]) (bump sta) r (r + W64 1)
    (fun _ _ => by simp) hr') $$ Hown Hf with ⟨Hown, Hf⟩
  imod Hmask with -
  imod Hclose $$ [Hr Hc Hf] with -
  · inext; iunfold revInv; iexists (r + W64 1); iframe Hr Hc Hf; iexact Hv
  imodintro
  wp_auto
  icases (authOwnF_split M (hs ++ [bump sta])).1 $$ Hown with ⟨Hown, Hsh⟩
  ihave Hown' : authOwnOpt M (some (hs ++ [bump sta])) $$ [Hown]
  · rw [authOwnOpt_some]; iexact Hown
  wp_apply +noauto (h_Revision st R M (some (hs ++ [bump sta]))) $$ [$Hinv $Hown'] as %x ⟨Hown', -, %Hx⟩
  simp only [authOwnOpt_some]
  ihave Hown' := (authOwnF_split M (hs ++ [bump sta])).2 $$ [Hown' Hsh]
  · iframe Hown' Hsh
  have hrev : revAfter M sta (uint.nat x) := by
    cases M with
    | on γa =>
      simp only [revAfter]
      have := Hx (hs ++ [bump sta]) (bump sta) rfl (by simp [histLast]) (by intro h; cases h)
      rw [this]; rfl
    | offN γo =>
      simp only [revAfter]
      have hl : histLast (.offN γo) (hs ++ [bump sta]) (bump sta) := by
        refine ⟨Hoff rfl (by intro h; cases h), fun l hl => ?_⟩
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at hl
        subst hl; rfl
      have := Hx (hs ++ [bump sta]) (bump sta) rfl hl (by intro h; cases h)
      rw [this]; rfl
    | any => trivial
  wp_take_receipt as Hrc
  iunfold saveRevRb at HRb
  ihave #HRbx := HRb $$ %x %hrev
  wp_bind (App (Val #(methods ti.ty go!"UnsafeSaveAuthRevision" ti.v)) (Val #x))
  iapply Hlk $$ %sta %X %x [$HLk $Hrc $HRbx]
  inext
  iintro HLk
  wp_auto
  iapply HΦ
  iexists (uint.nat x)
  iframe HLk Hown'
  ipureintro
  exact hrev

theorem auth.authStore.commitRevision.wp_proof
    (h_Revision : auth.authStore.Revision.spec (GF := GF) (hG := hG)) :
    auth.authStore.commitRevision.spec (GF := GF) (hG := hG) := by
  intro st R M P f T Wb ti Lk Sw sta X hs st0 BL RbA
  iintro %Φ ⟨#Hpkg, #Hinv, #Hlk, HLk, Hown, #Hcap, #HRb, %Hp⟩ HΦ
  iunfold authBatchTxLk at Hlk
  icases Hlk with ⟨-, -, -, -, -, -, -, #HSaveRev, -⟩
  iapply (auth.authStore.commitRevision.wp_proofSave h_Revision st R M ti Lk sta X hs st0 RbA)
    $$ %Φ [$Hpkg $Hinv $HLk $Hown $Hcap $HRb] HΦ
  isplitr
  · iunfold saveRevisionOp; iexact HSaveRev
  ipureintro; exact Hp

end proof

end EtcdGrove
end Perennial
