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

theorem auth.authStore.commitRevision.wp_proof
    (h_Revision : auth.authStore.Revision.spec (GF := GF) (hG := hG)) :
    auth.authStore.commitRevision.spec (GF := GF) (hG := hG) := by
  intro st R M P f T Wb ti Lk Sw sta X hs st0 BL RbA
  wp_start as ⟨#Hinv, #Hlk, HLk, Hown, #Hcap, #HRb, %Hp⟩
  obtain ⟨Hlast, Hsrev, Hfit, Hk, Hoff⟩ := Hp
  ihave #Hatomic : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  ihave #Hinv' := Hinv
  iunfold authInv at Hinv'
  icases Hinv' with ⟨%Hst, #Hrevinv, -⟩
  ihave #Hlk' := Hlk
  iunfold authBatchTxLk at Hlk'
  icases Hlk' with ⟨-, -, -, -, -, -, -, #HSaveRev, -⟩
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
  iapply HSaveRev $$ %sta %X %x [$HLk $Hrc $HRbx]
  inext
  iintro HLk
  wp_auto
  iapply HΦ
  iexists (uint.nat x)
  iframe HLk Hown'
  ipureintro
  exact hrev

end proof

end EtcdGrove
end Perennial
