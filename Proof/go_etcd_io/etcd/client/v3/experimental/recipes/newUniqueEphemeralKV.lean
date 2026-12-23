/-
Proof of `Spec/go_etcd_io/etcd/client/v3/experimental/recipes/newUniqueEphemeralKV.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.experimental.recipes.newUniqueEphemeralKV
public import Spec.go_etcd_io.etcd.client.v3.experimental.recipes.newEphemeralKV
public import Perennial.Proof.time
public import Perennial.Proof.fmt.Link
public import Proof.fmt.SprintfPure

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace recipes

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.experimental.recipes go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions]

theorem newUniqueEphemeralKV.wp_proof [HasExt reflectExt] (hNEKV : newEphemeralKV.spec (GF := GF) (hG := hG)) :
    newUniqueEphemeralKV.spec (GF := GF) (hG := hG) := by
  intro s γ client id pfx kp val lo
  wp_start as ⟨Hlt, #Hsess, #Hcl, #Hlo, %Hk⟩
  imod machineClockLb_min with #Hmclk
  ihave Hri : (recipesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hri with ⟨⟨%eK, #HeK, %HeKl⟩, -, -, -⟩
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Herr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  wp_auto
  irename «prefix» => Hprefix
  ihave IH : iprop(∃ (ek0 : Loc) (err0 : GoInterface),
      "Hek" ∷ ek_ptr ↦ ek0 ∗ "Herr0" ∷ err_ptr ↦ err0 ∗ "Hs" ∷ s_ptr ↦ s ∗
      "Hpre" ∷ prefix_ptr ↦ kp ∗ "Hval" ∷ val_ptr ↦ val) $$ [ek err s Hprefix val]
  · iexists _, _
    iframe
  wp_for IH
  wp_apply (time.wp_Now _) $$ [$Hmclk] as %t -
  wp_apply time.Time.wp_UnixNano' t as %x -
  (try wp_auto)
  wp_apply wp_slice_literal
  try (isplitr; (ipureintro; rfl))
  iintro %sla ⟨Hargs, -⟩
  (try wp_auto)
  wp_apply fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"%s/%v"
    [.dir none _root_.Perennial.fmt.verb_s, .lit go!"/", .dir none _root_.Perennial.fmt.verb_v] _ _ _ _ (by fmt_encode) ?fits ?pa
    $$ [$Hfmt $Hargs] as %key ⟨-, %Hkey⟩
  case pa =>
    rw [show sint.nat (W64 (0 + 1)) = 1 by rfl]
    simp only [List.set_cons_succ, List.set_cons_zero]
    exact .str _ _ _ (.int _ _ _ _ (.int64 x) .nil)
  case fits => fmt_fits
  have Hkey' : key = kp ++ go!"/" ++ _root_.Perennial.fmt.decimal (sint.Z x) := by
    simp (config := { decide := true }) [_root_.Perennial.fmt.dirOutFn, Hkey, _root_.Perennial.fmt.render, _root_.Perennial.fmt.decimalPad_zero]
  have Hpk : pfx <+: key := Hk.1.trans (by rw [Hkey', List.append_assoc]; exact List.prefix_append _ _)
  wp_apply hNEKV s γ client id pfx key val lo $$ [$Hlt $Hpkg $Hsess $Hcl $Hlo] as %ek %err ⟨Hlt, Hres⟩
  · ipureintro; exact ⟨Hpk, uniqueKey_length_le x Hk.2.1 Hkey', Hk.2.2⟩
  icases Hres with (⟨%Heq, %kv, %r, #HKV, Hek', #Hr, #Hc, %Hrr⟩ | ⟨#HerrK, %Hek, -⟩ |
    ⟨⟨%Hne, %Hek⟩, #Hce⟩)
  · -- created: break, return it
    subst Heq
    wp_auto
    wp_for_post
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    iexists kv, key, r
    iframe HKV Hek' Hr Hc
    ipureintro
    refine ⟨by rw [Hkey']; exact List.prefix_append _ _, Hrr.1, Hrr.2, x, Hkey'⟩
  · -- `ErrKeyExists`: `errors.Is` holds, try again
    unfold concurrency.isPkgErr
    icases HerrK with ⟨#HerrK, %Hne⟩
    icombine HeK HerrK gives %Heq
    subst Heq
    wp_auto
    wp_apply errors.wp_Is_leaf eK (GoInterface.ok eK) HeKl.2.1 HeKl.2.2
      (fun tii h => by cases h; exact HeKl.1) (errors.treeTyped_pointer eK _ HeKl.1) $$ [$Herr]
    (try wp_auto)
    wp_for_post
    simp only [named]
    iframe
  · -- another error: `errors.Is` may say anything
    obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok e => exact ⟨e, rfl⟩
    iunfold clientErrIs at Hce
    ihave ⟨%S, %M, #Htree, %HS⟩ := Hce $$ %(GoInterface.ok eK)
    wp_auto
    wp_apply errors.wp_Is_tree S M (GoInterface.ok e) (GoInterface.ok eK)
      (fun tii h => by cases h; exact HeKl.1) HS.2.2 $$ [$Herr $Htree] as %b -
    · ipureintro; exact HS.1
    cases b
    · (try wp_auto)
      wp_for_post
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright
      ipureintro; exact ⟨Hne, Hek⟩
    · (try wp_auto)
      wp_for_post
      simp only [named]
      iframe

end proof

end recipes
end EtcdGrove
end Perennial
