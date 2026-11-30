/- Lean-first (no Rocq counterpart).
The proof of `compacted` (`Spec/.../k8s/dist/compacted.lean`, K10-39): the type switch (a `.status` view's
`*StatusError` is held, so not nil; a typed-nil pointer's view is `.plain`, whose answer is `false`), then
`IsResourceExpired` on the error, whose answer is the view's; the loop over the events (none on an error) answers
`evsComp`'s `b`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.compacted
public import Spec.k8s_io.apimachinery.pkg.api.errors.IsResourceExpired
public import GeneratedProof.k8s_io.apimachinery.pkg.apis.«meta».v1.chunk3
public import Proof.k8s_io.apimachinery.pkg.api.errors.Checks

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

-- The rest of `compacted` on an error `r.Err' = .ok ii` whose view's answer is `b`, after the type switch:
-- `IsResourceExpired` answers `b`; on `false`, the loop over the (nil) events answers `false`.
set_option hygiene false in
local macro "compacted_tail" : tactic => `(tactic| (
  wp_auto
  simp only [hii]
  wp_auto
  wp_apply wp_IsResourceExpired r.Err' $$ [] as %b' #Hb'
  · iframe #
    iright
    icases Hec with (%hn' | ⟨%w, #Hw, -⟩)
    · cases hn'.1
    · simp only [hii]; iapply apierrors.apiErrAt_ok; iexact Hw
  simp only [hii]
  icases Hec with (%hn' | ⟨%w, #Hw, %hbw⟩)
  · cases hn'.1
  ihave %hbb := Hb' $$ %w Hw
  have hbe : b' = b := by rw [hbw, hbb]; cases w <;> rfl
  subst hbe
  rcases b' with _ | _
  · wp_auto
    rw [hevnil]
    ihave HI : ("i" ∷ i_ptr ↦ W64 0 ∗ "res0" ∷ «$res0_ptr» ↦ zero_val Bool : IProp GF) $$ [i «$res0»]
    · iframe
    wp_for HI
    iapply HΦ
    ipureintro; trivial
  · wp_auto
    iapply HΦ
    ipureintro; trivial))

theorem compacted.wp_proof
    (wp_IsResourceExpired : apierrors.IsResourceExpired.spec (GF := GF) (hG := hG)) :
    compacted.spec (GF := GF) (hG := hG) := by
  intro _ r b
  wp_start as #Hr
  ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apimachinery.pkg.api.errors $$ []
  · iPkgInit
  wp_auto
  iunfold k8s_etcd3.rawComp at Hr
  icases Hr with (⟨%hnil, #Hev⟩ | ⟨#Hec, %hpv, %hevnil⟩)
  · rw [hnil]
    simp only []
    wp_auto
    rw [hnil]
    simp only []
    wp_auto
    iunfold k8s_etcd3.evsComp at Hev
    icases Hev with ⟨%vs, %bs, #Hsl, #Hbs, %hb⟩
    ihave %Hl := ownSlice_len _ _ _ $$ Hsl
    ihave %Hlb := BI.BigSepL2.bigSepL2_length $$ Hbs
    ihave HI : (∃ (j : Nat) (evv : k8s_io.apimachinery.pkg.watch.Event),
        "i" ∷ i_ptr ↦ W64 j ∗ "ev" ∷ ev_ptr ↦ evv ∗ "res0" ∷ «$res0_ptr» ↦ zero_val Bool ∗
        "%Hj" ∷ ⌜j ≤ vs.length ∧ (bs.take j).any id = false⌝ : IProp GF) $$ [i ev «$res0»]
    · iexists 0, _
      iframe
      ipureintro
      simp
    wp_for HI
    obtain ⟨Hj1, Hj2⟩ := Hj
    by_cases hj : j < vs.length
    · have hc : sint.Z (W64 (j : Int)) < sint.Z r.Events'.len := by word
      have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
      have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
      have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
      simp only [decide_eq_true hc, ↓reduceIte]
      (try wp_auto)
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      wp_apply (wp_load_slice_index r.Events' (sint.Z (W64 (j : Int))) vs DFrac.discard vs[j] h0) $$ [] as -
      · iframe #; ipureintro; rw [hsj]; exact List.getElem?_eq_getElem hj
      (try wp_auto)
      have hj' : j < bs.length := Hlb ▸ hj
      ihave #Hc := BI.BigSepL2.bigSepL2_lookup (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hj') $$ Hbs
      iunfold k8s_etcd3.evCompAt at Hc
      icases Hc with (%hca | ⟨%o, #Ho, %hcb⟩ | ⟨%p, %st, %hcc, #Hp⟩)
      · obtain ⟨hty, hcf⟩ := hca
        simp only [k8s_correctness.evError] at hty
        simp only [hty, decide_false, Bool.not_false]
        (try wp_auto)
        wp_for_post
        iframe
        iexists (j + 1), _
        rw [hw]
        iframe
        ipureintro
        refine ⟨hj, ?_⟩
        rw [List.take_add_one, List.getElem?_eq_getElem hj']
        simp [Hj2, hcf]
      · iunfold k8sDeep.deepRep at Ho
        icases Ho with ⟨%po, %hpo, #Hpo⟩
        by_cases hty : vs[j].Type' = k8s_correctness.evError
        · simp only [k8s_correctness.evError] at hty
          simp only [hty, _root_.decide_true, Bool.not_true]
          (try wp_auto)
          rw [hpo]
          (try wp_auto)
          wp_for_post
          iframe
          iexists (j + 1), _
          rw [hw]
          iframe
          ipureintro
          refine ⟨hj, ?_⟩
          rw [List.take_add_one, List.getElem?_eq_getElem hj']
          simp [Hj2, hcb]
        · simp only [k8s_correctness.evError] at hty
          simp only [hty, decide_false, Bool.not_false]
          (try wp_auto)
          wp_for_post
          iframe
          iexists (j + 1), _
          rw [hw]
          iframe
          ipureintro
          refine ⟨hj, ?_⟩
          rw [List.take_add_one, List.getElem?_eq_getElem hj']
          simp [Hj2, hcb]
      · obtain ⟨hty, hob, hcv⟩ := hcc
        ihave %hpn := typedPointsto_not_null _ _ _ $$ Hp
        simp only [k8s_correctness.evError] at hty
        simp only [hty, _root_.decide_true, Bool.not_true]
        (try wp_auto)
        rw [hob]
        (try wp_auto)
        simp only [hpn, decide_false, Bool.not_false]
        (try wp_auto)
        iStructNamedSuffix Hp "_p"
        (try wp_auto)
        by_cases hr : st.Reason' = go!"Expired"
        · simp only [hr, _root_.decide_true]
          (try wp_auto)
          wp_for_post
          have hbt : b = true := by
            rw [hb, List.any_eq_true]
            exact ⟨bs[j], List.getElem_mem hj', by simp [hcv, hr]⟩
          rw [hbt]
          iapply HΦ
          ipureintro; trivial
        · simp only [hr, decide_false]
          (try wp_auto)
          wp_for_post
          iframe
          iexists (j + 1), _
          rw [hw]
          iframe
          ipureintro
          refine ⟨hj, ?_⟩
          rw [List.take_add_one, List.getElem?_eq_getElem hj']
          simp [Hj2, hcv, hr]
    · have hjl : j = vs.length := Nat.le_antisymm Hj1 (Nat.not_lt.1 hj)
      have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z r.Events'.len := by word
      simp only [decide_eq_false hc, Bool.false_eq_true,
        ↓reduceIte]
      subst hjl
      (try wp_auto)
      rw [List.take_of_length_le (Nat.le_of_eq Hlb.symm)] at Hj2
      rw [hb, Hj2]
      iapply HΦ
      ipureintro; trivial
  · iunfold k8s_etcd3.errCompOk at Hec
    ihave %hT : ⌜(r.Err' = GoInterface.nil → b = false) ∧
        ∀ ii : GoInterfaceOk, r.Err' = .ok ii →
          (ii.ty = go.GoType.PointerType k8s_io.apimachinery.pkg.api.errors.StatusError.ty →
            ∃ l : Loc, ii.v = #l ∧ l ≠ null) ∧ (ii.ty = k8s_etcd3.seTy → b = false)⌝ $$ [Hec]
    · icases Hec with (%hn | ⟨%w, #Hw, %hbw⟩)
      · ipureintro
        refine ⟨fun _ => hn.2, fun ii hii => ?_⟩
        rw [hn.1] at hii; cases hii
      · cases w with
        | status st cs =>
          iunfold apierrors.apiErrAt at Hw
          icases Hw with ⟨%l, %hl, #Hl, -⟩
          ihave %hln := typedPointsto_not_null _ _ _ $$ Hl
          ipureintro
          refine ⟨fun h => by rw [h] at hl; simp [interface.mkOk] at hl, fun ii hii => ?_⟩
          rw [hii] at hl
          simp only [interface.mkOk, GoInterface.ok.injEq] at hl
          subst hl
          refine ⟨fun _ => ⟨l, rfl, hln⟩, fun h => ?_⟩
          simp only [k8s_etcd3.seTy, go.GoType.PointerType.injEq] at h
          unfold k8s_io.apimachinery.pkg.api.errors.StatusError.ty k8s_io.apiserver.pkg.storage.StorageError.ty at h
          simp only [go.GoType.Named.injEq] at h
          exact absurd h.1 (by decide)
        | plain =>
          simp only [k8s_etcd3.expiredV] at hbw
          iunfold apierrors.apiErrAt at Hw
          icases Hw with (%hpl | ⟨%ii0, %hii0, -⟩)
          · ipureintro
            refine ⟨fun _ => hbw, fun ii hii => ⟨fun hty => ?_, fun _ => hbw⟩⟩
            exfalso
            rcases hpl with hpl | ⟨ii1, h1, h2, -⟩
            · rw [hii] at hpl; cases hpl
            · rw [hii] at h1; cases h1
              rw [hty, apierrors.statusErrorPtr_apiStatus] at h2; cases h2
          · ipureintro
            refine ⟨fun _ => hbw, fun ii hii => ⟨fun hty => ?_, fun _ => hbw⟩⟩
            exfalso
            obtain ⟨h1, h2, -⟩ := hii0
            rw [hii] at h1; cases h1
            rw [hty, apierrors.statusErrorPtr_apiStatus] at h2; cases h2
    obtain ⟨hTn, hTo⟩ := hT
    rcases (show r.Err' = GoInterface.nil ∨ ∃ ii, r.Err' = .ok ii by
      cases r.Err' <;> simp) with hn | ⟨ii, hii⟩
    · rw [hn]
      simp only []
      wp_auto
      rw [hn]
      simp only []
      wp_auto
      rw [hevnil]
      ihave HI : ("i" ∷ i_ptr ↦ W64 0 ∗ "res0" ∷ «$res0_ptr» ↦ zero_val Bool : IProp GF) $$ [i «$res0»]
      · iframe
      wp_for HI
      have hbf := hTn hn
      subst hbf
      iapply HΦ
      ipureintro; trivial
    · obtain ⟨hS, hSE⟩ := hTo ii hii
      rw [hii]
      simp only []
      by_cases h1 : ii.ty = go.GoType.PointerType k8s_io.apimachinery.pkg.api.errors.StatusError.ty
      · obtain ⟨l, hv, hln⟩ := hS h1
        simp only [h1, hv, ↓reduceIte, _root_.decide_true]
        wp_auto
        simp only [hln, decide_false]
        compacted_tail
      · simp only [h1, ↓reduceIte, decide_false]
        wp_auto
        by_cases h2 : ii.ty = k8s_etcd3.seTy
        · obtain ⟨l, hv⟩ := hpv ii hii h2
          have hbf := hSE h2
          simp only [k8s_etcd3.seTy] at h2
          simp only [h2, hv, ↓reduceIte, _root_.decide_true]
          wp_auto
          by_cases hl : l = null
          · simp only [hl, _root_.decide_true]
            wp_auto
            subst hbf
            iapply HΦ
            ipureintro; trivial
          · simp only [hl, decide_false]
            compacted_tail
        · simp only [k8s_etcd3.seTy] at h2
          simp only [h2, ↓reduceIte, decide_false]
          compacted_tail

end proof

end k8s_dist
end EtcdGrove
end Perennial
