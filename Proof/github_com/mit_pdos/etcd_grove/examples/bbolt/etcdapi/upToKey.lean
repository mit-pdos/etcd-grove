/-
Lean-first (no Rocq counterpart).

The proof of `upToKey`: the loop over the cursor from `First`, by `Next`; at the `j`-th entry of
`bktEnts m`, what is left of the pure loop `upLoop` from `j` on, after the entries collected, is the
whole loop's result, which is `upToA` (`upLoop_upToA`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.upToKey
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas
public import Spec.go_etcd_io.bbolt.Cursor__First
public import Spec.go_etcd_io.bbolt.Cursor__Next

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

theorem upToKey.wp_proof
    (hFirst : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Cursor.First.spec (GF := GF) (hG := hG))
    (hNext : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Cursor.Next.spec (GF := GF) (hG := hG)) :
    upToKey.spec (GF := GF) (hG := hG) := by
  intro _ _ _ tx c γ q T m pos op
  wp_start as ⟨Htx, Hcur⟩
  try wp_auto
  wp_apply hFirst $$ [$Htx $Hcur] as %k0 %v0 ⟨Htx, Hcur, #Hat⟩
  try wp_auto
  ihave HI : (∃ (j p : Nat) (ck cv asl : GoSlice) (acc : List EPair),
      "k" ∷ k_ptr ↦ ck ∗ "v" ∷ v_ptr ↦ cv ∗ "ps" ∷ ps_ptr ↦ asl ∗
      "Hacc" ∷ asl ↦* acc ∗ "Hcap" ∷ ownSliceCap EPair asl (DFrac.own 1) ∗
      "Hcur" ∷ bbolt.boltCur tx γ c T (bktEnts m) (some p) ∗
      "#Hat" ∷ bbolt.curAt tx γ (bktEnts m) j ck cv ∗
      "%Hj" ∷ ⌜(j < (bktEnts m).length → p = j) ∧
        upLoop op.Key' (acc.map entOf) ((bktEnts m).drop j) = upToA m op⌝ : IProp GF)
      $$ [k v ps Hcur Hat]
  · iexists 0, 0, k0, v0, _, []
    iframe
    iframe #
    isplitl; · iapply ownSlice_nil
    isplitl; · iapply ownSliceCap_nil
    ipureintro
    exact ⟨fun _ => rfl, by rw [List.drop_zero, List.map_nil, upLoop_upToA]⟩
  wp_for HI
  cases he : (bktEnts m)[j]? with
  | none =>
    unfold bbolt.curAt
    rw [he]
    icases Hat with %Hnil
    obtain ⟨rfl, rfl⟩ := Hnil
    simp only [Bool.not_true, ↓reduceIte, decide_true]
    cleanup_bool_decide
    try wp_auto
    have hnil : (bktEnts m).drop j = [] := List.drop_of_length_le (List.getElem?_eq_none_iff.1 he)
    have Hloop := Hj.2
    rw [hnil] at Hloop
    iapply HΦ
    isplitl [Htx]; · iexact Htx
    isplitl [Hcur]; · iexists _; iexact Hcur
    unfold pairsOwn
    iexists acc
    iframe
    ipureintro
    rw [← Hloop]; rfl
  | some e =>
    unfold bbolt.curAt
    rw [he]
    icases Hat with ⟨%Hnn, #Hek, #Hev⟩
    rw [_root_.decide_eq_false Hnn]
    simp only [Bool.not_false, ↓reduceIte, decide_true]
    try wp_auto
    icases bbolt.txBytes_acc tx γ q T ck e.1 $$ [$Hek $Htx] with ⟨%dqk, Hck, Hback⟩
    wp_apply wp_bytes_to_string ck e.1 dqk $$ Hck as Hck
    ihave Htx := Hback $$ Hck
    icases bbolt.txBytes_acc tx γ q T cv e.2 $$ [$Hev $Htx] with ⟨%dqv, Hcv, Hback⟩
    wp_apply wp_bytes_to_string cv e.2 dqv $$ Hcv as Hcv
    ihave Htx := Hback $$ Hcv
    try wp_auto
    wp_apply wp_slice_literal (V := EPair) [{ Key' := e.1, Val' := e.2 }]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    wp_apply wp_slice_append $$ [$Hacc $Hcap $Hsl2] as %asl' ⟨Hacc, Hcap, -⟩
    try wp_auto
    icases bbolt.txBytes_acc tx γ q T ck e.1 $$ [$Hek $Htx] with ⟨%dqk, Hck, Hback⟩
    wp_apply wp_bytes_to_string ck e.1 dqk $$ Hck as Hck
    ihave Htx := Hback $$ Hck
    try wp_auto
    have Hloop := Hj.2
    have hd : (bktEnts m).drop j = e :: (bktEnts m).drop (j + 1) := by
      simpa using drop_map_cons id (bktEnts m) j e he
    rw [hd] at Hloop
    wp_if_destruct
    · -- the key: break
      wp_for_post
      try wp_auto
      iapply HΦ
      isplitl [Htx]; · iexact Htx
      isplitl [Hcur]; · iexists _; iexact Hcur
      unfold pairsOwn
      iexists _
      iframe
      ipureintro
      rw [← Hloop]
      unfold upLoop
      rw [_root_.if_pos (by assumption), List.map_append, List.map_singleton]
      rfl
    · wp_for_post
      have hlt : j < (bktEnts m).length := (List.getElem?_eq_some_iff.1 he).1
      have hp := Hj.1 hlt
      subst hp
      wp_apply hNext $$ [$Htx $Hcur] as %ck2 %cv2 ⟨Htx, Hcur, #Hat2⟩
      iframe
      iexists p + 1, (if p + 1 < (bktEnts m).length then p + 1 else p), ck2, cv2, asl',
        acc ++ [{ Key' := e.1, Val' := e.2 }]
      iframe
      isplitl []; · iunfold bbolt.curAt at Hat2; iexact Hat2
      ipureintro
      refine ⟨fun h => by rw [_root_.if_pos h], ?_⟩
      rw [← Hloop]
      conv => rhs; unfold upLoop
      rw [_root_.if_neg (by assumption), List.map_append, List.map_singleton]
      rfl

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
