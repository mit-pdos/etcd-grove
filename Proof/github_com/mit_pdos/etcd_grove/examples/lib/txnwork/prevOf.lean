/-
Lean-first (no Rocq counterpart).

The proof of `prevOf`: nil without `Prev`, else `rangeAll` with no options.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.prevOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.rangeAll

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem prevOf.wp_proof (wp_rangeAll : rangeAll.spec (GF := GF) (hG := hG)) :
    prevOf.spec (GF := GF) (hG := hG) := by
  intro x m sl es dq e
  wp_start as ⟨#Hin, Hs⟩
  ihave %Hf := (show inOwn x m ⊢ ⌜x.Key' = m.key ∧ x.Prev' = m.prev⌝ from by
    iintro H; iunfold inOwn at H; icases H with ⟨%Hp, -⟩; ipureintro; exact ⟨Hp.2.1, Hp.2.2.2.2.2.2⟩) $$ Hin
  obtain ⟨hKey, hPrev⟩ := Hf
  wp_auto
  simp only [hPrev]
  cases hp : m.prev
  · simp only [Bool.not_false]
    wp_auto
    iapply HΦ
    iframe
    rw [show prevOfL m es e = [] by unfold prevOfL; simp [hp]]
    iapply ownSlice_nil
  · simp only [Bool.not_true]
    iapply wp_fupd
    wp_auto
    wp_apply wp_rangeAll sl es dq x.Key' e (zero_val ROpt) $$ [$Hs] as %out %n ⟨Hs, Hout, -, -⟩
    ipersist Hout
    try wp_auto
    imodintro
    iapply HΦ
    iframe
    rw [show prevOfL m es e = (rangeAllL es x.Key' e (zero_val ROpt)).1 by
      unfold prevOfL; rw [if_pos hp, hKey]; rfl]
    rw [show (rangeAllL es x.Key' e (zero_val ROpt)).1 =
        (es.filter (fun y => inRangeL y.key' x.Key' e)).map (fun y => (⟨y.key', y.r'⟩ : KV)) by
      first | rfl | simp [rangeAllL, effOrderL]]
    iexact Hout

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
