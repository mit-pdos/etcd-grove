/-
Lean-first (no Rocq counterpart).

The proof of `lookup`: `find`'s place, then its key.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.lookup
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.find
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.StoreLemmas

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

theorem lookup.wp_proof (wp_find : find.spec (GF := GF) (hG := hG)) :
    lookup.spec (GF := GF) (hG := hG) := by
  intro sl es dq k
  wp_start as ⟨Hs, %Hsort⟩
  ihave %Hl := ownSlice_len $$ Hs
  wp_auto
  wp_apply wp_find sl es dq k $$ [$Hs] as Hs
  · ipureintro; exact Hsort
  have Hle := findL_le es k
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z (W64 ↑(findL es k)) ∧ sint.Z (W64 ↑(findL es k)) < sint.Z sl.len := by
      constructor <;> word
    list_elem es (findL es k) as x
    have Hx' : es[sint.nat (W64 ↑(findL es k))]? = some x := by
      rw [show sint.nat (W64 ↑(findL es k)) = findL es k by word]; exact Hx_lookup
    simp only [Hb', _root_.and_self, ↓reduceIte]
    icases entry_key_acc sl es dq _ x Hb'.1 Hx' $$ Hs with ⟨Hk, Hc⟩
    wp_auto
    ispecialize Hc $$ Hk
    wp_if_destruct
    · simp only [Hb', _root_.and_self, ↓reduceIte]
      icases entry_r_acc sl es dq _ x Hb'.1 Hx' $$ Hc with ⟨Hk, Hc⟩
      wp_auto
      ispecialize Hc $$ Hk
      iapply HΦ
      iframe
      ipureintro
      unfold lookupL; rw [Hx_lookup]; simp [Hif]
    · iapply HΦ
      iframe
      ipureintro
      unfold lookupL; rw [Hx_lookup]; simp [Hif]; rfl
  · iapply HΦ
    iframe
    ipureintro
    have : es.length ≤ findL es k := by word
    unfold lookupL; rw [List.getElem?_eq_none this]; rfl

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
