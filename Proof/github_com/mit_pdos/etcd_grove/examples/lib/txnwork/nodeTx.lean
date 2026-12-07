/-
Lean-first (no Rocq counterpart).

The proof of `nodeTx`: a node after `from`, else the empty transaction.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.nodeTx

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

theorem nodeTx.wp_proof : nodeTx.spec (GF := GF) (hG := hG) := by
  intro x m fr sub
  wp_start as ⟨Hin, %Hfr⟩
  iunfold inOwn at Hin
  icases Hin with ⟨%Hf, #Hc, #Ht, #He, %ns, #Hns, #Hnodes⟩
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hnodes
  ihave %Hsl := ownSlice_len $$ Hns
  wp_auto
  wp_if_destruct
  · have Hfs := Hif
    wp_if_destruct
    · have hs0 : 0 ≤ sint.Z sub := by word
      have hsl : sint.nat sub < ns.length := by word
      have hb : 0 ≤ sint.Z sub ∧ sint.Z sub < sint.Z x.Subs'.len := ⟨hs0, by word⟩
      simp only [hb, _root_.and_self, ↓reduceIte]
      list_elem ns (sint.nat sub) as n
      wp_apply wp_load_slice_index x.Subs' (sint.Z sub) ns DFrac.discard n hs0 $$ [Hns] as -
      · isplit
        · iexact Hns
        · ipureintro; exact Hn_lookup
      ihave Hn := BigSepL2.bigSepL2_lookup_left Hn_lookup $$ Hnodes
      icases Hn with ⟨%nm, %Hnm, #Hn⟩
      iunfold nodeOwn at Hn
      icases Hn with ⟨#Hnc, #Hnt, #Hne⟩
      iapply HΦ
      have hc : sint.Z fr < sint.Z sub ∧ sint.Z sub < (m.subs.length : Int) := ⟨Hfs, by word⟩
      have hg : m.subs.getD (sint.Z sub).toNat ⟨[], [], []⟩ = nm := by
        rw [List.getD_eq_getElem?_getD, show (sint.Z sub).toNat = sint.nat sub from rfl, Hnm]; rfl
      iunfold txOwn
      simp only [nodeTxL, hc, _root_.and_self, ↓reduceIte, hg]
      isplit; · iexact Hnc
      isplit; · iexact Hnt
      isplit; · iexact Hne
      ipureintro
      constructor <;> first | trivial | word
    · wp_apply wp_slice_literal (V := Cmp) []
      isplitr
      · ipureintro; rfl
      iintro %s1 ⟨Hs1, -⟩
      wp_apply wp_slice_literal (V := TOp) []
      isplitr
      · ipureintro; rfl
      iintro %s2 ⟨Hs2, -⟩
      wp_apply wp_slice_literal (V := TOp) []
      isplitr
      · ipureintro; rfl
      iintro %s3 ⟨Hs3, -⟩
      ipersist Hs1
      ipersist Hs2
      ipersist Hs3
      wp_auto
      iapply HΦ
      have hc : ¬ (sint.Z fr < sint.Z sub ∧ sint.Z sub < (m.subs.length : Int)) := by word
      iunfold txOwn
      simp only [nodeTxL, hc, ↓reduceIte]
      isplit; · iexact Hs1
      isplit; · iexact Hs2
      isplit; · iexact Hs3
      ipureintro
      constructor <;> word
  · wp_apply wp_slice_literal (V := Cmp) []
    isplitr
    · ipureintro; rfl
    iintro %s1 ⟨Hs1, -⟩
    wp_apply wp_slice_literal (V := TOp) []
    isplitr
    · ipureintro; rfl
    iintro %s2 ⟨Hs2, -⟩
    wp_apply wp_slice_literal (V := TOp) []
    isplitr
    · ipureintro; rfl
    iintro %s3 ⟨Hs3, -⟩
    ipersist Hs1
    ipersist Hs2
    ipersist Hs3
    wp_auto
    iapply HΦ
    have hc : ¬ (sint.Z fr < sint.Z sub ∧ sint.Z sub < (m.subs.length : Int)) := by word
    iunfold txOwn
    simp only [nodeTxL, hc, ↓reduceIte]
    isplit; · iexact Hs1
    isplit; · iexact Hs2
    isplit; · iexact Hs3
    ipureintro
    constructor <;> word

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
