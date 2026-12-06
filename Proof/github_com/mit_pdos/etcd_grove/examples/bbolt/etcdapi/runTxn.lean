/-
Lean-first (no Rocq counterpart).

The proof of `runTxn`: the loop over the operations; after `j` of them `cur` is the state and
`rs` the results of the first `j` (`runOpsA` of a prefix, `runOpsA_snoc`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.runTxn
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.apply
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem runTxn.wp_proof (wp_apply : apply.spec (GF := GF) (hG := hG)) :
    runTxn.spec (GF := GF) (hG := hG) := by
  intro l D x t dq
  wp_start as ⟨#Hs, Ht⟩
  unfold txnOwn
  icases Ht with ⟨Hops, %Hxt⟩
  ihave %Hlo := ownSlice_len $$ Hops
  try wp_auto
  ihave HI : (∃ (j : w64) (o0 : EOp) (cl : Loc) (rsl : GoSlice) (xs : List EResult),
      "i" ∷ i_ptr ↦ j ∗ "op" ∷ op_ptr ↦ o0 ∗ "cur" ∷ cur_ptr ↦ cl ∗ "rs" ∷ rs_ptr ↦ rsl ∗
      "#Hcur" ∷ stateRep cl (runOpsA D t.writable (t.ops.take (sint.nat j))).1 ∗
      "Hrs" ∷ rsl ↦* xs ∗
      "Hxs" ∷ ([∗list] r;ra ∈ xs;(runOpsA D t.writable (t.ops.take (sint.nat j))).2,
        resOwn (DFrac.own 1) r ra) ∗
      "Hrcap" ∷ ownSliceCap EResult rsl (DFrac.own 1) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z x.Ops'.len⌝ : IProp GF) $$ [i op cur rs]
  · iexists W64 0, _, l, _, []
    iframe
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero]
    simp only [runOpsA]
    isplitr; · iexact Hs
    isplitl; · iapply ownSlice_nil
    isplitr; · iapply BigSepL2.bigSepL2_nil.2; iempintro
    isplitl; · iapply ownSliceCap_nil
    ipureintro; word
  wp_for HI
  by_cases Hif : sint.Z j < sint.Z x.Ops'.len
  · (try simp only [decide_eq_true Hif, ↓reduceIte]); wp_pures; cleanup_bool_decide
    (try wp_auto); cleanup_bool_decide
    have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z x.Ops'.len := ⟨Hj.1, Hif⟩
    try simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem t.ops (sint.nat j) as o
    wp_apply wp_load_slice_index x.Ops' (sint.Z j) t.ops _ o Hj.1 $$ [Hops] as Hops
    · iframe; ipureintro; exact Ho_lookup
    try wp_auto
    rw [Hxt.1]
    wp_apply wp_apply cl _ t.writable o $$ [$Hcur] as %l' %r ⟨#Hl', Hr⟩
    try wp_auto
    wp_apply wp_slice_literal (V := EResult) [r]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    wp_apply wp_slice_append $$ [$Hrs $Hrcap $Hsl2] as %rsl' ⟨Hrs, Hrcap, -⟩
    try wp_auto
    wp_for_post
    iframe
    iexists j + W64 1, o, l', rsl', xs ++ [r]
    rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, Ho_lookup]
    simp only [Option.toList_some, runOpsA_snoc]
    iframe
    isplitr; · iexact Hl'
    isplitr; · iapply BigSepL2.bigSepL2_nil.2; iempintro
    ipureintro; word
  · (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte]); wp_pures
    cleanup_bool_decide; (try wp_auto); cleanup_bool_decide
    have hall : t.ops.take (sint.nat j) = t.ops := List.take_of_length_le (by word)
    rw [hall]
    rw [Hxt.1, Hxt.2]
    unfold runTxnA
    cases hw : t.writable <;> cases hc : t.commit
    all_goals (try wp_auto)
    all_goals (try simp only [Hxt.2, hc])
    all_goals (try wp_auto)
    all_goals (iapply HΦ; iframe; simp only [Bool.false_eq_true, _root_.and_false,
      _root_.false_and, _root_.and_self, ↓reduceIte])
    all_goals (isplitr; · ipureintro; trivial)
    all_goals (isplitr; · first | iexact Hs | iexact Hcur)
    all_goals (unfold resultsOwn; iexists xs; iframe)

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
