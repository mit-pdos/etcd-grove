/-
Lean-first (no Rocq counterpart).

`opsOf`'s loop over options of `opOf` given for its elements only (`opsOf_loop`): what `opsOf`'s
proof applies with `opOf`'s spec, and `opOf`'s proof with its induction hypothesis (the two Go
functions call each other, on a later node each time: `opTL`'s recursion).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.opOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.opsOf

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- **`opsOf(in, from, ops)`, given `opOf(in, from, op)` for each `op` of `ops`.** -/
theorem opsOf_loop (x : Input) (m : InM) (fr : w64) (sl : GoSlice) (ops : List TOp)
    (Hop : ∀ op ∈ ops,
      {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
          isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ inOwn x m ∗
          ⌜-1 ≤ sint.Z fr⌝ }}
        (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.opOf)) (Val #x))
          (Val #fr)) (Val #op))
      {{ (o : go_etcd_io.etcd.client.v3.Op), RET #o; opTAtC false o (opTL m (sint.Z fr) op) }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ inOwn x m ∗ sl ↦*□ ops ∗
        ⌜-1 ≤ sint.Z fr⌝ }}
      (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.opsOf)) (Val #x))
        (Val #fr)) (Val #sl))
    {{ (out : GoSlice), RET #out; opsTAt out (ops.map (opTL m (sint.Z fr))) }} := by
  wp_start as ⟨#Hin, #Hops, %Hfr⟩
  iapply wp_fupd
  ihave %Hl := ownSlice_len $$ Hops
  wp_auto
  irename : (from_ptr ↦ fr : IProp GF) => Hfrp
  irename : (in_ptr ↦ x : IProp GF) => Hinp
  wp_apply wp_slice_make3 (V := go_etcd_io.etcd.client.v3.Op) (W64 0) sl.len ⟨by word, by word⟩
    as %o0 ⟨Ho, Hocap, -⟩
  rw [List.replicate_zero]
  (try wp_auto)
  (try irename : (from_ptr ↦ fr : IProp GF) => Hfrp)
  ihave HI : (∃ (j : w64) (o1 : TOp) (os : GoSlice) (vs : List go_etcd_io.etcd.client.v3.Op),
      "i" ∷ i_ptr ↦ j ∗ "op" ∷ op_ptr ↦ o1 ∗ "out" ∷ out_ptr ↦ os ∗ "Hos" ∷ os ↦* vs ∗
      "Hoscap" ∷ ownSliceCap go_etcd_io.etcd.client.v3.Op os (DFrac.own 1) ∗
      "#Hel" ∷ opListAtC false vs ((ops.take (sint.nat j)).map (opTL m (sint.Z fr))) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len⌝ : IProp GF)
    $$ [i op out Ho Hocap]
  · iexists W64 0, _, o0, []
    iframe
    isplitl
    · rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.map_nil]
      simp only [opListAtC]; itrivial
    · ipureintro; exact ⟨by word, by word⟩
  wp_for HI
  by_cases Hif : sint.Z j < sint.Z sl.len
  · (try simp only [decide_eq_true Hif]); wp_pures; cleanup_bool_decide
    (try wp_auto); cleanup_bool_decide
    list_elem ops (sint.nat j) as y
    rw [if_pos (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len from ⟨Hj.1, Hif⟩)]
    wp_apply wp_load_slice_index sl (sint.Z j) ops DFrac.discard y Hj.1 $$ [Hops] as -
    · iframe #; ipureintro; exact Hy_lookup
    (try wp_auto)
    wp_apply (Hop y (List.mem_of_getElem? Hy_lookup)) $$ [] as %v #Hv
    · iframe #; ipureintro; exact Hfr
    wp_apply wp_slice_literal (l := [v])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, _⟩
    wp_apply wp_slice_append $$ [$Hos $Hoscap $Hl1] as %os' ⟨Hos, Hoscap, -⟩
    wp_for_post
    iframe
    iexists j + W64 1, _, os', vs ++ [v]
    iframe
    isplitl
    · have Htk : (ops.take (sint.nat (j + W64 1))).map (opTL m (sint.Z fr)) =
          (ops.take (sint.nat j)).map (opTL m (sint.Z fr)) ++ [opTL m (sint.Z fr) y] := by
        rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, Hy_lookup]
        simp
      rw [Htk]
      iapply opListAtC_append
      isplitl []
      · iexact Hel
      · simp only [opListAtC]
        iframe Hv
    · ipureintro; word
  · (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte]); wp_pures
    cleanup_bool_decide; (try wp_auto); cleanup_bool_decide
    have hall : ops.take (sint.nat j) = ops := List.take_of_length_le (by rw [Hl.1]; word)
    rw [hall]
    ipersist Hos
    imodintro
    iapply HΦ
    iapply opsTAt_of_list
    iframe Hos Hel

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
