/- Lean-first (no Rocq counterpart).

# `etcd/dist/deployment`: steps the checks' proofs share (`clusterWellFormed`, `DiscoveryOk`)

`fmt.Errorf` of basic values, and the index arithmetic of the loops over the deployment's slices.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.WellFormedLemmas
public import Spec.fmt.ErrorfStrs
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section argok
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- An argument `fmt` formats safely: `nil` or a well-formed basic value. -/
def argOkP (a : GoInterface) : Prop := a = GoInterface.nil ∨ ∃ ii, a = interface.ok ii ∧ fmt.ArgWf ii

theorem argOkP_set {l : List GoInterface} {n : Nat} {x : GoInterface} (hl : ∀ a ∈ l, argOkP a)
    (hx : argOkP x) : ∀ a ∈ l.set n x, argOkP a :=
  fun a ha => (List.mem_or_eq_of_mem_set ha).elim (hl a) (fun h => h ▸ hx)

theorem argOkP_cons {l : List GoInterface} {x : GoInterface} (hx : argOkP x) (hl : ∀ a ∈ l, argOkP a) :
    ∀ a ∈ x :: l, argOkP a := by
  intro a ha
  rcases List.mem_cons.1 ha with rfl | ha
  · exact hx
  · exact hl a ha

theorem argOkP_nil : ∀ a ∈ ([] : List GoInterface), argOkP a := fun a ha => absurd ha List.not_mem_nil

theorem argOkP_nilv : argOkP GoInterface.nil := Or.inl rfl

end argok

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : deployment.Assumptions]

theorem argOkP_int (n : w64) : argOkP (interface.mkOk go.int #n) :=
  Or.inr ⟨_, rfl, argWf_int (hG := hG) (sem := sem) n⟩

theorem argOkP_string (x : GoString) : argOkP (interface.mkOk go.string #x) :=
  Or.inr ⟨_, rfl, argWf_string (hG := hG) (sem := sem) x⟩

/-- `fmt.Errorf` of a format the model follows, of `nil`s and basic values (`fmt.ErrorfStrs.spec`, nothing lent). -/
theorem errorf_basic (hErrorf : fmt.ErrorfStrs.spec (GF := GF) (hG := hG)) (format : GoString) (args_sl : GoSlice)
    (args : List GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦* args ∗
        ⌜(_root_.Perennial.fmt.fmtDirectives format).isSome = true⌝ ∗ ⌜∀ a ∈ args, argOkP a⌝ }}
      (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #format)) (Val #args_sl))
    {{ (err : GoInterfaceOk), RET #(interface.ok err); True }} := by
  wp_start_folded as ⟨Hsl, %hf, %ha⟩
  obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 hf
  wp_apply hErrorf format args_sl args (DFrac.own 1) (DFrac.own 1) (fun _ => none) ds hds (fmt.strArgsAt_basic _ ds args ha)
    $$ [Hsl] as %e -
  · iframe Hsl
    iapply fmt.bytesOwn_noLent
  iapply HΦ
  itrivial

theorem len_zero (s : GoSlice) (h : sint.nat s.len = 0) (h0 : 0 ≤ sint.Z s.len) : s.len = W64 0 := by
  word

theorem len_le (s : GoSlice) (n k : Nat) (h : ¬ sint.Z (W64 (k : Int)) < sint.Z s.len)
    (hl : n = sint.nat s.len) (hk : k < 2 ^ 63 := by decide) : n ≤ k := by
  word

theorem idx_facts (s : GoSlice) (j len : Nat) (hl : len = sint.nat s.len) (h0l : 0 ≤ sint.Z s.len)
    (h : sint.Z (W64 (j : Int)) < sint.Z s.len) (hj : j ≤ len) :
    j < len ∧ 0 ≤ sint.Z (W64 (j : Int)) ∧ (sint.Z (W64 (j : Int))).toNat = j ∧
      W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by
  refine ⟨by word, by word, by word, by word⟩

theorem idx_end (s : GoSlice) (j len : Nat) (hl : len = sint.nat s.len) (h0l : 0 ≤ sint.Z s.len)
    (h : ¬ sint.Z (W64 (j : Int)) < sint.Z s.len) (hj : j ≤ len) : j = len := by
  word

theorem strlen_le (n k : Nat) (hn : n < 2 ^ 63) (hk : k < 2 ^ 63)
    (h : ¬ sint.Z (W64 (n : Int)) > sint.Z (W64 (k : Int))) : n ≤ k := by
  word

end proof

end etcd_dist
end EtcdGrove
end Perennial
