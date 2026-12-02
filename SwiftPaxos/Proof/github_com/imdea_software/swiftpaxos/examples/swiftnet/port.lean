/- Lean-first (no Rocq counterpart).

`swiftnet.port`'s proof: `strings.Split(addr, ":")` is the host and the port's decimal
(`split_addrOk`), and the loop reads the port's digits in base 10 (`portVal`), which give the port
(`portVal_decimalNat`: no wrap, the port is below `2 ^ 16`).
-/
module

public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.port
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.AddrFacts
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.imdea_software.swiftpaxos.examples.swiftnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open swiftpaxos_dist

set_option goose.wp.extras true

/-- `port`'s loop: the digits of `p` read in base 10 (Go's wrapping `uint64` arithmetic). -/
def portVal (p : GoString) : w64 :=
  p.foldl (fun n ch => n * W64 10 + W64 (uint.Z (ch - W8 48))) (W64 0)

private theorem foldl_digits : ∀ (s : GoString) (acc v : Nat), Net.digitsVal s acc = some v →
    s.foldl (fun n ch => n * W64 10 + W64 (uint.Z (ch - W8 48))) (W64 (acc : Int)) = W64 (v : Int)
  | [], acc, v, h => by simp [Net.digitsVal] at h; subst h; rfl
  | c :: s, acc, v, h => by
    unfold Net.digitsVal at h
    split at h
    · rename_i hc
      simp only [Net.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [List.foldl_cons, ← foldl_digits s _ v h]
      congr 1
      have hz : uint.Z (c - W8 48) = (c.toNat - 48 : Nat) := by
        have h48 := hc.1
        have h57 := hc.2
        word
      rw [hz, show ((acc * 10 + (c.toNat - 48) : Nat) : Int) = (acc : Int) * 10 + ((c.toNat - 48 : Nat) : Int)
        by omega]
      simp only [W64, BitVec.ofInt_add, BitVec.ofInt_mul]
    · cases h

theorem portVal_decimalNat (n : Nat) : portVal (fmt.decimalNat n) = W64 (n : Int) :=
  foldl_digits _ 0 n (digitsVal_decimalNat n)

theorem port.wp_proof : port.spec (GF := GF) (hG := hG) := by
  intro a ha
  have hs := split_addrOk ha
  have hpl : (fmt.decimalNat (portNat a)).length < 2 ^ 32 := by
    have := fmt.length_decimalNat_le (portNat a) 5 (by decide) (by have := portNat_le ha; omega)
    omega
  generalize hp : fmt.decimalNat (portNat a) = p at hs hpl
  wp_start
  wp_auto
  wp_apply strings.wp_Split a go!":" (by decide) as %sl ⟨Hsl, -⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  rw [hs] at Hlen
  have hb : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < sint.Z sl.len := by
    obtain ⟨h1, h2⟩ := Hlen
    simp only [List.length_cons] at h1
    constructor <;> word
  simp only [hb, and_self, ↓reduceIte]
  wp_apply wp_load_slice_index sl (sint.Z (W64 1)) (strings.split a go!":") _ p hb.1 $$ [Hsl] as Hsl
  · iframe Hsl
    ipureintro
    rw [hs]; rfl
  ihave HI : (∃ i : w64, "i" ∷ i_ptr ↦ i ∗ "n" ∷ n_ptr ↦ portVal (p.take (sint.nat i)) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ p.length⌝ : IProp GF) $$ [i n]
  · iexists W64 0
    iframe
    ipureintro; word
  wp_for HI
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hplen
  wp_if_destruct
  · have hlt : sint.Z i < sint.Z (W64 (p.length : Int)) := by
      have h := go.intoVal_inj Hif
      simpa using h
    have hi : sint.nat i < p.length := by
      have : (p.length : Int) < 2 ^ 32 := by exact_mod_cast hpl
      word
    list_elem p (sint.nat i) as ch
    simp only [Hi.1, ↓reduceIte, Hch_lookup]
    wp_auto
    wp_for_post
    iframe
    iexists i + W64 1
    have hsucc : sint.nat (i + W64 1) = sint.nat i + 1 := by
      have : (p.length : Int) < 2 ^ 32 := by exact_mod_cast hpl
      word
    rw [hsucc, List.take_succ, Hch_lookup]
    simp only [portVal, List.foldl_append, Option.toList_some, List.foldl_cons, List.foldl_nil]
    iframe
    ipureintro
    have : (p.length : Int) < 2 ^ 32 := by exact_mod_cast hpl
    constructor <;> word
  · have hlt : ¬ sint.Z i < sint.Z (W64 (p.length : Int)) := by
      intro h; apply Hif; simp only [decide_eq_true h]
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have hi : sint.nat i = p.length := by
      have : (p.length : Int) < 2 ^ 32 := by exact_mod_cast hpl
      word
    rw [hi, List.take_length, ← hp, portVal_decimalNat]
    iapply HΦ $$ %trivial

end proof

end github_com.imdea_software.swiftpaxos.examples.swiftnet

end Perennial
