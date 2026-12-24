/-
The proof of `Net/Spec/net/SplitHostPort.lean`, over `internal/bytealg`'s `LastIndexByteString` and `IndexByteString`.
-/
module

public import Net.Spec.net.SplitHostPort
public import Perennial.Spec.internal.bytealg.LastIndexByteString
public import Perennial.Spec.internal.bytealg.IndexByteString
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

namespace net

private theorem lastIdxFrom_at (s : List w8) (c : w8) (i : Nat) (hi : s.getD i 0 = c) :
    ∀ j, i < j → (∀ k, i < k → k < j → s.getD k 0 ≠ c) → internal.bytealg.lastIdxFrom s c j = i := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro hij hk
    unfold internal.bytealg.lastIdxFrom
    by_cases he : j = i
    · subst he; rw [if_pos hi]
    · rw [if_neg (hk j (by omega) (by omega))]
      exact ih (by omega) (fun k h1 h2 => hk k h1 (by omega))

/-- The last `c` of `a ++ c :: b`, `c` not in `b`. -/
private theorem lastIndexByte_sep (a b : List w8) (c : w8) (hb : c ∉ b) :
    internal.bytealg.lastIndexByte (a ++ c :: b) c = a.length := by
  unfold internal.bytealg.lastIndexByte
  apply lastIdxFrom_at
  · simp [List.getD]
  · simp
  · intro k h1 h2 he
    rw [List.length_append, List.length_cons] at h2
    apply hb
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)] at he
    obtain ⟨m, hm⟩ : ∃ m, k - a.length = m + 1 := ⟨k - a.length - 1, by omega⟩
    rw [hm, List.getElem?_cons_succ, List.getElem?_eq_getElem (by omega)] at he
    exact he ▸ List.getElem_mem _

private theorem indexByte_not_mem (s : List w8) (c : w8) (h : c ∉ s) :
    internal.bytealg.indexByte s c = -1 :=
  internal.bytealg.indexByte_eq_neg s c (fun j hj => h (List.mem_of_getElem? hj))

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

theorem SplitHostPort.wp_proof
    (wp_Last : internal.bytealg.LastIndexByteString.spec (GF := GF) (hG := hG))
    (wp_Index : internal.bytealg.IndexByteString.spec (GF := GF) (hG := hG)) :
    SplitHostPort.spec (GF := GF) (hG := hG) := by
  intro host port hc
  generalize hs : host ++ W8 58 :: port = s
  have hlast : internal.bytealg.lastIndexByte s (W8 58) = host.length := by
    rw [← hs]
    exact lastIndexByte_sep host port _ (fun h => (hc _ (List.mem_append_right _ h)).1 rfl)
  have hslen : s.length = host.length + 1 + port.length := by
    rw [← hs, List.length_append, List.length_cons]; omega
  have hs91 : W8 91 ∉ s := by
    rw [← hs]; intro h
    rcases List.mem_append.1 h with h | h
    · exact (hc _ (List.mem_append_left _ h)).2.1 rfl
    · rcases List.mem_cons.1 h with h | h
      · exact absurd h (by decide)
      · exact (hc _ (List.mem_append_right _ h)).2.1 rfl
  have hs93 : W8 93 ∉ s := by
    rw [← hs]; intro h
    rcases List.mem_append.1 h with h | h
    · exact (hc _ (List.mem_append_left _ h)).2.2 rfl
    · rcases List.mem_cons.1 h with h | h
      · exact absurd h (by decide)
      · exact (hc _ (List.mem_append_right _ h)).2.2 rfl
  have hh58 : W8 58 ∉ host := fun h => (hc _ (List.mem_append_left _ h)).1 rfl
  wp_start as -
  wp_auto
  wp_apply wp_Last as %hlen
  rw [hlast]
  try wp_auto
  have hsne : 0 < s.length := by omega
  obtain ⟨c0, hc0⟩ : ∃ c0, s[0]? = some c0 := ⟨s[0], List.getElem?_eq_getElem hsne⟩
  have hc091 : c0 ≠ W8 91 := fun h => hs91 (h ▸ List.mem_of_getElem? hc0)
  rw [decide_eq_false (show ¬ sint.Z (W64 (host.length : Int)) < sint.Z (W64 0) by word)]
  wp_auto
  rw [hc0]
  try simp only []
  wp_auto
  rw [decide_eq_false hc091]
  wp_auto
  have hhN : sint.nat (W64 (host.length : Int)) = host.length := by word
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 (host.length : Int)) ∧
      sint.Z (W64 (host.length : Int)) ≤ (s.length : Int) from ⟨by word, by word, by word⟩)]
  have ehost : List.take (sint.nat (W64 (host.length : Int)) - 0) (List.drop 0 s) = host := by
    rw [hhN, ← hs]; simp
  rw [ehost]
  wp_auto
  wp_apply wp_Index as -
  rw [indexByte_not_mem _ _ hh58]
  wp_auto
  have hslN : sint.nat (W64 (s.length : Int)) = s.length := by word
  have hbnd0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 (s.length : Int)) ∧
      sint.Z (W64 (s.length : Int)) ≤ (s.length : Int) := ⟨by word, by word, by word⟩
  have eall : List.take (sint.nat (W64 (s.length : Int)) - 0) (List.drop 0 s) = s := by
    rw [hslN]; simp
  wp_apply wp_string_len as -
  rw [ite_eq_left hbnd0, eall]
  wp_auto
  wp_apply wp_Index as -
  rw [indexByte_not_mem _ _ hs91]
  wp_auto
  wp_apply wp_string_len as -
  rw [ite_eq_left hbnd0, eall]
  wp_auto
  wp_apply wp_Index as -
  rw [indexByte_not_mem _ _ hs93]
  wp_auto
  wp_apply wp_string_len as -
  have hi1 : sint.nat (W64 (host.length : Int) + W64 1) = host.length + 1 := by word
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 (host.length : Int) + W64 1) ∧
      sint.Z (W64 (host.length : Int) + W64 1) ≤ sint.Z (W64 (s.length : Int)) ∧
      sint.Z (W64 (s.length : Int)) ≤ (s.length : Int) from ⟨by word, by word, by word⟩)]
  have eport : List.take (sint.nat (W64 (s.length : Int)) - sint.nat (W64 (host.length : Int) + W64 1))
      (List.drop (sint.nat (W64 (host.length : Int) + W64 1)) s) = port := by
    have hd : List.drop (host.length + 1) s = port := by
      rw [← hs, show host.length + 1 = host.length + 1 from rfl, ← List.drop_drop, List.drop_left]; rfl
    rw [hslN, hi1, hd]
    exact List.take_of_length_le (by omega)
  rw [eport]
  wp_auto
  iapply HΦ
  itrivial

end proof

end net
end Perennial
