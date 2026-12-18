/-
The proof of `Spec/os/joinPath.lean`: `len(dir) > 0 && IsPathSeparator(dir[len(dir)-1])`, then the
concatenation. Lean-first.
-/
module

public import Spec.os.joinPath
public import Proof.os.PathParent

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- `string(PathSeparator)`: `"/"`. -/
theorem os.runeString_slash : go.runeString 47 = [slashB] := by
  rfl

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

theorem os.joinPath.wp_proof : os.joinPath.spec (GF := GF) (hG := hG) := by
  intro dir name
  wp_start
  try wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %hlen
  try wp_auto
  cases hd : dir.getLast? with
  | none =>
    have h0 : dir = [] := List.getLast?_eq_none_iff.1 hd
    subst h0
    simp only [List.length_nil]
    try wp_auto
    unfold os.joinPathModel
    simp only [List.getLast?_nil, reduceCtorEq, ↓reduceIte, List.nil_append, os.runeString_slash,
      List.singleton_append]
    iapply HΦ
    try itrivial
  | some c =>
    have hne : dir ≠ [] := by intro h; subst h; simp at hd
    have hpos : 0 < dir.length := List.length_pos_iff.2 hne
    have hlast : dir[dir.length - 1]? = some c := by
      rw [← hd, List.getLast?_eq_getElem?]
    simp only [show sint.Z (W64 0) < sint.Z (W64 dir.length) by word, _root_.decide_true]
    try wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %hlen'
    try wp_auto
    simp only [show (0 : Int) ≤ sint.Z (W64 dir.length - W64 1) by word,
      show sint.Z (W64 dir.length - W64 1) < sint.Z (W64 dir.length) by word, _root_.and_self, ↓reduceIte,
      show sint.nat (W64 dir.length - W64 1) = dir.length - 1 by word, hlast]
    try wp_auto
    wp_apply os.wp_IsPathSeparatorF
    unfold os.joinPathModel
    by_cases hs : c = slashB
    · subst hs
      rw [decide_eq_true rfl]
      simp only [hd, ↓reduceIte]
      try wp_auto
      iapply HΦ
      try itrivial
    · rw [decide_eq_false hs]
      simp only [hd, Option.some.injEq, hs, ↓reduceIte]
      try wp_auto
      simp only [os.runeString_slash, List.append_assoc, List.singleton_append]
      iapply HΦ
      try itrivial

end proof

end EtcdGrove
end Perennial
