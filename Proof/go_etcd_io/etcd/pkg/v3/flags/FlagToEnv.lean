/-
`FlagToEnv` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.FlagToEnv
public import Spec.strings.ToUpper
public import Spec.strings.ReplaceAll

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.Assumptions]

theorem flags.FlagToEnv.wp_proof
    (wp_ReplaceAll : strings.ReplaceAll.specByte (GF := GF) (hG := hG))
    (wp_ToUpper : strings.ToUpper.specAscii (GF := GF) (hG := hG)) :
    flags.FlagToEnv.spec (GF := GF) (hG := hG) := by
  intro pre name ⟨hasc, hlen⟩
  wp_start as -
  wp_auto
  wp_apply wp_ReplaceAll name 45 95 hlen
  wp_apply wp_ToUpper _ ?_ (by rw [List.length_map]; exact hlen)
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    split
    · decide
    · exact hasc d hd
  have he : (name.map fun c => if c = 45 then 95 else c).map
      (fun c : w8 => if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then c - 32 else c) = name.map flags.envByte := by
    rw [List.map_map]
    refine List.map_congr_left fun c _ => ?_
    show (if 97 ≤ (if c = 45 then 95 else c : w8).toNat ∧ (if c = 45 then 95 else c : w8).toNat ≤ 122 then _ else _) = _
    unfold flags.envByte
    by_cases h : c = 45
    · subst h; decide
    · simp only [h, ↓reduceIte]
  rw [he]
  unfold flags.envName
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
