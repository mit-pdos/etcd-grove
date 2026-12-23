/-
The proof of `grpc.cutString` (`Spec/google_golang_org/grpc/cutString.lean`): the length read by
`binary.BigEndian.Uint32` from `p[0:4]`, checked against `len(p)-4`, then the string `p[4:4+n]` and
the rest `p[4+n:]`, read-only subslices.
-/
module

public import Spec.google_golang_org.grpc.cutString
public import Perennial.Proof.encoding.binary.Results

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.cutString.wp_proof : grpc.cutString.spec (GF := GF) (hG := hG) := by
  intro p q
  wp_start as ⟨#Hp, %Hq⟩
  ihave #Hbin : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  ihave #Hbini := _root_.Perennial.encoding.binary.isInit_access $$ Hbin
  icases Hbini with ⟨#Hle, #Hbe, -⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hp
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hp
  have hqlen : (q.length : Int) = sint.Z p.len := by word
  wp_auto
  wp_if_destruct
  · -- fewer than 4 bytes
    iapply HΦ
    ileft
    ipureintro
    refine ⟨rfl, ?_⟩
    unfold cutStr
    have e : sint.Z (W64 4) = 4 := by decide
    rw [ite_eq_left (by omega)]
  have h4 : 4 ≤ q.length := by
    have e : sint.Z (W64 4) = 4 := by decide
    omega
  have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 4) ∧ sint.Z (W64 4) ≤ sint.Z p.len :=
    ⟨by decide, by decide, by word⟩
  rw [ite_eq_left ⟨hb.1, hb.2.1, by omega⟩]
  icases (ownSlice_slice (W64 0) (W64 4) p _ q hb).1 $$ Hp with ⟨-, #Hs, -⟩
  rw [show subslice (sint.nat (W64 0)) (sint.nat (W64 4)) q = q.take 4 ++ [] by
    simp only [subslice]; rw [show sint.nat (W64 0) = 0 by word, show sint.nat (W64 4) = 4 by word]
    simp]
  wp_auto
  wp_apply _root_.Perennial.encoding.binary.wp_bigEndian_Uint32 _ _ (q.take 4) [] _ (by simp; omega) $$ [$Hs] as -
  have hbe : (be32v q : Int) = uint.Z (leToU32 (List.take 4 q).reverse) := by
    unfold be32v; simp [uint.nat]
  have hbl := be32v_lt q
  generalize leToU32 (List.take 4 q).reverse = n at *
  wp_if_destruct
  · -- the string runs past the end
    iapply HΦ
    ileft
    ipureintro
    refine ⟨rfl, ?_⟩
    unfold cutStr
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left (by word)]
  have hn : be32v q ≤ q.length - 4 := by word
  have h4n : sint.Z (W64 (uint.Z (W32 4 + n))) = 4 + (be32v q : Int) := by word
  have e4 : sint.Z (W64 4) = 4 := by decide
  have hb2 : 0 ≤ sint.Z (W64 4) ∧ sint.Z (W64 4) ≤ sint.Z (W64 (uint.Z (W32 4 + n))) ∧
      sint.Z (W64 (uint.Z (W32 4 + n))) ≤ sint.Z p.len := by
    rw [h4n, e4]; omega
  rw [ite_eq_left ⟨hb2.1, hb2.2.1, by omega⟩]
  icases (ownSlice_slice (W64 4) (W64 (uint.Z (W32 4 + n))) p _ q hb2).1 $$ Hp with ⟨-, #Hstr, -⟩
  wp_apply wp_bytes_to_string _ _ _ $$ Hstr as -
  have hb3 : 0 ≤ sint.Z (W64 (uint.Z (W32 4 + n))) ∧ sint.Z (W64 (uint.Z (W32 4 + n))) ≤ sint.Z p.len ∧
      sint.Z p.len ≤ sint.Z p.len := ⟨by omega, hb2.2.2, Int.le_refl _⟩
  rw [ite_eq_left ⟨hb3.1, hb3.2.1, by omega⟩]
  icases (ownSlice_slice (W64 (uint.Z (W32 4 + n))) p.len p _ q hb3).1 $$ Hp with ⟨-, #Hrest, -⟩
  wp_auto
  iapply HΦ
  iright
  iexists _
  iframe Hrest
  ipureintro
  refine ⟨rfl, ?_⟩
  have hs1 : sint.nat (W64 (uint.Z (W32 4 + n))) = 4 + be32v q := by word
  have hs3 : sint.nat p.len = q.length := by word
  unfold cutStr
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  simp only [subslice, hs1, hs3, List.drop_take]
  congr 2
  · rw [show 4 + be32v q - 4 = be32v q by omega]
  · rw [List.take_of_length_le (by simp)]

end proof

end EtcdGrove
end Perennial
