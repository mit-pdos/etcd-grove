/-
The `jsoncodec` helpers' specs restated over their pure forms (`JsonDecMemberT.lean`: `jAt`, `jEnd`,
`jEmpty`, `jNext`, `jMem`, `jStr`, `jBool`, `jUint`): at inputs where the pure form is `some r`, the
helper returns `r` (as values). Corollaries of the specs, for the proofs of membership's generated
decoder (`jdec_S_string`, `jdecMember_Member`, `jdec_Member`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonDecMemberT
public import Net.Spec.models_lab.jsoncodec.At
public import Net.Spec.models_lab.jsoncodec.Empty
public import Net.Spec.models_lab.jsoncodec.Next
public import Net.Spec.models_lab.jsoncodec.ValueEnd
public import Net.Spec.models_lab.jsoncodec.SkipSpace
public import Net.Spec.models_lab.jsoncodec.String
public import Net.Spec.models_lab.jsoncodec.Bool
public import Net.Proof.models_lab.jsoncodec.DecBase
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.membership

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

theorem membership.wp_jAt (h : models_lab.jsoncodec.At.spec (GF := GF) (hG := hG))
    (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (j : Nat) (c : w8)
    (ha : membership.jAt bs (uint.nat i) = some (j, c)) :
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (App (Val (@! models_lab.jsoncodec.At)) (Val #b)) (Val #i))
    {{ RET (PairV #(W64 (j : Int)) #c); b ↦*{dq} bs }} := by
  obtain ⟨hi, rfl, hc, -⟩ := membership.jAt_some ha
  exact h b dq bs i c hi hc

theorem membership.wp_jEnd (h : models_lab.jsoncodec.ValueEnd.spec (GF := GF) (hG := hG))
    (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (k : Nat)
    (he : membership.jEnd bs (uint.nat i) = some k) :
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (App (Val (@! models_lab.jsoncodec.ValueEnd)) (Val #b)) (Val #i))
    {{ RET #(W64 (k : Int)); b ↦*{dq} bs }} := by
  obtain ⟨hi, hd, rfl⟩ := membership.jEnd_some he
  exact h b dq bs i hi hd

theorem membership.wp_jNext (h : models_lab.jsoncodec.Next.spec (GF := GF) (hG := hG))
    (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (more : Bool) (k : Nat)
    (hn : membership.jNext bs (uint.nat i) = some (more, k)) :
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (App (Val (@! models_lab.jsoncodec.Next)) (Val #b)) (Val #i))
    {{ RET (PairV #more #(W64 (k : Int))); b ↦*{dq} bs }} := by
  obtain ⟨c, hi, hc, rfl, rfl, -⟩ := membership.jNext_some hn
  exact h b dq bs i c hi hc

theorem membership.wp_jMem (h : models_lab.jsoncodec.Member.spec (GF := GF) (hG := hG))
    (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (key : List w8) (k : Nat)
    (hm : membership.jMem bs (uint.nat i) = some (key, k)) :
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (App (Val (@! models_lab.jsoncodec.Member)) (Val #b)) (Val #i))
    {{ RET (PairV #key #(W64 (k : Int))); b ↦*{dq} bs }} := by
  obtain ⟨hi, hq, hu, rfl, rfl⟩ := membership.jMem_some hm
  exact h b dq bs i hi hq hu

theorem membership.wp_jEmpty (h : models_lab.jsoncodec.Empty.spec (GF := GF) (hG := hG))
    (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (em : Bool) (k : Nat)
    (he : membership.jEmpty bs (uint.nat i) = some (em, k)) :
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (App (Val (@! models_lab.jsoncodec.Empty)) (Val #b)) (Val #i))
    {{ RET (PairV #em #(W64 (k : Int))); b ↦*{dq} bs }} := by
  obtain ⟨hi, c, hc, hr⟩ := membership.jEmpty_some he
  have := h b dq bs i c hi hc
  by_cases hcc : c = W8 93 ∨ c = W8 125
  · rw [if_pos hcc] at hr this
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact this
  · rw [if_neg hcc] at hr this
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rw [show i + W64 1 = W64 ((uint.nat i + 1 : Nat) : Int) by word] at this
    exact this

theorem membership.wp_jStr (h : models_lab.jsoncodec.String.spec (GF := GF) (hG := hG))
    (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (y : List w8) (s : w64) (k : Nat)
    (hs : membership.jStr bs (uint.nat i) = some (y, s, k)) :
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (App (Val (@! models_lab.jsoncodec.String)) (Val #b)) (Val #i))
    {{ RET (PairV (PairV #y #s) #(W64 (k : Int))); b ↦*{dq} bs }} := by
  unfold membership.jStr at hs
  cases ha : membership.jAt bs (uint.nat i) with
  | none => rw [ha] at hs; cases hs
  | some jc =>
    obtain ⟨j, c⟩ := jc
    rw [ha] at hs
    obtain ⟨hi, rfl, hc, -⟩ := membership.jAt_some ha
    dsimp only at hs
    by_cases hq : c = W8 34
    · rw [if_pos hq] at hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      have := h b dq bs i c hi hc (fun hne => absurd hq hne)
      rw [if_pos hq] at this
      exact this
    · rw [if_neg hq] at hs
      cases he : membership.jEnd bs (JsonScan.skipEnd bs (uint.nat i)) with
      | none => rw [he] at hs; cases hs
      | some k' =>
        rw [he] at hs
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        obtain ⟨-, hd, rfl⟩ := membership.jEnd_some he
        have := h b dq bs i c hi hc (fun _ => hd)
        rw [if_neg hq] at this
        exact this

theorem membership.wp_jBool (h : models_lab.jsoncodec.Bool.spec (GF := GF) (hG := hG))
    (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (x : Bool) (s : w64) (k : Nat)
    (hs : membership.jBool bs (uint.nat i) = some (x, s, k)) :
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (App (Val (@! models_lab.jsoncodec.Bool')) (Val #b)) (Val #i))
    {{ RET (PairV (PairV #x #s) #(W64 (k : Int))); b ↦*{dq} bs }} := by
  unfold membership.jBool at hs
  cases ha : membership.jAt bs (uint.nat i) with
  | none => rw [ha] at hs; cases hs
  | some jc =>
    obtain ⟨j, c⟩ := jc
    rw [ha] at hs
    obtain ⟨hi, rfl, hc, -⟩ := membership.jAt_some ha
    dsimp only at hs
    cases he : membership.jEnd bs (JsonScan.skipEnd bs (uint.nat i)) with
    | none => rw [he] at hs; cases hs
    | some k' =>
      rw [he] at hs
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      obtain ⟨-, hd, rfl⟩ := membership.jEnd_some he
      exact h b dq bs i c hi hc hd

theorem membership.wp_jUint (h : models_lab.jsoncodec.Uint.spec (GF := GF) (hG := hG))
    (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (x s : w64) (k : Nat)
    (hs : membership.jUint bs (uint.nat i) = some (x, s, k)) :
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (App (App (Val (@! models_lab.jsoncodec.Uint)) (Val #b)) (Val #i))
        (Val #(W64 18446744073709551615)))
    {{ RET (PairV (PairV #x #s) #(W64 (k : Int))); b ↦*{dq} bs }} := by
  unfold membership.jUint at hs
  cases ha : membership.jAt bs (uint.nat i) with
  | none => rw [ha] at hs; cases hs
  | some jc =>
    obtain ⟨j, c⟩ := jc
    rw [ha] at hs
    obtain ⟨hi, rfl, hc, -⟩ := membership.jAt_some ha
    dsimp only at hs
    cases he : membership.jEnd bs (JsonScan.skipEnd bs (uint.nat i)) with
    | none => rw [he] at hs; cases hs
    | some k' =>
      rw [he] at hs
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      obtain ⟨-, hd, rfl⟩ := membership.jEnd_some he
      have := h b dq bs i (W64 18446744073709551615) c (by decide) hi hc hd
      rw [show uint.nat (W64 18446744073709551615) = membership.maxU64 by decide] at this
      exact this

end proof

end EtcdGrove
end Perennial
