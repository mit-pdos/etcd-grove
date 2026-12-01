/- Lean-first (no Rocq counterpart).

`IPv4Port.Less` on two parses (`ipParsed`): equal IPs compare the ports, otherwise the IPs' first
two bytes; that is `lessP` of the parses, `lessAddr` of the strings.
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.ipv4port

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.tangledbytes.go_vsr.pkg

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net

attribute [local instance] GooseGlobalGS.gooseInvGS

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : ipv4port.Assumptions]

private theorem wp_GetIP_ptr (p : Loc) (dq : DFrac) (v : ipv4port.IPv4Port) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.ipv4port ∗
        p ↦{dq} v }}
      (App (Val (p @!! go.GoType.PointerType ipv4port.IPv4Port.ty @!! go!"GetIP")) (Val #()))
    {{ RET #v.First'; p ↦{dq} v }} := by
  wp_start as Hp
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  iapply HΦ $$ Hp

private theorem wp_GetPort_ptr (p : Loc) (dq : DFrac) (v : ipv4port.IPv4Port) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.ipv4port ∗
        p ↦{dq} v }}
      (App (Val (p @!! go.GoType.PointerType ipv4port.IPv4Port.ty @!! go!"GetPort")) (Val #()))
    {{ RET #v.Second'; p ↦{dq} v }} := by
  wp_start as Hp
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  iapply HΦ $$ Hp

private theorem wp_ip4 (ip : GoSlice) (bs : List w8) (h : bs.length = 16) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.ipv4port ∗
        ip ↦*□ bs }}
      (App (Val (@! ipv4port.ip4)) (Val #ip))
    {{ RET #(slice.slice ip w8 (W64 12) (W64 16)); True }} := by
  wp_start as #Hip
  ihave %Hlen := ownSlice_len _ _ _ $$ Hip
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hip
  wp_auto
  wp_if_destruct
  · rw [if_pos (by word)]
    wp_auto
    wp_end
  · exfalso; apply Hif; word

private theorem ip_sub (s : GoSlice) (o : List w8) (ho : o.length = 4) :
    (s ↦*□ ipv4port.ipBytes o : IProp GF) ⊢ slice.slice s w8 (W64 12) (W64 16) ↦*□ o := by
  iintro #H
  ihave %Hlen := ownSlice_len _ _ _ $$ H
  simp only [ipv4port.ipBytes, List.length_append, List.length_cons, List.length_nil, ho] at Hlen
  icases (ownSlice_slice (W64 12) (W64 16) s DFrac.discard _ ⟨by word, by word, by word⟩).1 $$ H
    with ⟨-, H2, -⟩
  iExactEq H2
  obtain ⟨x0, x1, x2, x3, rfl⟩ : ∃ x0 x1 x2 x3, o = [x0, x1, x2, x3] := by
    match o, ho with
    | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
  rfl

/-- `uint16(x0)<<8 | uint16(x1)`: the big-endian value of the two bytes. -/
private theorem u16comb (x0 x1 : w8) :
    uint.Z (W16 (uint.Z x0) <<< W64 8 ||| W16 (uint.Z x1)) = uint.Z x0 * 256 + uint.Z x1 := by
  have h0 := x0.isLt
  have h1 := x1.isLt
  simp only [W16, W64, uint.Z]
  rw [BitVec.shiftLeft_eq', BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofInt,
    BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have e0 : ((x0.toNat : Int) % ((2 ^ 16 : Nat) : Int)).toNat = x0.toNat := by omega
  have e1 : ((x1.toNat : Int) % ((2 ^ 16 : Nat) : Int)).toNat = x1.toNat := by omega
  have e8 : ((8 : Int) % ((2 ^ 64 : Nat) : Int)).toNat = 8 := by omega
  rw [e0, e1, e8, Nat.shiftLeft_eq]
  have hm : x0.toNat * 2 ^ 8 % 2 ^ 16 = x0.toNat <<< 8 := by rw [Nat.shiftLeft_eq]; omega
  rw [hm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : x1.toNat < 2 ^ 8), Nat.shiftLeft_eq]
  omega

private theorem less_close (Φ : val → IProp GF) (b1 b2 : Bool) (h : b1 = b2) :
    (True -∗ Φ #b1) ⊢ Φ #b2 := by
  rw [h]
  iintro H
  iapply H
  itrivial

private theorem wp_load_idx (sl : GoSlice) (i : Int) (vs : List w8) (dq : DFrac) (v : w8) :
    {{ (sl ↦*{dq} vs ∗ ⌜0 ≤ i ∧ vs[i.toNat]? = some v⌝ : IProp GF) }}
      (App (Val (GoInstruction (GoLoad go.byte))) (Val #(sliceIndexRef w8 i sl)))
    {{ RET #v; sl ↦*{dq} vs }} := by
  iintro %Φ ⟨Hs, %Hi⟩ HΦ
  wp_apply wp_load_slice_index (V := w8) (t := go.byte) sl i vs dq v Hi.1 $$ [$Hs] as Hs
  · ipureintro; exact Hi.2
  iapply HΦ $$ Hs

theorem ipv4port.IPv4Port.Less.wp_proof : ipv4port.IPv4Port.Less.spec (GF := GF) (hG := hG) := by
  intro v w a b
  wp_start as ⟨#Ha, #Hb⟩
  unfold ipv4port.ipParsed
  icases Ha with ⟨%o, %p, %Ha, #Hsa⟩
  icases Hb with ⟨%o', %p', %Hb, #Hsb⟩
  obtain ⟨hfa, -, hpa⟩ := Ha
  obtain ⟨hfb, -, hpb⟩ := Hb
  have hla := ipv4port.fhp_length hfa
  have hlb := ipv4port.fhp_length hfb
  have hres : ipv4port.lessAddr a b = ipv4port.lessP o p o' p' := by
    simp [ipv4port.lessAddr, hfa, hfb]
  rw [hres]
  wp_auto
  wp_apply wp_GetIP_ptr $$ [$ipPort] as ipPort
  wp_apply wp_ip4 v.First' _ (by simp [ipv4port.ipBytes, hla]) $$ [$Hsa]
  wp_apply wp_GetIP_ptr $$ [$other] as other
  wp_apply wp_ip4 w.First' _ (by simp [ipv4port.ipBytes, hlb]) $$ [$Hsb]
  ihave #Ha4 := ip_sub _ _ hla $$ Hsa
  ihave #Hb4 := ip_sub _ _ hlb $$ Hsb
  obtain ⟨x0, x1, x2, x3, rfl⟩ : ∃ x0 x1 x2 x3, o = [x0, x1, x2, x3] := by
    match o, hla with
    | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
  obtain ⟨y0, y1, y2, y3, rfl⟩ : ∃ x0 x1 x2 x3, o' = [x0, x1, x2, x3] := by
    match o', hlb with
    | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
  repeat' (first
    | (wp_apply wp_load_idx _ (sint.Z (W64 0)) _ _ x0 $$ [$Ha4] as -; ipureintro; exact ⟨by word, by simp [sint.Z]⟩)
    | (wp_apply wp_load_idx _ (sint.Z (W64 1)) _ _ x1 $$ [$Ha4] as -; ipureintro; exact ⟨by word, by simp [sint.Z]⟩)
    | (wp_apply wp_load_idx _ (sint.Z (W64 2)) _ _ x2 $$ [$Ha4] as -; ipureintro; exact ⟨by word, by simp [sint.Z]⟩)
    | (wp_apply wp_load_idx _ (sint.Z (W64 3)) _ _ x3 $$ [$Ha4] as -; ipureintro; exact ⟨by word, by simp [sint.Z]⟩)
    | (wp_apply wp_load_idx _ (sint.Z (W64 0)) _ _ y0 $$ [$Hb4] as -; ipureintro; exact ⟨by word, by simp [sint.Z]⟩)
    | (wp_apply wp_load_idx _ (sint.Z (W64 1)) _ _ y1 $$ [$Hb4] as -; ipureintro; exact ⟨by word, by simp [sint.Z]⟩)
    | (wp_apply wp_load_idx _ (sint.Z (W64 2)) _ _ y2 $$ [$Hb4] as -; ipureintro; exact ⟨by word, by simp [sint.Z]⟩)
    | (wp_apply wp_load_idx _ (sint.Z (W64 3)) _ _ y3 $$ [$Hb4] as -; ipureintro; exact ⟨by word, by simp [sint.Z]⟩)
    | (wp_apply wp_GetPort_ptr $$ [$ipPort] as ipPort)
    | (wp_apply wp_GetPort_ptr $$ [$other] as other)
    | wp_auto
    | wp_if_destruct)
  all_goals
    iapply (less_close Φ _ _ (by
      try simp only [u16comb] at *
      unfold ipv4port.lessP
      first
        | (rw [if_pos (by simp [*])]; simp; omega)
        | (rw [if_neg (by simp [*])]; simp [uint.Z] at *; omega))) $$ HΦ

end proofs

end Perennial.github_com.tangledbytes.go_vsr.pkg
