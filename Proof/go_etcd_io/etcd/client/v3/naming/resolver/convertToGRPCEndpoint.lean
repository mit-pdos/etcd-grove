/-
Proof of `Spec/go_etcd_io/etcd/client/v3/naming/resolver/convertToGRPCEndpoint.lean` (#102 item 7, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.naming.resolver.convertToGRPCEndpoint

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3
  go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.resolver.Assumptions]

theorem convertToGRPCEndpoint.wp_proof : convertToGRPCEndpoint.spec (GF := GF) (hG := hG) := by
  intro mr mm us
  wp_start as ⟨Hm, #Hes⟩
  wp_auto
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply (wp_map_for_range (K := GoString) (V := Loc) (fun keys (i : Int) =>
    iprop(⌜0 ≤ i⌝ ∗ ∃ (sl : GoSlice) (l : Loc), up_ptr ↦ l ∗ eps_ptr ↦ sl ∗ ownSliceCap google_golang_org.grpc.resolver.Endpoint sl (DFrac.own 1) ∗
      grpcEpsAt sl ((keys.take i.toNat).map fun k => ((upMap us !! k).map EpUp.addr).getD [])))) $$ Hm
  iintro %keys %Hkeys
  obtain ⟨hmem, hlen, hnd⟩ := Hkeys
  isplitl [up eps]
  · isplitr
    · ipureintro; exact Int.le_refl _
    iexists slice.nil, _
    iframe up eps
    isplitl []
    · iapply ownSliceCap_nil
    iunfold grpcEpsAt
    iexists []
    simp only [Int.toNat_zero, List.take_zero, List.map_nil]
    isplitl []
    · iapply ownSlice_nil
    · iapply BigSepL2.bigSepL2_nil.2; itrivial
  isplitr
  · imodintro
    iintro %i %key %l ⟨%Hki, %Hvv⟩ ⟨%hi, %sl, %l0, up, eps, Hcap, Hsl⟩
    ihave #Hes1 := Hes
    iunfold upEntries at Hes1
    ihave #He := Hes1 $$ %key
    rw [Hvv]
    obtain ⟨u, hu⟩ : ∃ u, upMap us !! key = some u ∨ upMap us !! key = none := by
      cases h : upMap us !! key with
      | none => exact ⟨⟨false, [], []⟩, Or.inr rfl⟩
      | some u => exact ⟨u, Or.inl rfl⟩
    rcases hu with hu | hu
    rotate_left
    · rw [hu]; simp only [upEntry]; iexfalso; iexact He
    rw [hu]
    simp only [upEntry]
    iunfold EpUp.val at He
    iStructNamed He
    iStructNamed Endpoint
    wp_auto
    wp_apply wp_slice_literal (V := google_golang_org.grpc.resolver.Address)
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    (try wp_auto)
    wp_apply wp_slice_literal (V := google_golang_org.grpc.resolver.Endpoint)
    isplitr
    · ipureintro; rfl
    iintro %l1 ⟨Hl1, -⟩
    (try wp_auto)
    iunfold grpcEpsAt at Hsl
    icases Hsl with ⟨%asls, Hsl, Has⟩
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hl1] as %sl' ⟨Hsl, Hcap, -⟩
    (try wp_auto)
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; omega
    iexists sl', _
    iframe up eps Hcap
    iunfold grpcEpsAt
    iexists asls ++ [_]
    have htk : keys.take (i + 1).toNat = keys.take i.toNat ++ [key] := by
      rw [show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one, Hki]; rfl
    rw [htk, List.map_append, List.map_append]
    simp only [List.map_cons, List.map_nil]
    isplitl [Hsl]
    · iexact Hsl
    simp only [hu, Option.map_some, Option.getD_some]
    iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ asl a => iprop(asl ↦* [grpcAddrVal a]))).2
    iframe Has
    iexact Hasl
  iintro ⟨-, %sl, %l, up, eps, -, Hsl⟩ Hm
  (try wp_auto)
  iapply HΦ
  iframe Hm
  iexists _
  iframe Hsl
  rw [show ((GMap.size mm : Nat) : Int).toNat = keys.length by rw [hlen]; rfl, List.take_length]
  ihave %hs : ⌜∀ k, (mm !! k).isSome = (upMap us !! k).isSome⌝ $$ []
  · iintro %k
    iapply upEntries_isSome $$ Hes
  ipureintro
  exact ⟨keys, hnd, fun k => by rw [hmem k, hs k], rfl⟩

end proof

end naming
end EtcdGrove
end Perennial
