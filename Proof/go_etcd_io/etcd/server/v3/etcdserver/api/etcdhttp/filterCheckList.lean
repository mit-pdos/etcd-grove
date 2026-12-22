/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/filterCheckList.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.filterCheckList

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

theorem etcdhttp.filterCheckList.wp_proof :
    etcdhttp.filterCheckList.spec (GF := GF) (hG := hG) := by
  intro lg cm em m dq dqe
  wp_start as ⟨Hm, He⟩
  wp_auto
  wp_apply (wp_slice_literal (V := GoString)) []
  isplitr
  · ipureintro; rfl
  iintro %sl0 ⟨Hsl, Hcap⟩
  wp_auto
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (fun (keys : List GoString) (i : Int) => iprop(∃ (x : GoString) (sl : GoSlice),
      "%Hi" ∷ ⌜0 ≤ i⌝ ∗ "He" ∷ em ↦${dqe} (∅ : GMap GoString Unit) ∗ "excluded" ∷ excluded_ptr ↦ em ∗
      "chk" ∷ chk_ptr ↦ x ∗ "filteredList" ∷ filteredList_ptr ↦ sl ∗ "Hsl" ∷ sl ↦* (keys.take i.toNat) ∗
      "Hcap" ∷ ownSliceCap GoString sl (DFrac.own 1))) $$ Hm
  iintro %keys ⟨%Hkset, %Hklen, %Hknodup⟩
  isplitl [He excluded chk filteredList Hsl Hcap]
  · iexists _, _
    simp only [named]
    iframe
    isplitr
    · ipureintro; exact Int.le_refl _
    iExactEq Hsl; simp
  isplitr
  · imodintro
    iintro %i %key %vv ⟨%Hkey, %Hvv⟩ HP
    iNamed HP
    wp_auto
    wp_apply (wp_map_lookup2 (K := GoString) (V := Unit) go.string) $$ He as He
    wp_apply wp_slice_literal (V := GoString) [key]
    isplitr
    · ipureintro; rfl
    iintro %lit ⟨Hlit, -⟩
    wp_auto
    wp_apply (wp_slice_append (V := GoString)) $$ [$Hsl $Hcap $Hlit] as %sl' ⟨Hsl, Hcap, -⟩
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists _, _
    simp only [named]
    have Htake : keys.take (i + 1).toNat = keys.take i.toNat ++ [key] := by
      rw [show (i + 1).toNat = i.toNat + 1 by omega]
      rw [List.take_add_one, Hkey]; rfl
    rw [Htake]
    iframe
    ipureintro; omega
  iintro HP Hm
  iNamed HP
  rw [Int.toNat_natCast, ← Hklen, List.take_length]
  wp_auto
  wp_apply wp_map_len $$ He as He
  rw [show GMap.size (∅ : GMap GoString Unit) = 0 from GMap.size_empty]
  wp_auto
  iapply HΦ
  iframe
  ipureintro
  exact ⟨Hknodup, Hkset⟩

end proof

end EtcdGrove
end Perennial
