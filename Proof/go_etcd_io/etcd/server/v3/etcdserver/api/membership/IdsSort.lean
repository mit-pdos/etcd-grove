/-
The members' ids sorted (claim #34, stage 2, 2026-11-25; moved out of `RaftCluster__MemberIDs.lean`,
#85, 2026-12-05, for the shared cluster's `MemberIDs` too): `IDSlice`'s `sort.Interface` over a slice of
ids, unsigned (`sorter_ids`, over `Len`/`Less`/`Swap`'s specs), and a sorted permutation of distinct
keys is `idsSorted`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Build
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.IDSlice__Len
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.IDSlice__Less
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.IDSlice__Swap
public import Spec.sort.Sort

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-- The unsigned order of ids is a strict weak order. -/
theorem membership.w64Lt_swo :
    slices.StrictWeakOrder (fun a b : w64 => decide (uint.Z a < uint.Z b) = true) := by
  simp only [decide_eq_true_eq]
  exact {
    strict_weak_order_irrefl := fun _ => Int.lt_irrefl _
    strict_weak_order_trans := fun _ _ _ h1 h2 => Int.lt_trans h1 h2
    strict_weak_order_equiv := {
      refl := fun _ => ⟨Int.lt_irrefl _, Int.lt_irrefl _⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun h1 h2 => ⟨by omega, by omega⟩ } }

/-- **A sorted permutation of the keys is `idsSorted`**: distinct, the keys, strictly ascending. -/
theorem membership.idsSorted_of_sort (mem : GMap w64 apply.MemberM) (keys l' : List w64)
    (hk : ∀ k, k ∈ keys ↔ (mem !! k).isSome) (hnd : keys.Nodup) (hp : keys.Perm l')
    (hs : ∀ (i j : Nat) (a b : w64), l'[i]? = some a → l'[j]? = some b → i < j →
      decide (uint.Z b < uint.Z a) = false) :
    membership.idsSorted mem l' := by
  have hnd' : l'.Nodup := hp.nodup_iff.1 hnd
  refine ⟨hnd', fun k => (hp.mem_iff).symm.trans (hk k), ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have h := hs i j l'[i] l'[j] (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij
  have hne : l'[i] ≠ l'[j] := by
    intro he
    have := (hnd'.getElem_inj).1 he
    omega
  have hne' : l'[i].toNat ≠ l'[j].toNat := fun he => hne (BitVec.eq_of_toNat_eq he)
  simp only [decide_eq_false_iff_not, uint.Z] at h
  omega

section sorter
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `IDSlice` over the slice `sl` sorts the ids it holds, unsigned. -/
theorem membership.sorter_ids
    (hLen : types.IDSlice.Len.spec (GF := GF) (hG := hG))
    (hLess : types.IDSlice.Less.spec (GF := GF) (hG := hG))
    (hSwap : types.IDSlice.Swap.spec (GF := GF) (hG := hG)) (sl : GoSlice) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types ⊢
      sorterSpec (interface.mk go_etcd_io.etcd.client.pkg.v3.types.IDSlice.ty #sl)
        (fun l : List w64 => (sl ↦* l : IProp GF)) (fun a b => decide (uint.Z a < uint.Z b)) := by
  iintro #Hpkg
  unfold sorterSpec
  isplitr
  · imodintro
    iintro %l
    iintro !> %Φ Hs HΦ
    wp_apply (hLen sl l (DFrac.own 1)) $$ [$Hs] as Hs
    iapply HΦ
    iexact Hs
  isplitr
  · imodintro
    iintro %l %i %j %a %b %Hij
    iintro !> %Φ Hs HΦ
    obtain ⟨hi, hj, ha, hb⟩ := Hij
    wp_apply (hLess sl l (DFrac.own 1) i j a b hi hj ha hb) $$ [$Hs] as Hs
    iapply HΦ
    iexact Hs
  imodintro
  iintro %l %i %j %a %b %Hij
  iintro !> %Φ Hs HΦ
  obtain ⟨hi, hj, ha, hb⟩ := Hij
  wp_apply (hSwap sl l i j a b hi hj ha hb) $$ [$Hs] as Hs
  iapply HΦ
  iexact Hs

end sorter

end EtcdGrove
end Perennial
