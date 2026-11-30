/-
**`MembersByID`'s sort** (moved out of `RaftCluster__Members.lean`, bootstrap restart S3, 2026-11-30, so
that the owned cluster's `Members()` proof, `RaftCluster__MembersOwned.lean`, shares it): the order of
`MembersByID` a strict weak order, and the sorter over a slice of (pointer, id) members. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MembersByID__Len
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MembersByID__Less
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MembersByID__Swap
public import Spec.sort.Sort

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The order of `MembersByID` (ids, unsigned) is a strict weak order. -/
theorem membership.idLt_swo :
    slices.StrictWeakOrder (fun a b : Loc × w64 => decide (uint.Z a.2 < uint.Z b.2) = true) := by
  simp only [decide_eq_true_eq]
  exact {
    strict_weak_order_irrefl := fun _ => Int.lt_irrefl _
    strict_weak_order_trans := fun _ _ _ h1 h2 => Int.lt_trans h1 h2
    strict_weak_order_equiv := {
      refl := fun _ => ⟨Int.lt_irrefl _, Int.lt_irrefl _⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun h1 h2 => ⟨by omega, by omega⟩ } }

/-- What `MembersByID`, a sorter over the slice `sl`, holds: the pointers of `l`, the members
(owned) with their ids. -/
def membership.sorterR (sl : GoSlice) (l : List (Loc × w64)) : IProp GF :=
  iprop(sl ↦* l.map Prod.fst ∗ [∗list] p ∈ l, membership.memberIs p.1 p.2)

/-- `MembersByID` over the slice `sl` sorts the (pointer, id) list of its members. -/
theorem membership.sorter_byID
    (hLen : membership.MembersByID.Len.spec (GF := GF) (hG := hG))
    (hLess : membership.MembersByID.Less.spec (GF := GF) (hG := hG))
    (hSwap : membership.MembersByID.Swap.spec (GF := GF) (hG := hG)) (sl : GoSlice) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ⊢
      sorterSpec (interface.mk go_etcd_io.etcd.server.v3.etcdserver.api.membership.MembersByID.ty #sl)
        (membership.sorterR sl) (fun a b => decide (uint.Z a.2 < uint.Z b.2)) := by
  iintro #Hpkg
  unfold sorterSpec membership.sorterR
  isplitr
  · imodintro
    iintro %l
    iintro !> %Φ ⟨Hs, Hk⟩ HΦ
    wp_apply (hLen sl (l.map Prod.fst) (DFrac.own 1)) $$ [$Hs] as Hs
    rw [List.length_map]
    iapply HΦ
    iframe
  isplitr
  · imodintro
    iintro %l %i %j %a %b %Hij
    iintro !> %Φ ⟨Hs, Hk⟩ HΦ
    wp_apply (hLess sl l (DFrac.own 1) i j a b) $$ [$Hs $Hk] as ⟨Hs, Hk⟩
    · ipureintro; exact Hij
    iapply HΦ
    iframe
  imodintro
  iintro %l %i %j %a %b %Hij
  iintro !> %Φ ⟨Hs, Hk⟩ HΦ
  obtain ⟨hi, hj, ha, hb⟩ := Hij
  have hp : l.Perm ((l.set (sint.nat i) b).set (sint.nat j) a) :=
    slices.swap_perm l (sint.nat j) (sint.nat i) b a hb ha
  wp_apply (hSwap sl (l.map Prod.fst) i j a.1 b.1) $$ [$Hs] as Hs
  · ipureintro
    refine ⟨hi, hj, ?_, ?_⟩
    · rw [List.getElem?_map, ha]; rfl
    · rw [List.getElem?_map, hb]; rfl
  iapply HΦ
  rw [List.map_set, List.map_set]
  iframe Hs
  iapply (BigSepL.bigSepL_perm (PROP := IProp GF)
    (Φ := fun (x : Loc × w64) => membership.memberIs (GF := GF) x.1 x.2) hp).1
  iexact Hk

end proof

end EtcdGrove
end Perennial
