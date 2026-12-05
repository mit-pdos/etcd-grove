/-
`MembersByID` sorting member records with their values (#85 imb leg, 2026-12-04): `sorter_byIDVals`, over
`MembersByID.Less.specVals`, as `MembersSort.lean`'s `sorter_byID` over `Less.spec`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MembersSort
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MembersByID__LessVals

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

/-- What `MembersByID`, a sorter over the slice `sl`, holds: the pointers of `l`, the members (owned)
with their values. -/
def membership.sorterRV (sl : GoSlice) (l : List (Loc × apply.MemberM)) : IProp GF :=
  iprop(sl ↦* l.map Prod.fst ∗ [∗list] p ∈ l, membership.memberOwnV p.1 p.2)

/-- `MembersByID` over the slice `sl` sorts the (pointer, value) list of its members by id. -/
theorem membership.sorter_byIDVals
    (hLen : membership.MembersByID.Len.spec (GF := GF) (hG := hG))
    (hLess : membership.MembersByID.Less.specVals (GF := GF) (hG := hG))
    (hSwap : membership.MembersByID.Swap.spec (GF := GF) (hG := hG)) (sl : GoSlice) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ⊢
      sorterSpec (interface.mk go_etcd_io.etcd.server.v3.etcdserver.api.membership.MembersByID.ty #sl)
        (membership.sorterRV sl) (fun a b => decide (uint.Z a.2.id < uint.Z b.2.id)) := by
  iintro #Hpkg
  unfold sorterSpec membership.sorterRV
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
    (Φ := fun (x : Loc × apply.MemberM) => membership.memberOwnV (GF := GF) x.1 x.2) hp).1
  iexact Hk

end proof

end EtcdGrove
end Perennial

end
