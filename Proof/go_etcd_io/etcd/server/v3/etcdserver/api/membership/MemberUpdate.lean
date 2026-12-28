/- Replacing a member value without changing its map entry. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The member at `id` of the members map, borrowed, given back at any value (the map's values updated). -/
theorem membership.memMembers_acc (q : Qp) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM)
    (id : w64) (m : Loc) (h : ms !! id = some m) :
    ([∗map] k ↦ x ∈ ms, membership.memberAt (GF := GF) x q ((mem !! k).getD default)) ⊢
      membership.memberAt m q ((mem !! id).getD default) ∗
      ∀ mm' : apply.MemberM, membership.memberAt m q mm' -∗
        [∗map] k ↦ x ∈ ms, membership.memberAt x q (((GMap.insert id mm' mem) !! k).getD default) := by
  iintro H
  icases (BigSepM.bigSepM_delete (Φ := fun k x => membership.memberAt (GF := GF) x q
    ((mem !! k).getD default)) h).1 $$ H with ⟨Hm, H⟩
  iframe Hm
  iintro %mm' Hm'
  iapply (BigSepM.bigSepM_delete (Φ := fun k x => membership.memberAt (GF := GF) x q
    (((GMap.insert id mm' mem) !! k).getD default)) h).2
  isplitl [Hm']
  · rw [GMap.lookup_insert]
    simp only [Option.getD_some]
    iexact Hm'
  iapply BigSepM.bigSepM_mono (fun {k _} hk => by
    have hne : id ≠ k := fun he => by
      rw [Iris.Std.LawfulPartialMap.get?_delete_eq he] at hk; cases hk
    rw [GMap.lookup_insert_ne _ _ hne]) $$ H

/-- The keys of the two maps, a present key's value replaced. -/
theorem membership.memDom_set (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM) (id : w64)
    (m : Loc) (mm' : apply.MemberM) (h : membership.memDom ms mem) (hm : ms !! id = some m) :
    membership.memDom ms (GMap.insert id mm' mem) := by
  have h' := membership.memDom_insert ms mem id m mm' h
  rwa [GMap.insert_id _ _ _ hm] at h'

end spec

end EtcdGrove
end Perennial
