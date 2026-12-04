/-
**The cluster built from a list of members** (#85, 2026-12-04): the vocabulary of
`NewClusterFromMembers`' spec (`cluster.go:97-104`: `c.members[m.ID] = m` for each member, in the
slice's order, so the last member of each id wins). A defs module.

- `locsOfList ls mms`: the members map of the records `ls` with the values `mms` (pairwise), each
  record under its value's id; `memOfList mms` (`Build`) is the values' map.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.BuildLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api

/-- **The members map of the records `ls` with the values `mms`** (pairwise): each record under its
value's id, inserted in the list's order (a later record of an id replaces an earlier one). -/
def membership.locsOfList (ls : List Loc) (mms : List apply.MemberM) : GMap w64 Loc :=
  (ls.zip mms).foldl (fun ms p => ms.insert p.2.id p.1) ∅

/-- `locsOfList` of one more record. -/
theorem membership.locsOfList_take_succ (ls : List Loc) (mms : List apply.MemberM) (i : Nat)
    (l : Loc) (mm : apply.MemberM) (hl : ls[i]? = some l) (hm : mms[i]? = some mm) :
    membership.locsOfList (ls.take (i + 1)) (mms.take (i + 1)) =
      (membership.locsOfList (ls.take i) (mms.take i)).insert mm.id l := by
  have hil := (List.getElem?_eq_some_iff.1 hl).1
  have him := (List.getElem?_eq_some_iff.1 hm).1
  unfold membership.locsOfList
  rw [List.take_add_one, List.take_add_one, hl, hm]
  simp only [Option.toList_some]
  rw [List.zip_append (by simp only [List.length_take]; omega), List.foldl_append]
  rfl

/-- `memOfList` of one more value. -/
theorem membership.memOfList_take_succ (mms : List apply.MemberM) (i : Nat) (mm : apply.MemberM)
    (hm : mms[i]? = some mm) :
    membership.memOfList (mms.take (i + 1)) = (membership.memOfList (mms.take i)).insert mm.id mm := by
  rw [List.take_add_one, hm]
  simp only [Option.toList_some]
  exact membership.memOfList_append _ _

/-- A list from its `i`-th element on. -/
theorem membership.drop_eq_cons_of_getElem? {α : Type} (l : List α) (i : Nat) (x : α)
    (h : l[i]? = some x) : l.drop i = x :: l.drop (i + 1) := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.drop_eq_getElem_cons hi, hx]

end EtcdGrove
end Perennial
