/-
The members of a cluster with their values, as `Members()` returns them (#85 imb leg, 2026-12-04,
`notes/bootstrap-imb-leg.md` P1): a member record owned at a value (`memberOwnV`, `Clone.specVals`'s
post) and the values of a members map in some order of its keys (`memVals`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs
public import Perennial.Proof.slices.SortBasics

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-- **The values of the members map `mem`, in some order of its keys** (pure): `vs` lists each member
of `mem` once. -/
def membership.memVals (mem : GMap w64 apply.MemberM) (vs : List apply.MemberM) : Prop :=
  ∃ keys : List w64, keys.Nodup ∧ (∀ k, k ∈ keys ↔ (mem !! k).isSome) ∧
    vs.Perm (keys.map (fun k => (mem !! k).getD default))

/-- `memVals` is closed under permutation. -/
theorem membership.memVals_perm (mem : GMap w64 apply.MemberM) (vs vs' : List apply.MemberM)
    (h : membership.memVals mem vs) (hp : vs'.Perm vs) : membership.memVals mem vs' := by
  obtain ⟨keys, hnd, hk, hv⟩ := h
  exact ⟨keys, hnd, hk, hp.trans hv⟩

/-- The order of `MembersByID` on records with their values (ids, unsigned) is a strict weak order. -/
theorem membership.idLtV_swo :
    slices.StrictWeakOrder
      (fun a b : Loc × apply.MemberM => decide (uint.Z a.2.id < uint.Z b.2.id) = true) := by
  simp only [decide_eq_true_eq]
  exact {
    strict_weak_order_irrefl := fun _ => Int.lt_irrefl _
    strict_weak_order_trans := fun _ _ _ h1 h2 => Int.lt_trans h1 h2
    strict_weak_order_equiv := {
      refl := fun _ => ⟨Int.lt_irrefl _, Int.lt_irrefl _⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun h1 h2 => ⟨by omega, by omega⟩ } }

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A member record at `m` with the value `mm`, owned** (what `Clone` returns, `Clone.specVals`): its
fields at `mm`'s values, its two URL slices' elements owned. -/
def membership.memberOwnV (m : Loc) (mm : apply.MemberM) : IProp GF :=
  iprop(⌜m ≠ null⌝ ∗ ∃ (pu cu : GoSlice), membership.mIDAddr m ↦ mm.id ∗
    membership.mPeerURLsAddr m ↦ pu ∗ membership.mIsLearnerAddr m ↦ mm.isLearner ∗
    membership.mNameAddr m ↦ mm.name ∗ membership.mClientURLsAddr m ↦ cu ∗ pu ↦* mm.peerURLs ∗
    cu ↦* mm.clientURLs)

/-- The id field of an owned member record, and the way back. -/
theorem membership.memberOwnV_id_acc (m : Loc) (mm : apply.MemberM) :
    membership.memberOwnV (GF := GF) m mm ⊢
      membership.mIDAddr m ↦ mm.id ∗ (membership.mIDAddr m ↦ mm.id -∗ membership.memberOwnV m mm) := by
  unfold membership.memberOwnV
  iintro ⟨%Hnn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus⟩
  iframe Hid
  iintro Hid
  isplitr
  · ipureintro; exact Hnn
  iexists pu, cu
  iframe

/-- An owned member record at a value is one at its id (`memberIs`). -/
theorem membership.memberOwnV_memberIs (m : Loc) (mm : apply.MemberM) :
    membership.memberOwnV (GF := GF) m mm ⊢ membership.memberIs m mm.id := by
  unfold membership.memberOwnV membership.memberIs
  iintro ⟨%Hnn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus⟩
  isplitr
  · ipureintro; exact Hnn
  iexists pu, cu, mm.isLearner, mm.name, mm.peerURLs, mm.clientURLs
  iframe

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions] in
/-- Owned member records at values, with their attribute addresses non-null, are owned members
(`membersAt`'s). -/
theorem membership.membersOwnV_own (l : List (Loc × apply.MemberM))
    (hn : ∀ p ∈ l, membership.mRaftAttrAddr p.1 ≠ null ∧ membership.mAttrAddr p.1 ≠ null) :
    ([∗list] p ∈ l, membership.memberOwnV (GF := GF) p.1 p.2) ⊢
      [∗list] m ∈ l.map Prod.fst, membership.ownMember m := by
  have h := membership.membersL_own (GF := GF) (l.map (fun p => (p.1, p.2.id)))
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hn q hq)
  have he : (l.map (fun p => (p.1, p.2.id))).map Prod.fst = l.map Prod.fst := by
    rw [List.map_map]; rfl
  rw [he, BigSepL.bigSepL_map] at h
  exact (BigSepL.bigSepL_mono (fun _ => membership.memberOwnV_memberIs _ _)).trans h

/-- The record of `l` at the index `k`, and the way back. -/
theorem membership.membersV_acc (l : List (Loc × apply.MemberM)) (k : Nat) (x : Loc × apply.MemberM)
    (h : l[k]? = some x) :
    ([∗list] p ∈ l, membership.memberOwnV (GF := GF) p.1 p.2) ⊢
      membership.memberOwnV x.1 x.2 ∗
        (membership.memberOwnV x.1 x.2 -∗ [∗list] p ∈ l, membership.memberOwnV p.1 p.2) := by
  have hs : l.set k x = l := by
    apply List.ext_getElem?
    intro n
    rw [List.getElem?_set]
    split
    · rename_i hn; subst hn; rw [h]; simp [(List.getElem?_eq_some_iff.1 h).1]
    · rfl
  refine (BigSepL.bigSepL_lookup_acc (PROP := IProp GF)
    (Φ := fun (_ : Nat) (y : Loc × apply.MemberM) => membership.memberOwnV (GF := GF) y.1 y.2) h).1.trans ?_
  iintro ⟨H, Hw⟩
  iframe H
  iintro H
  ihave Hr := Hw $$ %x H
  rw [hs]
  iexact Hr

end defs

end EtcdGrove
end Perennial

end
