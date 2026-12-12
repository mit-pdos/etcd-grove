/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/buildConfStateFromV3store.lean` (bootstrap restart S1,
2026-11-29). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.buildConfStateFromV3store
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.NewMembershipBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.confStateFromMembers

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The read members' IDs and learner flags, made read-only**: each record of the backend's read at `bk`
(`membership.membersRead`) has its key as its ID and `membership.learnerOfBk bk` of it as its flag. -/
theorem membersRead_persist (mp : Loc) (bk : GMap GoString backend.BktData) :
    membership.membersRead (GF := GF) mp (membership.membersOfBk bk).1 ⊢ |==> ∃ ml : GMap w64 Loc,
      mp ↦$ ml ∗ ⌜∀ k, (ml !! k).isSome = ((membership.membersOfBk bk).1 !! k).isSome⌝ ∗
      □ (∀ (key : w64) (p : Loc), ⌜ml !! key = some p⌝ -∗
        membership.mIDAddr p ↦□ id key ∗ membership.mIsLearnerAddr p ↦□ membership.learnerOfBk bk key) := by
  iintro Hr
  iunfold membership.membersRead at Hr
  icases Hr with ⟨%ml, Hmp, %hdom, Hbig⟩
  imod (big_sepM_mono_bupd
    (fun k l => iprop(∃ (pus : List GoString) (il : Bool),
      ⌜(membership.membersOfBk bk).1 !! k = some (pus, il)⌝ ∗ membership.memberReadAt (GF := GF) l k pus il))
    (fun k l => iprop(membership.mIDAddr l ↦□ id k ∗
      membership.mIsLearnerAddr l ↦□ membership.learnerOfBk bk k))
    ml (emp : IProp GF)) $$ [] [Hbig] with ⟨-, #Hbig⟩
  · iintro !> %k %l %_ ⟨-, %pus, %il, %hk, Hm⟩
    iunfold membership.memberReadAt at Hm
    icases Hm with ⟨%pu, %_, Hid, -, -, Hil⟩
    ipersist Hid
    ipersist Hil
    have hl : membership.learnerOfBk bk k = il := by
      unfold membership.learnerOfBk; rw [hk]; rfl
    rw [hl]
    imodintro
    isplitr; · iempintro
    simp only [id]
    iframe Hid Hil
  · isplitr; · iempintro
    iexact Hbig
  imodintro
  iexists ml
  iframe Hmp
  isplitr; · ipureintro; exact hdom
  iintro !> %key %p %hp
  iapply (BigSepM.bigSepM_lookup (Φ := fun k l => iprop(membership.mIDAddr l ↦□ id k ∗
      membership.mIsLearnerAddr l ↦□ membership.learnerOfBk bk k)) hp) $$ Hbig

theorem buildConfStateFromV3store.wp_proof
    (hNMB : schema.NewMembershipBackend.spec (GF := GF) (hG := hG))
    (hMR : schema.membershipBackend.MustReadMembersFromBackend.spec (GF := GF) (hG := hG)) :
    buildConfStateFromV3store.spec (GF := GF) (hG := hG) := by
  intro lg d W Pk Pr bk hdec hm hmr
  wp_start as ⟨%hlg, #HB, Hpl, Htk, #Hnc, Hrb⟩
  ihave #Psch : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply hNMB as %mbl ⟨#Hmblg, #Hmblb⟩
  (try wp_auto)
  wp_apply (hMR mbl lg d W Pk Pr bk hdec hm hmr) $$ [Hpl Htk Hrb] as %mp %rp ⟨Hpl, Htk, Hrb, Hmr, -⟩
  · iframe #; iframe; ipureintro; exact hlg
  ihave Hmr := membership.membersReadT_read mp bk $$ Hmr
  imod membersRead_persist mp bk $$ Hmr with ⟨%ml, Hmp, %hdom, #Hmembers⟩
  (try wp_auto)
  wp_apply wp_confStateFromMembers mp ml (DFrac.own 1) id (membership.learnerOfBk bk)
    $$ [$Hmp $Hmembers] as %cs ⟨-, %keys, %hk, Hv, Hl⟩
  obtain ⟨hkeys, hnodup, hshape⟩ := hk
  (try wp_auto)
  iapply HΦ
  iframe Hpl Htk Hrb
  iexists keys
  simp only [List.map_id]
  iframe Hv Hl
  ipureintro
  refine ⟨fun k => (hkeys k).trans (by rw [hdom k]), hnodup, hshape⟩

end proof

end EtcdGrove
end Perennial
