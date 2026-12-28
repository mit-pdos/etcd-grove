/-
**A member's record, whole**, from the cluster's per-field ownership of it (`memberAt`): the record's points-to, its
URL slices, the model's `json.Marshal` of it, and the way back (`memberAt_rec`). What reads the record as one value
(`json.Marshal(m)`, `fmt`'s `%+v` of `m`) takes it. Moved out of `MustSaveMemberToBackend`'s proof (2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MemberPeer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonMemberEnc

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section member
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open go_etcd_io.etcd.server.v3.etcdserver.api

/-- The record of a member of value `mm` whose URL slices are `pu`, `cu`. -/
abbrev membership.memberRec (mm : apply.MemberM) (pu cu : GoSlice) : membership.Member :=
  membership.Member.mk mm.id (membership.RaftAttributes.mk pu mm.isLearner)
    (membership.Attributes.mk mm.name cu)

open Classical in
/-- **The model's `json.Marshal` of a member's record is `apply.memberEnc`** of its value, the peer-URL slice's
nil-ness the value's flag. -/
theorem membership.memberJson_rec (mm : apply.MemberM) (pu cu : GoSlice)
    (hpn : mm.peerNil = true ↔ pu = slice.nil) (hp : pu = slice.nil → mm.peerURLs = [])
    (hc : cu = slice.nil → mm.clientURLs = []) :
    membership.memberJson (membership.memberRec mm pu cu) mm.peerURLs mm.clientURLs =
      apply.memberEnc mm := by
  rw [membership.memberJson_eq_encB _ _ _ hp hc]
  have hb : decide (pu = slice.nil) = mm.peerNil :=
    Bool.eq_iff_iff.mpr ⟨fun h => hpn.2 (of_decide_eq_true h), fun h => decide_eq_true (hpn.1 h)⟩
  try simp only []
  rw [hb]
  rfl

/-- **A member's record, whole** (msm-noax): `memberAt m 1 mm` is the record's points-to (`typedPointsto_combine`,
at the member and at its two embedded structs, whose addresses `memberAt` holds non-nil), its URL slices, the
model's `json.Marshal` of it, and the way back. -/
theorem membership.memberAtPeer_rec (m : Loc) (mm : apply.MemberM) (pu : GoSlice) :
    membership.memberAtPeer (GF := GF) m pu 1 mm ⊢ ∃ cu : GoSlice,
      m ↦ membership.memberRec mm pu cu ∗ pu ↦* mm.peerURLs ∗ cu ↦*□ mm.clientURLs ∗
      ⌜membership.memberJson (membership.memberRec mm pu cu) mm.peerURLs mm.clientURLs =
        apply.memberEnc mm⌝ ∗
      (m ↦ membership.memberRec mm pu cu -∗ pu ↦* mm.peerURLs -∗ membership.memberAtPeer m pu 1 mm) := by
  unfold membership.memberAtPeer
  iintro ⟨%Hnn, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, #Hcus, %Hpn⟩
  obtain ⟨hpn, hra, hat⟩ := Hpn
  ihave %Hpul := ownSlice_len _ _ _ $$ Hpus
  ihave %Hcul := ownSlice_len _ _ _ $$ Hcus
  have hp : pu = slice.nil → mm.peerURLs = [] := fun h => by
    subst h; exact List.eq_nil_of_length_eq_zero (by rw [Hpul.1]; rfl)
  have hc : cu = slice.nil → mm.clientURLs = [] := fun h => by
    subst h; exact List.eq_nil_of_length_eq_zero (by rw [Hcul.1]; rfl)
  ihave Hra : (membership.mRaftAttrAddr m ↦ membership.RaftAttributes.mk pu mm.isLearner : IProp GF)
    $$ [Hpu Hil]
  · iapply typedPointsto_combine _ _ _ hra
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hat : (membership.mAttrAddr m ↦ membership.Attributes.mk mm.name cu : IProp GF) $$ [Hnm Hcu]
  · iapply typedPointsto_combine _ _ _ hat
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iexists cu
  isplitl [Hid Hra Hat]
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iframe Hpus Hcus
  isplitr
  · ipureintro; exact membership.memberJson_rec mm pu cu hpn hp hc
  iintro Hm Hpus
  iStructNamed Hm
  iStructNamed RaftAttributes
  iStructNamed Attributes
  isplitr; (ipureintro; exact Hnn)
  iexists cu
  iframe
  try iframe Hcus
  try (ipureintro; exact ⟨hpn, hra, hat⟩)

theorem membership.memberAt_rec (m : Loc) (mm : apply.MemberM) :
    membership.memberAt (GF := GF) m 1 mm ⊢ ∃ pu cu : GoSlice,
      m ↦ membership.memberRec mm pu cu ∗ pu ↦* mm.peerURLs ∗ cu ↦*□ mm.clientURLs ∗
      ⌜membership.memberJson (membership.memberRec mm pu cu) mm.peerURLs mm.clientURLs =
        apply.memberEnc mm⌝ ∗
      (m ↦ membership.memberRec mm pu cu -∗ pu ↦* mm.peerURLs -∗ membership.memberAt m 1 mm) := by
  iintro Hm
  icases (membership.memberAt_peer m 1 mm).1 $$ Hm with ⟨%pu, Hm⟩
  icases membership.memberAtPeer_rec m mm pu $$ Hm with ⟨%cu, Hm, Hpus, Hcus, %Hjs, Hback⟩
  iexists pu, cu
  iframe Hm Hpus Hcus
  isplitr; (ipureintro; exact Hjs)
  iintro Hm Hpus
  iapply (membership.memberAt_peer m 1 mm).2
  iexists pu
  iapply Hback $$ Hm Hpus

end member

end EtcdGrove
end Perennial
