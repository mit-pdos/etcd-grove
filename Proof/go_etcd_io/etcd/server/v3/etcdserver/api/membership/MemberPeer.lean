/- A member exposing the peer slice that a caller continues to read after a save. -/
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

/-- As `memberAt`, retaining the address of the peer URLs. -/
def membership.memberAtPeer (m : Loc) (pu : GoSlice) (q : Qp) (mm : apply.MemberM) : IProp GF :=
  iprop(⌜m ≠ null⌝ ∗ ∃ cu : GoSlice,
    membership.mIDAddr m ↦{DFrac.own q} mm.id ∗ membership.mPeerURLsAddr m ↦{DFrac.own q} pu ∗
    membership.mIsLearnerAddr m ↦{DFrac.own q} mm.isLearner ∗
    membership.mNameAddr m ↦{DFrac.own q} mm.name ∗
    membership.mClientURLsAddr m ↦{DFrac.own q} cu ∗ pu ↦*{DFrac.own q} mm.peerURLs ∗
    cu ↦*□ mm.clientURLs ∗ ⌜(mm.peerNil = true ↔ pu = slice.nil) ∧
      membership.mRaftAttrAddr m ≠ null ∧ membership.mAttrAddr m ≠ null⌝)

theorem membership.memberAt_peer (m : Loc) (q : Qp) (mm : apply.MemberM) :
    membership.memberAt (GF := GF) m q mm ⊣⊢ ∃ pu, membership.memberAtPeer m pu q mm := by
  unfold membership.memberAt membership.memberAtPeer
  constructor
  · iintro ⟨%hn, %pu, H⟩
    iexists pu
    iframe H
    ipureintro; exact hn
  · iintro ⟨%pu, %hn, H⟩
    isplitr
    · ipureintro; exact hn
    iexists pu
    iexact H

end spec

end EtcdGrove
end Perennial
