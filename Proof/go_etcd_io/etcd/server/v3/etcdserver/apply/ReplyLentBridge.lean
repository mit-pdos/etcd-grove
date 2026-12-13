/-
**The apply layer's replies, lent to `proto.Size`** (#81 route R-W, D7; F1's fix): each answer that
`dispatch`'s deferred `txn.WarnOfExpensiveRequest`/`WarnOfFailedRequest` sizes, as the lent view its
`PbModelSize.specHdrLent` triple takes (`PbReplyLent.lean`: the header's fields at full fractions, its
other fields frozen, both levels' hidden cells in protobuf's invariant), and back.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbReplyLent

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A successful compaction's reply, lent** (`apply.cmpRespOk` as `compactRespLent` at full
fractions), with the way back. -/
theorem apply.cmpRespOk_lent (rp : Loc) :
    apply.cmpRespOk (GF := GF) rp ⊢ ∃ c : CompactRespC,
      compactRespLent rp (DFrac.own 1) (DFrac.own 1) c ∗
      (compactRespLent rp (DFrac.own 1) (DFrac.own 1) c -∗ apply.cmpRespOk rp) := by
  iintro H0
  iunfold apply.cmpRespOk at H0
  icases H0 with ⟨%Hn, %h, #HH, %Hhn, Hids, ⟨%rv, HR⟩, #Hp1, #Hp2⟩
  iunfold apply.hdrFields at Hids
  icases Hids with ⟨%c0, %m0, %t0, %l0, H1, H2, H3, H4⟩
  iexists ⟨some ⟨c0, m0, rv, t0, l0, []⟩, []⟩
  isplitl [H1 H2 H3 H4 HR]
  · iunfold compactRespLent
    iunfold compactRespSubsLent
    isplitr
    · ipureintro; exact Hn
    isplitl
    · iexists h
      iframe HH
      simp only [optHdrLent, hdrLent, hdrFieldsQ]
      iframe Hp2 H1 H2 H3 H4 HR
      ipureintro; exact ⟨Hhn, ufWire_nil _⟩
    isplitr
    · iexact Hp1
    · ipureintro; exact ufWire_nil _
  · iintro Hl
    iunfold compactRespLent at Hl
    iunfold compactRespSubsLent at Hl
    icases Hl with ⟨-, ⟨%ph, #HH', Hh⟩, -, -⟩
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e
    simp only [optHdrLent, hdrLent, hdrFieldsQ]
    icases Hh with ⟨-, ⟨H1, H2, H3, H4, H5⟩, -, -⟩
    iunfold apply.cmpRespOk
    isplitr
    · ipureintro; exact Hn
    iexists h
    iframe HH Hp1 Hp2
    isplitr
    · ipureintro; exact Hhn
    isplitl [H1 H2 H4 H5]
    · iunfold apply.hdrFields
      iexists _, _, _, _
      iframe H1 H2 H4 H5
    iexists _; iexact H3

/-- **A granted lease's response header, lent** (`apply.grantHdr`: the ids at full fraction, the
revision read-only), with the way back. -/
theorem apply.grantHdr_lent (E : apply.AEnv GF) (log : mvcc.Log) (hf : Loc) :
    apply.grantHdr (GF := GF) E log hf ⊢ ∃ (h : Loc) (hc : HdrC), hf ↦□ h ∗
      hdrLent h (DFrac.own 1) DFrac.discard hc ∗
      (hdrLent h (DFrac.own 1) DFrac.discard hc -∗ apply.grantHdr E log hf) := by
  iintro H0
  iunfold apply.grantHdr at H0
  icases H0 with ⟨Hown, %h, %rv, #HH, #HR, #Hnx, #Hlb, %Hrv, #Hp⟩
  iunfold txn.respHdrOwn at Hown
  icases Hown with ⟨%h', #HH', %Hhn, %c0, %m0, %t0, %l0, H1, H2, H3, H4⟩
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e
  iexists h, ⟨c0, m0, rv, t0, l0, []⟩
  iframe HH
  isplitl [H1 H2 H3 H4]
  · simp only [hdrLent, hdrFieldsQ]
    iframe Hp H1 H2 H3 H4 HR
    ipureintro; exact ⟨Hhn, ufWire_nil _⟩
  · iintro Hl
    simp only [hdrLent, hdrFieldsQ]
    icases Hl with ⟨-, ⟨H1, H2, -, H4, H5⟩, -, -⟩
    iunfold apply.grantHdr
    isplitl [H1 H2 H4 H5]
    · iunfold txn.respHdrOwn
      iexists h
      iframe HH
      isplitr
      · ipureintro; exact Hhn
      iexists _, _, _, _
      iframe H1 H2 H4 H5
    iexists h, rv
    iframe HH HR Hnx Hlb Hp
    ipureintro; exact Hrv

/-- **A granted lease's reply, lent** (`apply.grantRespIs` as `leaseGrantRespLent`), with the way back. -/
theorem apply.grantRespIs_lent (E : apply.AEnv GF) (r : Loc) (g : apply.LeaseGrantModel) :
    apply.grantRespIs (GF := GF) E r g ⊢ ∃ c : LeaseGrantRespC,
      leaseGrantRespLent r (DFrac.own 1) DFrac.discard c ∗
      (leaseGrantRespLent r (DFrac.own 1) DFrac.discard c -∗ apply.grantRespIs E r g) := by
  iintro H0
  iunfold apply.grantRespIs at H0
  icases H0 with ⟨%Hn, #HI, ⟨%t, #HT, %Ht⟩, ⟨%e, #HE⟩, ⟨%log, Hg⟩, #Hp⟩
  icases apply.grantHdr_lent E log _ $$ Hg with ⟨%h, %hc, #HH, Hl, Hback⟩
  iexists ⟨some hc, g.id, t, e, []⟩
  isplitl [Hl]
  · iunfold leaseGrantRespLent
    iunfold leaseGrantRespSubsLent
    isplitr
    · ipureintro; exact Hn
    isplitl
    · iexists h
      iframe HH HI HT HE
      simp only [optHdrLent]
      iexact Hl
    isplitr
    · iexact Hp
    · ipureintro; exact ufWire_nil _
  · iintro Hl
    iunfold leaseGrantRespLent at Hl
    iunfold leaseGrantRespSubsLent at Hl
    icases Hl with ⟨-, ⟨%ph, #HH', -, -, -, Hh⟩, -, -⟩
    ihave %e' := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e'
    simp only [optHdrLent]
    iunfold apply.grantRespIs
    isplitr
    · ipureintro; exact Hn
    iframe HI Hp
    isplitr
    · iexists t; iframe HT; ipureintro; exact Ht
    isplitr
    · iexists e; iexact HE
    iexists log
    iapply Hback $$ Hh

/-- **A revocation's reply, lent** (`apply.revokeRespIs` as `leaseRevokeRespLent`), with the way back. -/
theorem apply.revokeRespIs_lent (E : apply.AEnv GF) (r : Loc) :
    apply.revokeRespIs (GF := GF) E r ⊢ ∃ c : LeaseRevokeRespC,
      leaseRevokeRespLent r (DFrac.own 1) DFrac.discard c ∗
      (leaseRevokeRespLent r (DFrac.own 1) DFrac.discard c -∗ apply.revokeRespIs E r) := by
  iintro H0
  iunfold apply.revokeRespIs at H0
  icases H0 with ⟨%Hn, ⟨%log, Hg⟩, #Hp⟩
  icases apply.grantHdr_lent E log _ $$ Hg with ⟨%h, %hc, #HH, Hl, Hback⟩
  iexists ⟨some hc, []⟩
  isplitl [Hl]
  · iunfold leaseRevokeRespLent
    iunfold leaseRevokeRespSubsLent
    isplitr
    · ipureintro; exact Hn
    isplitl
    · iexists h
      iframe HH
      simp only [optHdrLent]
      iexact Hl
    isplitr
    · iexact Hp
    · ipureintro; exact ufWire_nil _
  · iintro Hl
    iunfold leaseRevokeRespLent at Hl
    iunfold leaseRevokeRespSubsLent at Hl
    icases Hl with ⟨-, ⟨%ph, #HH', Hh⟩, -, -⟩
    ihave %e' := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e'
    simp only [optHdrLent]
    iunfold apply.revokeRespIs
    isplitr
    · ipureintro; exact Hn
    iframe Hp
    iexists log
    iapply Hback $$ Hh

/-- **A refused grant's non-nil reply, lent** (`apply.grantErrRespIs` as `leaseGrantRespLent`; #81 R-W D7
extended, 2026-12-05), with the way back: the backend's literal (header nil) or a complete reply. -/
theorem apply.grantErrRespIs_lent (E : apply.AEnv GF) (r : Loc) (hr : r ≠ null) :
    apply.grantErrRespIs (GF := GF) E r ⊢ ∃ c : LeaseGrantRespC,
      leaseGrantRespLent r (DFrac.own 1) DFrac.discard c ∗
      (leaseGrantRespLent r (DFrac.own 1) DFrac.discard c -∗ apply.grantErrRespIs E r) := by
  iintro H0
  iunfold apply.grantErrRespIs at H0
  icases H0 with (%Hn | ⟨%Hn, ⟨%i, #HI⟩, ⟨%t, #HT⟩, ⟨%e, #HE⟩, Hh, #Hp⟩)
  · exact absurd Hn hr
  icases Hh with (#HH | ⟨%log, Hg⟩)
  · iexists ⟨none, i, t, e, []⟩
    isplitl []
    · iunfold leaseGrantRespLent
      iunfold leaseGrantRespSubsLent
      isplitr
      · ipureintro; exact Hn
      isplitl []
      · iexists (null : Loc)
        iframe HH HI HT HE
        simp only [optHdrLent]
        ipureintro; first | rfl | trivial
      isplitr
      · iexact Hp
      · ipureintro; exact ufWire_nil _
    · iintro -
      iunfold apply.grantErrRespIs
      iright
      isplitr
      · ipureintro; exact Hn
      isplitr
      · iexists i; iexact HI
      isplitr
      · iexists t; iexact HT
      isplitr
      · iexists e; iexact HE
      iframe Hp
      ileft; iexact HH
  · icases apply.grantHdr_lent E log _ $$ Hg with ⟨%h, %hc, #HH, Hl, Hback⟩
    iexists ⟨some hc, i, t, e, []⟩
    isplitl [Hl]
    · iunfold leaseGrantRespLent
      iunfold leaseGrantRespSubsLent
      isplitr
      · ipureintro; exact Hn
      isplitl
      · iexists h
        iframe HH HI HT HE
        simp only [optHdrLent]
        iexact Hl
      isplitr
      · iexact Hp
      · ipureintro; exact ufWire_nil _
    · iintro Hl
      iunfold leaseGrantRespLent at Hl
      iunfold leaseGrantRespSubsLent at Hl
      icases Hl with ⟨-, ⟨%ph, #HH', -, -, -, Hh⟩, -, -⟩
      ihave %e' := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
      subst e'
      simp only [optHdrLent]
      iunfold apply.grantErrRespIs
      iright
      isplitr
      · ipureintro; exact Hn
      isplitr
      · iexists i; iexact HI
      isplitr
      · iexists t; iexact HT
      isplitr
      · iexists e; iexact HE
      iframe Hp
      iright
      iexists log
      iapply Hback $$ Hh

end lemmas

end EtcdGrove
end Perennial
