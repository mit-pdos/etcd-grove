/- I-L, I-B. Read the floor and the saved Raft term from the same held
batch. Neither observation spends the saved-write evidence. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingHooks

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- The fresh marker is irrelevant to these two persistent facts. Keep
the full post-hook lock, including that marker, for the commit observer. -/
theorem incomingHeld_floor (fresh : Bool) (cl : Cluster) (tag : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (P : BParams) (lw : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (γB : BNames)
    (hP : ciKeys P) (W : IProp GF) (Dn S : Data) (X : VData) :
    let Pkh := incomingHeld (if fresh then freshRtMeta cl tag lw else rtMeta cl tag) γ π P lw Ir Q γB
    obsInX γB P W Pkh S X ∗ srvFloorLast π.q Dn ⊢
      ⌜uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx S)⌝ ∗ srvFloorLast π.q S ∗ dsRt cl tag S ∗
      obsInX γB P W Pkh S X := by
  intro Pkh
  have key : Pkh ⊢ ∃ (mm : MetaCI) (D : Data), hkOwn γB (hkData P D) ∗ ⌜metaIs D mm⌝ ∗
      dsRt cl tag D ∗ srvLockQ π.q mm.1 := by
    unfold Pkh incomingHeld heldClaimRow batchLockInv
    cases fresh
    · simp only [Bool.false_eq_true, ↓reduceIte, rtMeta]
      iintro ⟨%mm,-,⟨⟨⟨%D,Hk,%hm,-,-,#Hd⟩,-,HQ,-⟩,-⟩,-⟩
      iexists mm,D; iframe Hk Hd HQ; ipureintro; exact hm
    · simp only [↓reduceIte, freshRtMeta]
      iintro ⟨%mm,-,⟨⟨⟨%D,Hk,%hm,-,-,#Hd,-⟩,-,HQ,-⟩,-⟩,-⟩
      iexists mm,D; iframe Hk Hd HQ; ipureintro; exact hm
  let A := iprop(obsInX γB P W Pkh S X ∗ srvFloorLast π.q Dn)
  have read : A ⊢ (⌜uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx S)⌝ ∗ srvFloorLast π.q S ∗
      dsRt cl tag S) ∗ A := by
    apply persistent_entails_right
    unfold A obsInX
    iintro ⟨⟨-,HPk,-,-,Hh,-⟩,#Hlb⟩
    icases key $$ HPk with ⟨%mm,%D,Hk,%hm,#Hd,HQ⟩
    iunfold hkOwn at Hh Hk
    ihave %he := ghostVar_agree γB.hkd _ _ _ _ $$ Hk Hh
    have hs := metaIs_of_hkData hP he hm
    have hi := (metaIdx_of_metaIs hs).trans (metaIdx_of_metaIs hm).symm
    ihave #Hrt := dsRt_move cl tag D S hi (metaRaftTermOf_of_hkData hP he) $$ Hd
    ihave ⟨HQ,#Hnew⟩ := srvFloor_open π.q S mm hs $$ HQ
    iunfold srvLockQ at HQ
    iunfold srvFloorLast at Hlb
    icases monoNatLbOwn_valid π.q 1 (uint.nat mm.1) (uint.nat (metaIdx Dn)) $$ HQ Hlb with %hv
    iframe Hnew Hrt
    ipureintro; rw [metaIdx_of_metaIs hs]; exact hv.2
  unfold A at read
  iintro H
  icases read $$ H with ⟨⟨%hle,Hfloor,Hds⟩,Ho,-⟩
  iframe Hfloor Hds Ho
  ipureintro; exact hle

/-- The observer may use the common runtime row. Save the fresh marker
at the physical image S, so it can be restored even if the observer
repackages the lock with a different witness for its hook keys. -/
theorem incomingHeld_rt (fresh : Bool) (cl : Cluster) (tag : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (P : BParams) (lw : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (γB : BNames)
    (hP : ciKeys P) (hc : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (W : IProp GF) (S : Data) (X : VData) :
    let Pkh := incomingHeld (if fresh then freshRtMeta cl tag lw else rtMeta cl tag) γ π P lw Ir Q γB
    let R := incomingHeld (rtMeta cl tag) γ π P lw Ir Q γB
    obsInX γB P W Pkh S X ⊢ obsInX γB P W R S X ∗
      (obsInX γB P W R S X -∗ obsInX γB P W Pkh S X) := by
  cases fresh
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Ho; isplitl; · iexact Ho
    iintro Ho; iexact Ho
  simp only [↓reduceIte, incomingHeld, heldClaimRow, obsInX, batchLockInv, freshRtMeta, rtMeta]
  iintro ⟨HW, ⟨%m, Hmt, ⟨⟨⟨%D, Hk, %hm, Hck, Hrk, Hd, #Hm⟩, HIr⟩, Hheld⟩, Hpend⟩, Hv, Hl, Hh, Hrest⟩
  iunfold hkOwn at Hh Hk
  ihave %he := ghostVar_agree γB.hkd _ _ _ _ $$ Hk Hh
  ihave #HmS := freshMetaMarker_move lw P hP hc D S he $$ Hm
  isplitl
  · iframe HW Hv Hl Hrest
    iunfold hkOwn
    isplitr [Hh]
    · iexists m
      iframe Hmt HIr Hpend Hheld
      iexists D
      iframe Hk Hck Hrk Hd
      ipureintro; exact hm
    iexact Hh
  iintro ⟨HW, ⟨%m', Hmt, ⟨⟨⟨%D', Hk, %hm', Hck, Hrk, Hd⟩, HIr⟩, Hheld⟩, Hpend⟩, Hv, Hl, Hh, Hrest⟩
  iunfold hkOwn at Hh Hk
  ihave %he' := ghostVar_agree γB.hkd _ _ _ _ $$ Hk Hh
  ihave #HmD := freshMetaMarker_move lw P hP hc S D' he'.symm $$ HmS
  iframe HW Hv Hl Hrest
  iunfold hkOwn
  isplitr [Hh]
  · iexists m'
    iframe Hmt HIr Hpend Hheld
    iexists D'
    iframe Hk Hck Hrk Hd HmD
    ipureintro; exact hm'
  iexact Hh

end Perennial.EtcdGrove.etcd_dist.Skel
