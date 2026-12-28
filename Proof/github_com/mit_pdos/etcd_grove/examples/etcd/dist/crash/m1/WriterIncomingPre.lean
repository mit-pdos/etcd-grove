/- I-L, I-B. Between opening a snapshot backend and restoring MVCC, the
timer can read the opened image from the shares parked at backend open. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingFloor
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartPrePubCert

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- While the apply thread is parked, both readers use the same saved
metadata, lease claim and snapshot prefix. Only the source of the MVCC
image changes during Restore. -/
theorem incomingHeld_pinned (fresh : Bool) (γr : ReadNames) (k0 : Nat) (tag : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (d : mvcc.KBReal) (lw : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hP : ciKeys d.P)
    (hc : d.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (D S : Data) (X : VData) (A : List EntryModel) (u : Bool)
    (hi : metaIdx S = metaIdx D) (hlen : uint.nat (metaIdx D) = A.length)
    (hst : imageStOk (kvModel γr.kv A) (crevOf γr.kv A))
    (hclaim : claimOfP d.P D = kvClaim γr.kv A) (hpos : 0 < uint.nat (metaIdx D)) :
    let cl := γr.raft.raft.cl
    let Pkh := incomingHeld (if fresh then freshRtMeta cl tag lw else rtMeta cl tag) γ π d.P lw Ir Q d.γB
    let O := obsInX d.γB d.P (mvccW d.gx) Pkh S X
    let C := dghostVar (GF := GF) π.ck (DFrac.own (1 : Qp).half.half.half) (claimOfP d.P D)
    mvccImage S (kvModel γr.kv A) (crevOf γr.kv A) u ∗ srvRLogLb γr.raft A ∗
      O ∗ C ⊢
    O ∗ C ∗ hkSavedRows γr k0 S := by
  intro cl Pkh O C
  have hread : O ∗ C ⊢
      (⌜metaIs S (metaIdx S, metaTermOf S) ∧
        (claimNum (dget S go_etcd_io.etcd.server.v3.storage.schema.metaName
          go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim γr.kv A ∧ mvcc.svKeyOk S)⌝ ∗
       (⌜metaIdx S = W64 0⌝ ∨ □ srvCIPair cl (metaIdx S) (metaTermOf S))) ∗ (O ∗ C) := by
    apply persistent_entails_right
    unfold O Pkh C
    iintro ⟨Ho, Ha⟩
    icases incomingHeld_rt fresh cl tag γ π d.P lw Ir Q d.γB hP hc (mvccW d.gx) S X $$ Ho with ⟨Ho,-⟩
    -- (#102 item 11 stage 2) the stored storage version's bound, from the backend
    ihave %hsv := obsInX_svKeyOk d _ _ S X $$ Ho
    iunfold obsInX at Ho
    icases Ho with ⟨-, HPk, -, -, Hh, -⟩
    isimp only [incomingHeld, heldClaimRow, batchLockInv, rtMeta] at HPk
    icases HPk with ⟨%m,-,⟨⟨⟨%D',Hk,%hm,Hck,#Hrk,-⟩,-⟩,-⟩,-⟩
    iunfold hkOwn at Hh Hk
    ihave %he := ghostVar_agree d.γB.hkd _ _ _ _ $$ Hh Hk
    have hs := metaIs_of_hkData hP he.symm hm
    iunfold metaCk at Hck
    ihave %hck := dghostVar_agree _ _ _ _ _ $$ Hck Ha
    isplitr
    · ipureintro
      constructor
      · rw [metaIdx_of_metaIs hs, metaTermOf_of_metaIs hs]; exact hs
      · rw [← claimOfP_KB d S, ← claimOfP_of_hkData he]; exact ⟨hck.trans hclaim, hsv⟩
    iunfold metaRkOk at Hrk
    icases Hrk with ⟨#Hpair,-⟩
    rw [metaIdx_of_metaIs hs, metaTermOf_of_metaIs hs]
    iexact Hpair
  have hSlen : uint.nat (metaIdx S) = A.length := by rw [hi, hlen]
  have hzero : A = [] → restImgI γr k0 A S := by
    intro hempty
    rw [hlen, hempty] at hpos
    exact False.elim ((Nat.lt_irrefl 0) hpos)
  iintro ⟨#HmvS,#Hlb,Ho,Hck⟩
  icases hread $$ [$Ho $Hck] with ⟨⟨⟨%hmeta,%hclm⟩,#Hpair⟩,Ho,Hck⟩
  iframe Ho Hck
  iunfold hkSavedRows
  isplitr
  · iexists A,u
    iframe Hlb HmvS
    ipureintro; exact ⟨hSlen,hzero,hmeta,hst,hclm⟩
  icases Hpair with (%hz | #Hp)
  · ileft; ipureintro; exact hz
  · iright; iexact Hp

/-- Read the saved rows for the actual post-hook batch S. The three image
shares agree with the backend views, while the claim share agrees with the
lock's metadata. A positive snapshot index excludes the empty-prefix case. -/
theorem incomingHeld_pre (fresh : Bool) (γr : ReadNames) (k0 : Nat) (tag : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (d : mvcc.KBReal) (lw : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hP : ciKeys d.P) (hbp : mvcc.bridgeParams d.P)
    (hc : d.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (D S : Data) (X : VData) (A : List EntryModel) (u : Bool)
    (hi : metaIdx S = metaIdx D) (hlen : uint.nat (metaIdx D) = A.length)
    (hst : imageStOk (kvModel γr.kv A) (crevOf γr.kv A))
    (hclaim : claimOfP d.P D = kvClaim γr.kv A) (hpos : 0 < uint.nat (metaIdx D)) :
    let cl := γr.raft.raft.cl
    let Pkh := incomingHeld (if fresh then freshRtMeta cl tag lw else rtMeta cl tag) γ π d.P lw Ir Q d.γB
    let O := obsInX d.γB d.P (mvccW d.gx) Pkh S X
    let V := iprop(ghostVar (GF := GF) d.γB.view (1 : Qp).half.half (sData d.P D) ∗
      ghostVar d.γB.dls (1 : Qp).half.half (∅ : VData) ∗
      ghostVar d.γB.fkd (1 : Qp).half.half (fkVals D))
    let C := dghostVar (GF := GF) π.ck (DFrac.own (1 : Qp).half.half.half) (claimOfP d.P D)
    mvccImage D (kvModel γr.kv A) (crevOf γr.kv A) u ∗ srvRLogLb γr.raft A ∗
      O ∗ V ∗ C ⊢
    O ∗ V ∗ C ∗ hkSavedRows γr k0 S := by
  intro cl Pkh O V C
  iintro ⟨#Himg,#Hlb,Ho,Hpre,Hck⟩
  isimp only [V] at Hpre
  icases Hpre with ⟨Hvw,Hdl,Hfk⟩
  icases obsInX_preNew_mvccImage d.γB d.P hbp (mvccW d.gx) Pkh D S X
      (kvModel γr.kv A) (crevOf γr.kv A) u (1 : Qp).half.half (1 : Qp).half.half (1 : Qp).half.half
      $$ [Ho Hvw Hdl Hfk] with ⟨Ho,Hvw,Hdl,Hfk,#HmvS⟩
  · iframe Ho Hvw Hdl Hfk Himg
  icases incomingHeld_pinned fresh γr k0 tag γ π d lw Ir Q hP hc D S X A u hi hlen hst hclaim hpos
    $$ [$HmvS $Hlb $Ho $Hck] with ⟨Ho,Hck,Hrows⟩
  iframe Ho Hck Hrows
  unfold V; iframe Hvw Hdl Hfk

/-- The lock is created before the open call returns any image shares.
While SetBackend has not installed the spare metadata half, a paid
commit cannot identify this backend as the current one. -/
theorem incomingHeld_beforeSwap (α : ApplyNames) (TM : MetaCI → IProp GF)
    (s : ApplyState) (mi : w64) (w : Bool) :
    batchLockInv α TM ∗ (consInvAt α s mi w ∨ consFrozen α s mi w) ∗
      ghostVar α.mt (1 : Qp).half α.m0.1 ⊢ False := by
  iintro ⟨Hb,HC,Hmt⟩
  iunfold batchLockInv at Hb
  icases Hb with ⟨%mm,Hl,-⟩
  ihave %he := ghostVar_agree α.mt _ _ _ _ $$ Hl Hmt
  isimp only [he] at Hl
  ihave Hfull := (ghostVar_split_half α.mt 1 α.m0.1).2 $$ [$Hl $Hmt]
  icases HC with (Hc | Hc)
  · iunfold consInvAt at Hc
    icases Hc with ⟨-,-,Hm,-⟩
    icombine Hfull Hm gives %hv
    exfalso; exact Qp_one_add_not_le _ hv.1
  iunfold consFrozen at Hc
  icases Hc with ⟨-,-,-,Hm,-⟩
  icombine Hfull Hm gives %hv
  exfalso; exact Qp_one_add_not_le _ hv.1

/-- At SetBackend the spare metadata half moves into the apply invariant.
The newly reset apply thread pins the index until relink. -/
theorem incomingHeld_preIndex (fresh : Bool) (cl : Cluster) (tag : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (d : mvcc.KBReal) (lw : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hP : ciKeys d.P)
    (hc : d.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (S : Data) (X : VData) (s : ApplyState) (mi : w64) (w : Bool) :
    let α := γ.withPh (futPhys π d.γB)
    let T := if fresh then freshRtMeta (GF := GF) cl tag lw else rtMeta cl tag
    let O := obsInX d.γB d.P (mvccW d.gx) (incomingHeld T γ π d.P lw Ir Q d.γB) S X
    let C := iprop(consInvAt α s mi w ∨ consFrozen α s mi w)
    let pin := iprop(∃ t : ApplyState, ⌜t.k = W64 0⌝ ∗ ghostVar γ.st (1 : Qp).half t)
    O ∗ C ∗ pin ⊢ ⌜metaIdx S = π.m0.1⌝ ∗ (O ∗ C ∗ pin) := by
  intro α T O C pin
  apply persistent_entails_right
  unfold O C pin
  iintro ⟨Ho,HC,Hpin⟩
  icases incomingHeld_rt fresh cl tag γ π d.P lw Ir Q d.γB hP hc (mvccW d.gx) S X $$ Ho with ⟨Ho,-⟩
  iunfold obsInX at Ho
  icases Ho with ⟨-, HPk, -, -, Hh, -⟩
  isimp only [incomingHeld, heldClaimRow, batchLockInv, rtMeta] at HPk
  icases HPk with ⟨%m,Hmt,⟨⟨⟨%D,Hk,%hm,-⟩,-⟩,-⟩,-⟩
  iunfold hkOwn at Hh Hk
  ihave %he := ghostVar_agree d.γB.hkd _ _ _ _ $$ Hh Hk
  rw [metaIdx_of_metaIs (metaIs_of_hkData hP he.symm hm)]
  icases Hpin with ⟨%t,%ht,Hst⟩
  icases HC with (Hc | Hc)
  · iunfold consInvAt at Hc
    icases Hc with ⟨-,Hs,Hmi,-,-,%hk,-⟩
    ihave %hs := ghostVar_agree γ.st _ _ _ _ $$ Hs Hst
    ihave %hi := ghostVar_agree π.mt _ _ _ _ $$ Hmt Hmi
    ipureintro; exact hi.trans (hk (hs ▸ ht))
  iunfold consFrozen at Hc
  icases Hc with ⟨-,Hs,-,Hmi,-,%hf,-⟩
  ihave %hs := ghostVar_agree γ.st _ _ _ _ $$ Hs Hst
  ihave %hi := ghostVar_agree π.mt _ _ _ _ $$ Hmt Hmi
  ipureintro
  rw [hi, hf.1, ciEff, hs, ht, ite_eq_left rfl]

end Perennial.EtcdGrove.etcd_dist.Skel
