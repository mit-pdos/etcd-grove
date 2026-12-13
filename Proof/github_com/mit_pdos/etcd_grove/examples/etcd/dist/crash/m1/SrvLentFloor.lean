/- Lean-first. I-L, I-B. The lock generation is chosen after the mode's
payload. Keep one timeless certificate of the last committed data beside
the live record. The observation at the hook derives its successor from
the same authority. Neither the mode's payload nor its saved predicate
mentions the new name. See #92 7664128927, item 4. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentICB

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RegLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.NewAlloc

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- I-L. The part of the post-hook evidence that survives to the next
commit. This is indexed by the committed data alone. -/
def srvFloorLast (γq : GName) (D : Data) : IProp GF :=
  monoNatLbOwn γq (uint.nat (metaIdx D))

instance srvFloorLast_timeless (γq : GName) (D : Data) :
    Timeless (srvFloorLast (GF := GF) γq D) := by
  unfold srvFloorLast; infer_instance

instance srvFloorLast_persistent (γq : GName) (D : Data) :
    Persistent (srvFloorLast (GF := GF) γq D) := by
  unfold srvFloorLast; infer_instance

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- Allocation at either a fresh or recovered index. The authority goes
to the batch lock and the lower bound to the initial commit record. -/
theorem srvFloor_alloc (D : Data) (m : MetaCI) (hm : metaIs D m) :
    ⊢ |==> ∃ γq : GName, srvLockQ (GF := GF) γq m.1 ∗ srvFloorLast γq D := by
  unfold srvFloorLast
  rw [metaIdx_of_metaIs hm]
  exact srvLockQ_alloc _

/-- The opener can recover the initial certificate from the authority
even if the allocation's lower bound was discarded. -/
theorem srvFloor_open (γq : GName) (D : Data) (m : MetaCI) (hm : metaIs D m) :
    srvLockQ (GF := GF) γq m.1 ⊢ srvLockQ γq m.1 ∗ srvFloorLast γq D := by
  unfold srvFloorLast
  rw [metaIdx_of_metaIs hm]
  exact srvLockQ_lb _ _


/-- I-L. The actual observation's hook-key half agrees with the batch lock's
half, so the authoritative value is exactly the post-hook index. Compare
the previous certificate and produce the next one without using KB. -/
theorem obsInX_floorLast (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (P : BParams)
    (hP : ciKeys P) (W Ir : IProp GF) (Q : w64 → IProp GF) (Dn S : Data) (X : VData) :
    obsInX γB P W (batchLockInv (γ.withPh π) (metaTMR cl π γB P Ir Q)) S X ∗ srvFloorLast π.q Dn ⊢
      (⌜uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx S)⌝ ∗ srvFloorLast π.q S) ∗
      (obsInX γB P W (batchLockInv (γ.withPh π) (metaTMR cl π γB P Ir Q)) S X ∗ srvFloorLast π.q Dn) := by
  apply persistent_entails_right
  iintro ⟨Ho, #Hlb⟩
  iunfold obsInX at Ho
  icases Ho with ⟨-, HPk, -, -, Hh, -, -⟩
  iunfold batchLockInv at HPk
  icases HPk with ⟨%mm, -, HTM, -⟩
  rw [metaTMR_unfold]
  icases HTM with ⟨⟨%S', Hk, %Hm, -⟩, -, HQ, -⟩
  iunfold hkOwn at Hh Hk
  ihave %heq := ghostVar_agree γB.hkd _ _ _ _ $$ Hh Hk
  have hs := metaIs_of_hkData hP heq.symm Hm
  ihave ⟨HQ, #Hnew⟩ := srvLockQ_lb π.q mm.1 $$ HQ
  iunfold srvLockQ at HQ
  iunfold srvFloorLast at Hlb
  icases monoNatLbOwn_valid π.q 1 (uint.nat mm.1) (uint.nat (metaIdx Dn)) $$ HQ Hlb with %Hv
  unfold srvFloorLast
  rw [metaIdx_of_metaIs hs]
  iframe Hnew
  ipureintro; exact Hv.2



/-- I-L, I-B, I-F. The stage-specific observation, at exactly the resources
available at a commit. Pr is the view-indexed resource of the held lock.
Hk can include the write guard of this generation. -/
def liveStageR (c : DataNU) (γb : GName) (γB : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (S : Data) (X : VData) (n : Nat), □ Hk S -∗ monoNatAuthOwn γb (1 : Qp).half n -∗
    obsInX γB P W Pk S X -∗ Pr (rbData P S) -∗ |={(⊤ \ ↑γB.db.ns) \ ↑cmtN}=>
    monoNatAuthOwn γb (1 : Qp).half n ∗ obsInX γB P W Pk S X ∗ Pr (rbData P S) ∗
      dbCertP c.γ (n < 3) none S ∗ ⌜n < 2 → preCreateB S⌝)

instance liveStageR_persistent (c : DataNU) (γb : GName) (γB : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    Persistent (liveStageR c γb γB P W Pk Pr Hk) := by
  unfold liveStageR; infer_instance

/-- The ordinary stage law suffices for arbitrary held view resources
when it uses only obsInX. This also accepts strengthened Hk certificates. -/
theorem liveStageR_frame (c : DataNU) (γb : GName) (γB : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    (□ ∀ (S : Data) (X : VData) (n : Nat), □ Hk S -∗ monoNatAuthOwn γb (1 : Qp).half n -∗
      obsInX γB P W Pk S X -∗ |={(⊤ \ ↑γB.db.ns) \ ↑cmtN}=>
      monoNatAuthOwn γb (1 : Qp).half n ∗ obsInX γB P W Pk S X ∗
        dbCertP c.γ (n < 3) none S ∗ ⌜n < 2 → preCreateB S⌝) ⊢
    liveStageR c γb γB P W Pk Pr Hk := by
  unfold liveStageR
  iintro #Hs !> %S %X %n #Hh Ha Ho Hr
  imod Hs $$ %S %X %n Hh Ha Ho with ⟨Ha, Ho, Hd, Hpre⟩
  imodintro
  iframe Ha Ho Hr Hd Hpre

/-- I-L. The server produces the commit law for the bare born-store payload.
Only the index lower bound outlives the commit. The observation is used at the
payload's actual stage share inside the same mask as the update. -/
theorem cmtLastLawR_stage (c : DataNU) (γf γb : GName) (r : Option Nat) (γ : ApplyNames)
    (π : ApplyPhys) (γB : BNames) (P : BParams) (hP : ciKeys P) (W Ir : IProp GF)
    (Q : w64 → IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    liveStageR c γb γB P W (batchLockInv (γ.withPh π) (metaTMR c.cl π γB P Ir Q)) Pr Hk ⊢
      cmtLastLawR γB P W (batchLockInv (γ.withPh π) (metaTMR c.cl π γB P Ir Q)) Pr
        (kbStageB c γf γb r) Hk (srvFloorLast π.q) := by
  unfold liveStageR cmtLastLawR
  iintro #Hst !> %Dl %Dn %S %X HK Hlast Ho HPr #Hh
  icases obsInX_floorLast c.cl γ π γB P hP W Ir Q Dn S X $$ [Ho Hlast] with
      ⟨⟨%hle, #Hnew⟩, Ho, -⟩
  · iframe Ho Hlast
  imod kbStageB_step_obs c γf γb r Dl Dn S _
    iprop(obsInX γB P W (batchLockInv (γ.withPh π) (metaTMR c.cl π γB P Ir Q)) S X ∗ Pr (rbData P S))
    hle $$ HK [Ho HPr] [] with ⟨HK, Ho, HPr⟩
  · iframe Ho HPr
  · iintro %n Ha ⟨Ho, HPr⟩
    imod Hst $$ %S %X %n Hh Ha Ho HPr with ⟨Ha, Ho, HPr, Hd, Hpre⟩
    imodintro
    iframe Ha Ho HPr Hd Hpre
  imodintro
  iframe HK Hnew Ho HPr

/-- I-L. The opener seeds the *same* private family as the one the law
advances. A caller can pick the mode's KB, Hk and reader resource without
supplying the lock name as an argument to KB. -/
theorem srvFloor_seed (c : DataNU) (γf γb : GName) (r : Option Nat) (γ : ApplyNames)
    (π : ApplyPhys) (γB : BNames) (P : BParams) (hP : ciKeys P) (W Ir : IProp GF)
    (Q : w64 → IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (D : Data) (hm : metaIs D π.m0) :
    srvLockQ π.q π.m0.1 ∗
      liveStageR c γb γB P W (batchLockInv (γ.withPh π) (metaTMR c.cl π γB P Ir Q)) Pr Hk ⊢
    srvLockQ π.q π.m0.1 ∗ ∃ Last : Data → IProp GF,
      ⌜∀ D, Timeless (Last D)⌝ ∗ Last D ∗
      cmtLastLawR γB P W (batchLockInv (γ.withPh π) (metaTMR c.cl π γB P Ir Q)) Pr
        (kbStageB c γf γb r) Hk Last := by
  iintro ⟨HQ, #Hst⟩
  ihave ⟨HQ, #Hlb⟩ := srvFloor_open π.q D π.m0 hm $$ HQ
  iframe HQ
  iexists srvFloorLast π.q
  iframe Hlb
  isplitr
  · ipureintro; intro D; infer_instance
  iapply cmtLastLawR_stage c γf γb r γ π γB P hP W Ir Q Pr Hk $$ Hst

end Perennial.EtcdGrove.etcd_dist.Skel
