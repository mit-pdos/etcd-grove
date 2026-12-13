/- Lean-first. I-L, I-B. The lock generation is chosen after the mode's
payload. Keep one timeless certificate of the last committed data beside
the live record. The observation at the hook derives its successor from
the same authority. Neither the mode's payload nor its saved predicate
mentions the new name. See #92 7664128927, item 4. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentICB

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open Classical in
/-- I-L, I-B. The live commit transforms the cell at Dn into the cell at S.
The caller's KB and the backend's private Last are separate. The same
Last is used at every commit in this generation. -/
def cmtLastLawR (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data) (X : VData), KB Dl Dn -∗ Last Dn -∗ obsInX γ P W Pk S X -∗
    Pr (rbData P S) -∗ □ Hk S -∗ |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=>
      KB (if S = Dn then Dl else Dn) S ∗ Last S ∗ obsInX γ P W Pk S X ∗ Pr (rbData P S))

instance cmtLastLawR_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF) :
    Persistent (cmtLastLawR γ P W Pk Pr KB Hk Last) := by
  unfold cmtLastLawR; infer_instance

/-- Existing clients select True. They need no private resource. -/
theorem cmtLastLawR_of_kbCmtLawR (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (KB : Data → Data → IProp GF) (Hk : Data → IProp GF) :
    kbCmtLawR γ P W Pk Pr KB Hk ⊢ cmtLastLawR γ P W Pk Pr KB Hk (fun _ => iprop(True)) := by
  unfold kbCmtLawR cmtLastLawR
  iintro #H !> %Dl %Dn %S %X HK - Ho Hr #Hh
  imod H $$ %Dl %Dn %S %X HK Ho Hr Hh with ⟨HK, Ho, Hr⟩
  imodintro
  iframe HK Ho Hr

/-- As in cmtInvKcH_Pk, a law needing no reader resource gives the held
law at every reader resource, with the very same private certificate. -/
theorem cmtLastLawR_frame (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF) :
    cmtLastLawR γ P W Pk (fun _ => iprop(True)) KB Hk Last ⊢ cmtLastLawR γ P W Pk Pr KB Hk Last := by
  unfold cmtLastLawR
  iintro #H !> %Dl %Dn %S %X HK Hl Ho Hr #Hh
  imod H $$ %Dl %Dn %S %X HK Hl Ho [] Hh with ⟨HK, Hl, Ho, -⟩
  · itrivial
  imodintro
  iframe HK Hl Ho Hr

open Classical in
/-- I-L. One commit at CommitK's actual mask. Only the two record rows are
under a later, as they come from opening cmtN. The new hook certificate
comes from the live frame, so Hk needs no Timeless instance. -/
theorem certKR_step_last (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (F : IProp GF) (KB : Data → Data → IProp GF)
    (Dl Dn S : Data) {Hk Last : Data → IProp GF} [Timeless (KB Dl Dn)] [Timeless (Last Dn)] :
    cmtLastLawR γ P W Pk Pr KB Hk Last ∗ certKR γ P W Pk Pr F S Hk ∗ ▷ KB Dl Dn ∗ ▷ Last Dn ∗ F
      ={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=∗ KB (if S = Dn then Dl else Dn) S ∗ Last S ∗ F := by
  unfold certKR cmtLastLawR
  iintro ⟨#Hl, ⟨%X, %R, %Hs, #Hh⟩, >HK, >Hlast, HF⟩
  icases Hs.1 $$ HF with ⟨Ho, HPr, HR⟩
  imod Hl $$ %Dl %Dn %S %X HK Hlast Ho HPr Hh with ⟨HK, Hlast, Ho, HPr⟩
  imodintro
  iframe HK Hlast
  iapply Hs.2
  iframe Ho HPr HR

/-- A sync changes only the fallback slot. The private certificate is
framed, even if the caller's output has no information about the index. -/
theorem cmtLast_sync (KB : Data → Data → IProp GF) (Out Last : Data → IProp GF)
    (Dl Dn : Data) (E : CoPset) [Timeless (KB Dl Dn)] :
    kbSyncI KB Out ∗ ▷ KB Dl Dn ∗ ▷ Last Dn ={E}=∗ KB Dn Dn ∗ ▷ Last Dn ∗ □ Out Dn := by
  unfold kbSyncI
  iintro ⟨#H, >HK, Hl⟩
  imod H $$ %Dl %Dn HK with ⟨HK, #Ho⟩
  imodintro
  iframe HK Hl Ho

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
