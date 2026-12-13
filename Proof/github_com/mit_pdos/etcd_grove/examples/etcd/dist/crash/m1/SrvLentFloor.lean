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

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode backend Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-! The commit invariant with the private row. This replaces the live record
of cmtBodyK at the same namespace. The stopped, closed and crashed cases
keep their original resources. -/

/-- I-L. A live record has a certificate at its committed data, never
at the fallback. Stop is the last possible update. -/
def cmtBodyLast (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino) (KB : Data → Data → IProp GF)
    (γt : GName) (Last : Data → IProp GF) : IProp GF :=
  iprop((∃ Dc Dl : Data, dbCrashKeep γ.db i0 Dl Dc ∗ KB Dl Dc ∗ Last Dc ∗ fkRd γ P (Dc, ⟨∅, W64 0⟩) ∗
      cmtRegs γ P W Pk Dc ∗ recTokF γ) ∨
    (bStopped γ ∗ ((∃ Dl Dn : Data, dbCrashKeep γ.db i0 Dl Dn ∗ KB Dl Dn ∗ recTok γ) ∨
      (∃ Dn : Data, recClosedAt γ Dn ∗ ((∃ Dl : Data, dbFileDurC i0 Dn ∗ KB Dl Dn) ∨ token γt)))))

/-- I-L. Exactly the live certificate's law and the commit invariant,
as used by the atomic update. The existing saved predicates and mode
claims stay with the client. -/
def cmtInvLastR (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) (γt : GName) (Hk : Data → IProp GF) : IProp GF :=
  iprop(∃ Last : Data → IProp GF, ⌜∀ D, Timeless (Last D)⌝ ∗
    cmtLastLawR γ P W Pkh Pr KB Hk Last ∗
    inv cmtN iprop(cmtBodyLast γ P W Pk i0 KB γt Last ∨ (crashed ∗ token γt)))

instance cmtInvLastR_persistent (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) (γt : GName) (Hk : Data → IProp GF) :
    Persistent (cmtInvLastR γ P W Pk Pkh Pr i0 KB γt Hk) := by
  unfold cmtInvLastR; infer_instance

/-- Recover the held form without changing the witness under the
commit invariant. -/
theorem cmtInvLastR_frame (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) (γt : GName) (Hk : Data → IProp GF) :
    cmtInvLastR γ P W Pk Pk (fun _ => iprop(True)) i0 KB γt Hk ⊢
      cmtInvLastR γ P W Pk Pk Pr i0 KB γt Hk := by
  unfold cmtInvLastR
  iintro ⟨%Last, %ht, #Hl, #Hi⟩
  iexists Last
  iframe Hi
  isplitr
  · ipureintro; exact ht
  iapply cmtLastLawR_frame γ P W Pk Pr KB Hk Last $$ Hl

/-- On crash, the handler can take the original crash record without
knowing the generation or retaining a certificate across generations. -/
theorem cmtBodyLast_forget (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) (γt : GName) (Last : Data → IProp GF) :
    cmtBodyLast γ P W Pk i0 KB γt Last ⊢ cmtBodyK γ P W Pk i0 KB γt := by
  unfold cmtBodyLast cmtBodyK
  iintro (⟨%Dc, %Dl, Hrec, HK, -, Hrd, Hregs, Hct⟩ | Hstop)
  · ileft; iexists Dc, Dl; iframe
  · iright; iexact Hstop

/-- Allocate at the constructor's mask from the actual NewAlloc resources.
The handoff may already have crashed. In that case neither the payload
nor the file is requested again. -/
theorem cmtInvLastR_alloc (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) (γt : GName) (Hk : Data → IProp GF) (D : Data) :
    (∃ Last : Data → IProp GF, ⌜∀ D, Timeless (Last D)⌝ ∗ Last D ∗ cmtLastLawR γ P W Pkh Pr KB Hk Last) ∗
    cmtFresh γ P D ∗ (▷ (dbCrashKeep γ.db i0 D D ∗ KB D D) ∨ ▷ (crashed ∗ token γt)) ⊢
      |={⊤ \ ↑(bN.@"rec")}=> cmtInvLastR γ P W Pk Pkh Pr i0 KB γt Hk := by
  iintro ⟨⟨%Last, %Ht, HL, #Hlaw⟩, Hf, Hb⟩
  iunfold cmtFresh at Hf
  icases Hf with ⟨%gm, %gc, #Hn, Hregm, Hregc, #Hfkr, Hrt⟩
  imod inv_alloc cmtN (⊤ \ ↑(bN.@"rec")) iprop(cmtBodyLast γ P W Pk i0 KB γt Last ∨ (crashed ∗ token γt))
    $$ [Hb Hregm Hregc Hrt HL] with #Hinv
  rotate_left
  · imodintro
    unfold cmtInvLastR
    iexists Last
    iframe Hlaw Hinv
    ipureintro; exact Ht
  icases Hb with (Hb | Hcr)
  rotate_left
  · inext; iright; iexact Hcr
  inext
  icases Hb with ⟨Hrec, HK⟩
  ileft
  unfold cmtBodyLast
  ileft
  iexists D, D
  iframe Hrec HK HL
  isplitr
  · rw [show ((D, (⟨∅, W64 0⟩ : RBuf)) : RView) = rv0 D from rfl]
    iexact Hfkr
  isplitl [Hregm Hregc]
  · unfold cmtRegs
    iexists gm, gc, 0, ∅
    iframe Hregc Hregm
    isplitr
    · iexact Hn
    iapply BigSepM.bigSepM_empty.2
    iempintro
  iexact Hrt

open Classical in
/-- I-L. CommitK's bbolt commit update with a private Last, including
abort. Aborting restores both old rows. Commit derives the new floor at
the hook's observation before advancing the record. -/
theorem cmtK_commitAU_last [Sx : ExtSemantics fsExt] [okx : FsSemOk] [hasx : HasExt fsExt] (nex : FsNoErrAll)
    (hfs : theFs GF = some ⟨Sx, okx, hasx, nex⟩)
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn))
    (γt : GName) (D S : Data) (n : Nat) (F : IProp GF) (hA : armStep γ P W Pk γ.db.ns F S n)
    (hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑γ.db.ns) :
    cmtInvLastR γ P W Pk Pkh Pr i0 KB γt Hk ∗ fkRd γ P (S, ⟨∅, W64 0⟩) ∗ bbolt.boltState γ.db (1 : Qp).half D ∗
        dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ n ∗ certKR γ P W Pkh Pr F S Hk ⊢
      notCrashed -∗ AU <{ ∃∃ (D' : Data) (ν : Nat), bbolt.boltStateV γ.db 1 D' ν }> @ ⊤ \ ↑γ.db.ns, ∅
        <{ ⌜D' = D⌝ ∗ bbolt.boltSynced γ.db ν ∗ bbolt.boltStateV γ.db 1 S (ν + 1),
           COMM notCrashed ∗ bbolt.boltState γ.db (1 : Qp).half S ∗
             dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) }> := by
  iintro ⟨#Hinv, #Hfk, Hs, Hopn, Hi, #Hlb, Hcert⟩ Hnc
  iauintro
  unfold atomic_acc
  iunfold cmtInvLastR at Hinv
  icases Hinv with ⟨%Last, %ht, #Hlaw, #Hinv⟩
  iinv Hinv with Hb Hclose <;> try exact hE
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dc, %Dl, Hk, HK, Hl, #Hfk0, Hregs, >Hct⟩ | ⟨>#Hst, -⟩)
  rotate_left
  · unfold bStopped
    icombine Hopn Hst gives %Hcb
    exact absurd Hcb.2 (by decide)
  haveI := hKBt Dl Dc
  haveI := ht Dc
  ihave Hk := later_mono (dbCrashKeep_take γ.db i0 Dl Dc) $$ Hk
  icases Hk with ⟨%ν, Hh, Hhole⟩
  isimp only [backend.dbHalfV, onFs_some hfs] at Hh
  icases Hh with >Hh
  icases (bbolt.boltState_eq_V γ.db (1 : Qp).half D).1 $$ Hs with ⟨%ν', Hs⟩
  ihave %HD := bbolt.boltStateV_agree γ.db _ _ D Dc ν' ν $$ [Hs Hh]
  · iframe Hs Hh
  obtain ⟨rfl, rfl⟩ := HD
  have hfr : ∀ (X : Data) (μ : Nat), bbolt.boltStateV (GF := GF) γ.db 1 X μ ⊣⊢
      bbolt.boltStateV γ.db (1 : Qp).half X μ ∗ bbolt.boltStateV γ.db (1 : Qp).half X μ := by
    intro X μ
    conv => lhs; rw [← Qp.half_add_half 1]
    exact (bbolt.boltStateV_fractional γ.db X μ).fractional _ _
  ihave Hw := (hfr D ν').2 $$ [Hs Hh]
  · iframe Hs Hh
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists D, ν'
  iframe Hw
  isplit
  · -- abort: the halves back, the record whole again
    iintro Hw
    imod Hcl with -
    icases (hfr D ν').1 $$ Hw with ⟨Hs, Hh⟩
    imod Hclose $$ [Hh Hhole HK Hl Hregs Hct] with -
    · inext
      ileft
      iunfold cmtBodyLast
      ileft
      iexists D, Dl
      iframe HK Hl Hregs Hct
      iframe #
      iapply dbCrashKeep_putSame γ.db i0 Dl D ν'
      iframe Hhole
      isimp only [backend.dbHalfV, onFs_some hfs]
      iexact Hh
    imodintro
    iframe Hopn Hi Hnc Hcert
    iapply (bbolt.boltState_eq_V γ.db (1 : Qp).half D).2
    iexists ν'
    iexact Hs
  · -- commit: the halves at `S` (one version up), the record stepped (K-15: by the step law, with the
    -- certificate of `S`), the registrations armed
    iintro ⟨-, -, Hw⟩
    imod Hcl with -
    imod (hA D) $$ [$Hi $Hregs $Hlb] with ⟨Hi, Hregs, #Hlb'⟩
    imod certKR_step_last γ P W Pkh Pr F KB Dl D S $$ [$Hlaw $Hcert $HK $Hl $Hi] with ⟨HK, Hl, Hi⟩
    icases (hfr S (ν' + 1)).1 $$ Hw with ⟨Hs, Hh⟩
    imod Hclose $$ [Hh Hhole HK Hl Hregs Hct] with -
    · inext
      ileft
      iunfold cmtBodyLast
      ileft
      iexists S, (if S = D then Dl else D)
      iframe HK Hl Hregs Hct
      iframe #
      iapply dbCrashKeep_putStep γ.db i0 Dl D S ν'
      iframe Hhole
      isimp only [backend.dbHalfV, onFs_some hfs]
      iexact Hh
    imodintro
    iframe Hnc Hopn Hi Hlb'
    iapply (bbolt.boltState_eq_V γ.db (1 : Qp).half S).2
    iexists (ν' + 1)
    iexact Hs

/-- I-L. A physical sync at the live writer moves the fallback to
D. The floor is preserved at D, and the ordinary Out is returned. -/
theorem cmtK_sync_last [Sx : ExtSemantics fsExt] [okx : FsSemOk] [hasx : HasExt fsExt] (nex : FsNoErrAll)
    (hfs : theFs GF = some ⟨Sx, okx, hasx, nex⟩)
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn))
    (Out : Data → IProp GF) (γt : GName) (tx : Loc) (D S : Data) (G : GoString → Nat) :
    kbSyncI KB Out ∗ cmtInvLastR γ P W Pk Pkh Pr i0 KB γt Hk ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
        txLive tx γ.db 1 (wView D S G) ⊢
      |NC={⊤}=> dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ txLive tx γ.db 1 (wView D S G) ∗
        □ Out D := by
  iintro ⟨#Hsync, #Hinv, Hopn, Htx⟩ Hnc
  iunfold cmtInvLastR at Hinv
  icases Hinv with ⟨%Last, %ht, -, #Hinv⟩
  iinv Hinv with Hb Hclose
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dc, %Dl, Hk, HK, Hl, #Hfk0, Hregs, Hct⟩ | ⟨>#Hst, -⟩)
  rotate_left
  · unfold bStopped
    icombine Hopn Hst gives %Hcb
    exact absurd Hcb.2 (by decide)
  haveI := hKBt Dl Dc
  haveI := ht Dc
  ihave Hk := later_mono (dbCrashKeep_take γ.db i0 Dl Dc) $$ Hk
  icases Hk with ⟨%ν, Hh, Hhole⟩
  isimp only [backend.dbHalfV, onFs_some hfs] at Hh
  icases Hh with >Hh
  isimp only [backend.txLive, onFs_some hfs] at Htx
  icases bbolt.boltTx_synced γ.db tx 1 (1 : Qp).half (wView D S G) rfl Dc ν $$ [$Htx $Hh] with
    ⟨Htx, Hh, %hD, #Hsy⟩
  have hD' : D = Dc := hD
  subst hD'
  ihave Hhole : ▷ dbCrashHole γ.db i0 D D ν $$ [Hhole]
  · isimp only [backend.dbCrashHole, onFs_some hfs] at Hhole
    isimp only [backend.dbCrashHole, onFs_some hfs]
    inext
    iapply bbolt.boltCrashHole_synced γ.db i0 Dl D ν $$ [$Hhole $Hsy]
  imod cmtLast_sync KB Out Last Dl D _ $$ [$Hsync $HK $Hl] with ⟨HK, Hl, #Hout⟩
  imod Hclose $$ [Hh Hhole HK Hl Hregs Hct] with -
  · inext
    ileft
    iunfold cmtBodyLast
    ileft
    iexists D, D
    iframe HK Hl Hregs Hct
    iframe #
    iapply dbCrashKeep_putSame γ.db i0 D D ν
    iframe Hhole
    isimp only [backend.dbHalfV, onFs_some hfs]
    iexact Hh
  imodintro
  iframe Hnc Hopn Hout
  isimp only [backend.txLive, onFs_some hfs]
  iexact Htx

open Classical in
/-- I-L. The last commit before Close must meet the same order.
The stopped record no longer needs to carry the private row. -/
theorem cmtK_stopAU_last [Sx : ExtSemantics fsExt] [okx : FsSemOk] [hasx : HasExt fsExt] (nex : FsNoErrAll)
    (hfs : theFs GF = some ⟨Sx, okx, hasx, nex⟩)
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn))
    (γt : GName) (D S : Data)
    (F : IProp GF) (hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑γ.db.ns) :
    cmtInvLastR γ P W Pk Pkh Pr i0 KB γt Hk ∗ bbolt.boltState γ.db (1 : Qp).half D ∗
        dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ stopPay γ ∗ F ∗ certKR γ P W Pkh Pr F S Hk ⊢
      notCrashed -∗ AU <{ ∃∃ (D' : Data) (ν : Nat), bbolt.boltStateV γ.db 1 D' ν }> @ ⊤ \ ↑γ.db.ns, ∅
        <{ ⌜D' = D⌝ ∗ bbolt.boltSynced γ.db ν ∗ bbolt.boltStateV γ.db 1 S (ν + 1),
           COMM notCrashed ∗ bbolt.boltState γ.db (1 : Qp).half S ∗ bStopped γ ∗ recTok γ ∗ F }> := by
  iintro ⟨#Hinv, Hs, Hopn, Hsp, HF, Hcert⟩ Hnc
  iauintro
  unfold atomic_acc
  iunfold cmtInvLastR at Hinv
  icases Hinv with ⟨%Last, %ht, #Hlaw, #Hinv⟩
  iinv Hinv with Hb Hclose <;> try exact hE
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dc, %Dl, Hk, HK, Hl, #Hfk0, Hregs, >Hct⟩ | ⟨>#Hst, -⟩)
  rotate_left
  · unfold bStopped
    icombine Hopn Hst gives %Hcb
    exact absurd Hcb.2 (by decide)
  haveI := hKBt Dl Dc
  haveI := ht Dc
  ihave Hk := later_mono (dbCrashKeep_take γ.db i0 Dl Dc) $$ Hk
  icases Hk with ⟨%ν, Hh, Hhole⟩
  isimp only [backend.dbHalfV, onFs_some hfs] at Hh
  icases Hh with >Hh
  icases (bbolt.boltState_eq_V γ.db (1 : Qp).half D).1 $$ Hs with ⟨%ν', Hs⟩
  ihave %HD := bbolt.boltStateV_agree γ.db _ _ D Dc ν' ν $$ [Hs Hh]
  · iframe Hs Hh
  obtain ⟨rfl, rfl⟩ := HD
  have hfr : ∀ (X : Data) (μ : Nat), bbolt.boltStateV (GF := GF) γ.db 1 X μ ⊣⊢
      bbolt.boltStateV γ.db (1 : Qp).half X μ ∗ bbolt.boltStateV γ.db (1 : Qp).half X μ := by
    intro X μ
    conv => lhs; rw [← Qp.half_add_half 1]
    exact (bbolt.boltStateV_fractional γ.db X μ).fractional _ _
  ihave Hw := (hfr D ν').2 $$ [Hs Hh]
  · iframe Hs Hh
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists D, ν'
  iframe Hw
  isplit
  · -- abort: as `cmtK_commitAU`'s
    iintro Hw
    imod Hcl with -
    icases (hfr D ν').1 $$ Hw with ⟨Hs, Hh⟩
    imod Hclose $$ [Hh Hhole HK Hl Hregs Hct] with -
    · inext
      ileft
      iunfold cmtBodyLast
      ileft
      iexists D, Dl
      iframe HK Hl Hregs Hct
      iframe #
      iapply dbCrashKeep_putSame γ.db i0 Dl D ν'
      iframe Hhole
      isimp only [backend.dbHalfV, onFs_some hfs]
      iexact Hh
    imodintro
    iframe Hopn Hsp Hnc HF Hcert
    iapply (bbolt.boltState_eq_V γ.db (1 : Qp).half D).2
    iexists ν'
    iexact Hs
  · -- the stop: the backend stopped, the record stepped to `S` kept beside it
    iintro ⟨-, -, Hw⟩
    imod Hcl with -
    imod opn_stop_cmt γ $$ [$Hopn $Hsp] with #Hbs
    imod certKR_step_last γ P W Pkh Pr F KB Dl D S $$ [$Hlaw $Hcert $HK $Hl $HF] with ⟨HK, -, HF⟩
    icases (hfr S (ν' + 1)).1 $$ Hw with ⟨Hs, Hh⟩
    icases recTokF_halves γ $$ Hct with ⟨Hct, Hct2⟩
    imod Hclose $$ [Hh Hhole HK Hct2] with -
    · inext
      ileft
      iunfold cmtBodyLast
      iright
      iframe Hbs
      ileft
      iexists (if S = D then Dl else D), S
      iframe HK Hct2
      iapply dbCrashKeep_putStep γ.db i0 Dl D S ν'
      iframe Hhole
      isimp only [backend.dbHalfV, onFs_some hfs]
      iexact Hh
    imodintro
    iframe Hnc Hbs Hct HF
    iapply (bbolt.boltState_eq_V γ.db (1 : Qp).half S).2
    iexists (ν' + 1)
    iexact Hs

end Perennial.EtcdGrove.etcd_dist.Skel
