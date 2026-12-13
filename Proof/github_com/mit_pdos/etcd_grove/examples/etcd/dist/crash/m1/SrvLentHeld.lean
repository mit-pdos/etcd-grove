/- I-L, I-B, I-F. The registered hook's held resources. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentCommit

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- I-L. A resource held only between the save and the commit is at the
actual stored index. Splitting it off restores the ordinary registered lock. -/
theorem obsInX_held (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (hP : ciKeys bk.P) (Ir : IProp GF) (Q R : w64 → IProp GF) (S : Data) (X : VData) :
    let O := fun T => obsInX bk.γB bk.P (mvccW bk.gx)
      (batchLockInv (γ.withPh π) (metaTMR cl π bk.γB bk.P Ir T)) S X
    O (fun m => iprop(Q m ∗ R m)) ⊣⊢ O Q ∗ R (metaIdx S) := by
  dsimp only
  constructor
  · iintro Ho
    iunfold obsInX at Ho
    icases Ho with ⟨HW, HPk, Hv, Hd, Hh, Hr, Hf⟩
    iunfold batchLockInv at HPk
    icases HPk with ⟨%mm, Hmt, HTM, Htk, Hreg, Hterm⟩
    rw [metaTMR_unfold]
    icases HTM with ⟨⟨%S', Hh', %Hm, Hck, #Hrk⟩, HIr, Hl, HQ, HR⟩
    iunfold hkOwn at Hh Hh'
    ihave %heq := ghostVar_agree bk.γB.hkd _ _ _ _ $$ Hh Hh'
    have hi : metaIdx S = mm.1 := metaIdx_of_metaIs (metaIs_of_hkData hP heq.symm Hm)
    rw [hi]
    iframe HR
    iunfold obsInX
    iframe HW Hv Hd Hr Hf
    isplitr [Hh]
    · iunfold batchLockInv
      iexists mm
      iframe Hmt Htk Hreg Hterm
      rw [metaTMR_unfold]
      iframe HIr Hl HQ
      iexists S'
      iunfold hkOwn
      iframe Hh' Hck Hrk
      ipureintro; exact Hm
    · iunfold hkOwn; iexact Hh
  · iintro ⟨Ho, HR⟩
    iunfold obsInX at Ho
    icases Ho with ⟨HW, HPk, Hv, Hd, Hh, Hr, Hf⟩
    iunfold batchLockInv at HPk
    icases HPk with ⟨%mm, Hmt, HTM, Htk, Hreg, Hterm⟩
    rw [metaTMR_unfold]
    icases HTM with ⟨⟨%S', Hh', %Hm, Hck, #Hrk⟩, HIr, Hl, HQ⟩
    iunfold hkOwn at Hh Hh'
    ihave %heq := ghostVar_agree bk.γB.hkd _ _ _ _ $$ Hh Hh'
    have hi : metaIdx S = mm.1 := metaIdx_of_metaIs (metaIs_of_hkData hP heq.symm Hm)
    rw [hi]
    iunfold obsInX
    iframe HW Hv Hd Hr Hf
    isplitr [Hh]
    · iunfold batchLockInv
      iexists mm
      iframe Hmt Htk Hreg Hterm
      rw [metaTMR_unfold]
      iframe HIr Hl HQ HR
      iexists S'
      iunfold hkOwn
      iframe Hh' Hck Hrk
      ipureintro; exact Hm
    · iunfold hkOwn; iexact Hh

/-- I-L. The live writer's registration at the stored prefix. Only the
fractions needed for agreement cross the hook boundary. -/
def heldWriter (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal) (m : w64) : IProp GF :=
  iprop(∃ (kv : GoInterface) (γm : MvccName) (on : Bool) (γs : KVSNames)
      (Reg : IProp GF) (q ql qc qa : Qp) (B : List EntryModel) (pd : Option (List mvcc.Change)),
    □ kvStoreInv kv γm γr on γs ∗ srvRLogLb γr.raft B ∗ ⌜uint.nat m = B.length⌝ ∗
    mvccBackend γm q (etcdStorage bk) Reg ∗ ghostVar γs.st ql (kvModel γr.kv B, pd) ∗
    ghostVar γs.cr qc (crevOf γr.kv B) ∗ dghostVar π.ck (DFrac.own qa) (kvClaim γr.kv B))

/-- I-L, I-F. The hook retains the writer gate and the term evidence.
At zero the initialized writer must distinguish its rest image from
the weaker startup window allowed by the rest filter. -/
def registeredHk (γb : GName) (γr : ReadNames) (k0 n0 : Nat) (P : BParams) (S : Data) : IProp GF :=
  iprop(stageHk γb γr k0 n0 P S ∗ dsRt γr.raft.raft.cl none S ∗
    ⌜uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S⌝)

/-- I-L. The commit reads the registered state under the exact backend
mask. Neither the compaction mirror nor the claim half is consumed. -/
theorem heldWriter_rows (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (Hc : mvccImage_commitE.law (GF := GF))
    (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (Ir : IProp GF) (Q : w64 → IProp GF) (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (S : Data) (X : VData) (hi0 : uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S) :
    let Pk := batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π bk.γB bk.P Ir Q)
    let O := obsInX bk.γB bk.P (mvccW bk.gx) Pk S X
    O -∗ heldWriter γr π bk (metaIdx S) ={(⊤ ∖ ↑bk.γB.db.ns) ∖ ↑cmtN}=∗
      O ∗ heldWriter γr π bk (metaIdx S) ∗ hkSavedRows γr k0 S := by
  intro Pk O
  iintro Ho Hw
  iunfold heldWriter at Hw
  icases Hw with ⟨%kv, %γm, %on, %γs, %Reg, %q, %ql, %qc, %qa, %B, %pd, #Hi, #HB, %hi, Hbe, Hl, Hcr, Hck⟩
  rw [hns]
  obtain ⟨hk, hm⟩ := srvLentKey_mask path
  imod obsInX_mvccImage Hp Hr Hc _ hk hm kv γm γr on γs bk Pk S X q ql qc
    (kvModel γr.kv B) pd (crevOf γr.kv B) Reg $$ [Hbe Hl Hcr Ho] with
      ⟨Hbe, Hl, Hcr, Ho, %hf, -, %u, #Himg⟩
  · iframe Hi Hbe Hl Hcr Ho
  ihave ⟨Ho, Hck, %hmeta⟩ := obsInX_metaClaim γr.raft.raft.cl γ π bk hP Ir Q S X (kvClaim γr.kv B) qa
    $$ [Ho Hck]
  · iframe Ho Hck
  ihave ⟨Ho, Hpair⟩ := obsInX_ciPair γr.raft.raft.cl γ π bk.γB bk.P hP (mvccW bk.gx) Ir Q S X $$ Ho
  imodintro
  iframe Ho
  isplitl [Hbe Hl Hcr Hck]
  · iunfold heldWriter
    iexists kv, γm, on, γs, Reg, q, ql, qc, qa, B, pd
    iframe Hi HB Hbe Hl Hcr Hck
    ipureintro; exact hi
  iunfold hkSavedRows
  isplitr
  · iexists B, u
    iframe HB Himg
    ipureintro
    exact ⟨hi, by intro he; subst B; exact hi0 hi, hmeta.1, hf.2, hmeta.2⟩
  icases Hpair with (%h | #Hpair)
  · ileft; ipureintro; exact h
  · iright; iexact Hpair

/-- I-L, I-B, I-F. The backend's held hook law for the live registration.
The observed data, history, stage and mask are universally quantified
inside the law. Only the lock and its writer know the registration. -/
theorem cmtLastLawR_registered (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (Hc : mvccImage_commitE.law (GF := GF))
    (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (Ir : IProp GF) (Q : w64 → IProp GF) (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hp : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true)
    (c : DataNU) (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (γc γb : GName) (r : Option Nat) (Pr : GMap GoString BktData → IProp GF) :
    let L := fun T => batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π bk.γB bk.P Ir T)
    let R := heldWriter γr π bk
    srvRaftLogInv γr.raft ⊢
      cmtLastLawR bk.γB bk.P (mvccW bk.gx) (L (fun i => iprop(Q i ∗ R i))) Pr
        (kbStageB c γc γb r) (registeredHk γb γr k0 (uint.nat π.m0.1) bk.P) (srvFloorLast π.q) := by
  intro L R
  unfold cmtLastLawR
  iintro #HL !> %Dl %Dn %S %X HK Hlast Ho HPr #Hhook
  iunfold registeredHk at Hhook
  icases Hhook with ⟨#Hstage, #Hrt, %hzero⟩
  have he := obsInX_held γr.raft.raft.cl γ π bk hP Ir Q R S X
  icases he.1 $$ Ho with ⟨Ho, Hw⟩
  icases obsInX_floorLast γr.raft.raft.cl γ π bk.γB bk.P hP (mvccW bk.gx) Ir Q Dn S X $$ [Ho Hlast] with
      ⟨⟨%hle, #Hnew⟩, Ho, -⟩
  · iframe Ho Hlast
  let O := obsInX bk.γB bk.P (mvccW bk.gx) (L Q) S X
  imod kbStageB_step_obs c γc γb r Dl Dn S _ iprop(O ∗ R (metaIdx S)) hle $$ HK [Ho Hw] []
    with ⟨HK, Ho, Hw⟩
  · iframe Ho Hw
  · iintro %n Ha ⟨Ho, Hw⟩
    ihave #Hk := Hstage
    iunfold stageHk at Hk
    icases Hk with ⟨#Hk, -⟩
    imod srvHk_conf γr k0 (uint.nat π.m0.1) bk.P S hp hpin.1 bk.γB path hns
      $$ [$HL $Hk] with ⟨%m, Hm, Hrow⟩
    imod obsInX_saved γr k0 γb n γ π bk.γB bk.P (mvccW bk.gx) Ir Q S X m (R (metaIdx S)) _
      $$ Hstage Ha Ho Hw Hm Hrow Hrt [] with ⟨Ha, Ho, Hw, Hsv⟩
    · iintro - Ho Hw
      iapply heldWriter_rows Hp Hr Hc γr k0 γ π bk Ir Q path hns hP S X hzero $$ Ho Hw
    icases hkSaved_project c.γ γr k0 _ n bk.P S hp hc hpin $$ [$HL $Hsv] with ⟨Himg, Hconf, Hrt', %hpre⟩
    imodintro
    iframe Ha Ho Hw
    iunfold dbCertP
    iframe Himg Hconf Hrt'
    ipureintro; exact hpre
  imodintro
  iframe HK Hnew HPr
  iapply he.2
  iframe Ho Hw

/-- I-L. At return to the ordinary lock the registration is no longer
needed by the backend. This is the give-back direction of hooksSpecH. -/
theorem heldWriter_release (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (Ir : IProp GF) (Q R : w64 → IProp GF) :
    batchLockInv (γ.withPh π) (metaTMR cl π bk.γB bk.P Ir (fun m => iprop(Q m ∗ R m))) ⊢
      batchLockInv (γ.withPh π) (metaTMR cl π bk.γB bk.P Ir Q) ∗ ∃ m, R m := by
  unfold batchLockInv
  iintro ⟨%mm, Hmt, HTM, Htk, Hreg, Hterm⟩
  rw [metaTMR_unfold]
  icases HTM with ⟨Hkey, HIr, Hl, HQ, HR⟩
  isplitr [HR]
  · iexists mm
    rw [metaTMR_unfold]
    iframe Hmt Hkey HIr Hl HQ Htk Hreg Hterm
  · iexists mm.1; iexact HR

end Perennial.EtcdGrove.etcd_dist.Skel
