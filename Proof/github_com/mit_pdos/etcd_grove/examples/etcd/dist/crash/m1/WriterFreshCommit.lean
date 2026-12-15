/- I-B, I-L. Fresh commits before Finalize, and the transition from
the boot window to the initialized rest buckets. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshProducer
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentRest
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvPrI

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- At either stage before release the actual half-counter excludes the
release receipt. The gate therefore still certifies the pre-create image.
The proof leaves the held row and the writer's rest predicate untouched. -/
theorem first_commit_beforeRelease
    (c : DataNU) (γb : GName) (γB : BNames) (P : BParams) (W Pkh : IProp GF)
    (Pr : Data → IProp GF) (γr : ReadNames) (k0 n0 : Nat) (path : GoString)
    (hP : ∀ b ∈ mvcc.restBuckets, P.RB b = true) (hraft : γr.raft.raft = c.γ) (hc0 : γr.kv.c0 = W64 0)
    (hns : γB.db.ns = dbNs path) :
    srvRaftLogInv (GF := GF) γr.raft ⊢
      □ ∀ (S : Data) (X : VData) (n : Nat), ⌜n < 2⌝ -∗
        □ (srvHk γr k0 n0 P S ∗ beforeRelease 2 γb S) -∗
        monoNatAuthOwn γb (1 : Qp).half n -∗
        obsInX γB P W Pkh S X -∗ Pr (rbData P S) -∗ |={(⊤ ∖ ↑γB.db.ns) ∖ ↑cmtN}=>
        monoNatAuthOwn γb (1 : Qp).half n ∗ obsInX γB P W Pkh S X ∗ Pr (rbData P S) ∗
          dbCertP c.γ (n < 3) none S ∗ ⌜preCreateB S⌝ := by
  iintro #Hlog !> %S %X %n %hn ⟨#Hshk,#Hbr⟩ Ha Ho HPr
  iunfold beforeRelease at Hbr
  icases Hbr with (%hpre | #Hlb)
  · imod srvHk_conf γr k0 n0 P S hP hc0 γB path hns $$ [$Hlog $Hshk] with ⟨%m,#Hconf,#Hrow⟩
    imodintro
    iframe Ha Ho HPr
    isplitr
    · iunfold dbCertP
      isplitr
      · iright; ipureintro; exact ⟨by omega, (preCreateB_window hpre).1⟩
      isplitr
      · iexists m; rw [← hraft]; iframe Hconf Hrow
      iunfold dsRt; ileft; ipureintro; exact (preCreateB_window hpre).1.1
    ipureintro; exact hpre
  · icases monoNatLbOwn_valid γb _ n 2 $$ Ha Hlb with %hle
    exact False.elim (by omega)

/-- Start the completion marker at open. The caller keeps one half until
the initial rest buckets have all been created. -/
theorem freshRestPr_seed (γr : ReadNames) (k0 : Nat) (ls lw : GName) (P : BParams) (D : Data)
    (hpre : γr.raft.pre = []) (hc0 : γr.kv.c0 = W64 0) (hD : bkImage.bkPreImage D) :
    srvRLogLb (GF := GF) γr.raft [] ∗ monoNatAuthOwn ls (1 : Qp).half 0 ⊢
    |==> ∃ g : GName, freshRestCold g ∗ freshRestPr γr k0 ls lw g (rbData P D) := by
  iintro H
  ihave Hpr := srvPr_bootWin γr k0 ls (rbData P D) hpre hc0 (bootWinOk_rbData_pre P hD) $$ H
  imod dghostVar_alloc (GF := GF) false with ⟨%g,Hg⟩
  icases dghostVar_halves g false $$ Hg with ⟨H1,H2⟩
  imodintro; iexists g
  isplitl [H1]; · iexact H1
  iunfold freshRestPr; iframe Hpr
  iunfold freshRestProtect; ileft; iexact H2

/-- A complete freshly initialized view includes the revision committed
by NewAuthStore, and every non-auth bucket of the initial model. -/
theorem restImgI_first_view (γr : ReadNames) (k0 : Nat) (v : Data)
    (hpre : γr.raft.pre = []) (hv : ∀ n ∈ mvcc.restBuckets, v.lookup n = bootRestView.lookup n) :
    restImgI γr k0 [] v := by
  constructor
  · rw [hpre, List.nil_append]
    refine ⟨id, ⟨leaseTTLsGeReq_nil _, leaseTTLsMt_nil _ _⟩, ?_⟩
    intro n hn hna
    rw [show (kvLeases γr.kv []).ids = [] from rfl, apply.restLeasesWith_nil]
    change v.lookup n = restBootBk.lookup n
    rw [hv n hn]
    have ha : go!"auth" ≠ n := by rintro rfl; exact hna (by simp [auth.authBkts])
    have hu : go!"authUsers" ≠ n := by rintro rfl; exact hna (by simp [auth.authBkts])
    have hr : go!"authRoles" ≠ n := by rintro rfl; exact hna (by simp [auth.authBkts])
    unfold bootRestView authBucketsAfter
    rw [GMap.lookup_insert_ne _ _ hr, GMap.lookup_insert_ne _ _ hu, GMap.lookup_insert_ne _ _ ha]
  · have he : authDataOf v = authDataOf bootRestView := by
      unfold authDataOf
      rw [hv go!"auth" (by decide), hv go!"authUsers" (by decide), hv go!"authRoles" (by decide)]
    unfold authBucketsAt
    rw [he]
    simp only [srvImgModelOn, hpre, List.nil_append]
    exact authBucketsAt_after restBootBk

/-- Combine both cold halves inside the lock. The hot receipt is
persistent and certifies the completed initial view even at prefix zero. -/
theorem freshRestPr_activate (γr : ReadNames) (k0 : Nat) (ls lw g : GName) (v : Data)
    (hpre : γr.raft.pre = []) (hv : ∀ n ∈ mvcc.restBuckets, v.lookup n = bootRestView.lookup n) :
    freshRestCold (GF := GF) g ∗ freshRestPr γr k0 ls lw g v ==∗
    freshRestHot g ∗ freshRestPr γr k0 ls lw g v := by
  unfold freshRestPr freshRestProtect freshRestCold freshRestHot
  iintro ⟨H1,Hpr,(H2 | ⟨#Hhot,-⟩)⟩
  · imod dghostVar_update_halves true g false false $$ H1 H2 with ⟨H1,-⟩
    imod dghostVar_persist g _ _ $$ H1 with #Hhot
    imodintro; iframe Hpr
    isplitr; · iexact Hhot
    iright; iframe Hhot; ileft; ipureintro
    exact restImgI_first_view γr k0 v hpre hv
  · ihave %hf := dghostVar_agree g false _ true _ $$ H1 Hhot
    cases hf

/-- The lock can now be read at srvPrI. If the completion witness has
advanced, the positive counter rules out an empty-prefix boot window. -/
theorem freshRestPr_read (γr : ReadNames) (k0 : Nat) (ls lw g : GName) (v : Data) :
    freshRestHot (GF := GF) g ∗ freshRestPr γr k0 ls lw g v ⊢
      srvPrI γr k0 ls v ∗ (srvPrI γr k0 ls v -∗ freshRestPr γr k0 ls lw g v) := by
  unfold freshRestPr
  iintro ⟨#Hhot,Hpr,Hguard⟩
  iunfold srvPr at Hpr
  icases Hpr with ⟨%A,#HA,Hn,%hr⟩
  ihave %him : ⌜restImgI γr k0 A v⌝ $$ [Hn Hguard]
  · rcases hr with hI | ⟨rfl,-⟩
    · ipureintro; exact hI
    iunfold freshRestProtect at Hguard
    icases Hguard with (Hc | ⟨-,(%hI | ⟨%nm,%n,-,#Hlb,%hn⟩)⟩)
    · ihave %hf := dghostVar_agree g false _ true _ $$ Hc Hhot
      cases hf
    · ipureintro; exact hI
    · ihave %hle := monoNatLbOwn_valid ls _ 0 n $$ Hn Hlb
      exact False.elim (by omega)
  isplitl [Hn]
  · iunfold srvPrI; iexists A; iframe HA Hn; ipureintro; exact him
  iintro Hpr; iframe Hguard
  iapply srvPrI_to_srvPr γr k0 ls v $$ Hpr

/-- Carry the completion witness unchanged through the save. The
membership certificate and the saved-write bound share one opening. -/
theorem lkCertHeld_writer_freshRest (threshold : Nat) (γ : ApplyNames) (γr : ReadNames)
    (k0 : Nat) (lw γl γb g : GName) :
    srvRaftLogInv (GF := GF) γr.raft ∗ (⌜γ.ph.m0.1 = W64 0⌝ ∨ monoNatLbOwn γb threshold) ⊢
      lkCertHeld γ (writerLink (gatedLink threshold γb (writeLink (revisionLink γr lw))) γr k0 γl)
        (freshRestPr γr k0 γ.ph.ls lw g)
        (fun v m => iprop(ilCert γr k0 (uint.nat γ.ph.m0.1) v m ∗ (⌜m = W64 0⌝ ∨ monoNatLbOwn γb threshold)))
        (batchWrites lw γ.ph.q γ.ph.m0.1) (savedWrites lw γ.ph.q γ.ph.m0.1) := by
  iintro H
  ihave #Hlc := lkCertHeld_writer_phase threshold γ γr k0 lw γl γb $$ H
  iunfold lkCertHeld at Hlc
  unfold lkCertHeld freshRestPr
  iintro !> %v ⟨⟨Hpr,Hg⟩,HI⟩
  ihave HW := Hlc $$ %v [$Hpr $HI]
  iunfold commitLkW at HW
  iunfold commitLkW
  iintro %s %m %hpd %hok %hge HL
  imod HW $$ %s %m %hpd %hok %hge HL with ⟨HL,Hpr,#Hc,HJ⟩
  imodintro; dsimp only; iframe HL Hpr Hg Hc HJ

/-- At an initialized zero-index commit, read the completed rest image
without spending the bucket predicate. This supplies the zero-prefix
case of the saved-row reader directly from the ordinary hook. -/
theorem freshRestPr_zero (γr : ReadNames) (k0 i : Nat) (ls lw g : GName) (P : BParams) (S : Data)
    (hp : ∀ b ∈ mvcc.restBuckets, P.RB b = true) (hz : γr.raft.ai0 = W64 0) :
    freshRestHot (GF := GF) g ∗ freshRestPr γr k0 ls lw g (rbData P S) ∗ srvHk γr k0 i P S ⊢
      freshRestPr γr k0 ls lw g (rbData P S) ∗ ⌜uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S⌝ := by
  iintro ⟨#Hhot,Hpr,#Hhk⟩
  icases freshRestPr_read γr k0 ls lw g (rbData P S) $$ [$Hhot $Hpr] with ⟨Hpr,Hback⟩
  iunfold srvPrI at Hpr
  icases Hpr with ⟨%A,#HA,Hn,%hI⟩
  isplitl [Hn Hback]
  · iapply Hback
    iunfold srvPrI; iexists A; iframe HA Hn; ipureintro; exact hI
  iapply srvHk_zero_of_restImgI γr k0 i P S hp hz A hI $$ Hhk

/-- After publication a positive prefix can replace the initial image
inside the marker. This is the update used on the first applied entry. -/
theorem freshRestPr_snoc (γr : ReadNames) (k0 : Nat) (ls lw g : GName) (v : Data)
    (A : List EntryModel) (m : EntryModel) (nm : SrvLate) :
    freshRestHot (GF := GF) g ∗ latePub lw nm ∗ monoNatLbOwn ls (A ++ [m]).length ∗
      srvPr γr k0 ls v ⊢ freshRestPr γr k0 ls lw g v := by
  iintro ⟨#Hhot,#Hpub,#Hlb,Hpr⟩
  iunfold freshRestPr; iframe Hpr
  iunfold freshRestProtect; iright; iframe Hhot
  iright; iexists nm,(A ++ [m]).length; iframe Hpub Hlb
  ipureintro; simp

/-- Finalize changes only the membership buckets. Their creation
preserves both the boot window and the completed empty-prefix image. -/
theorem freshRestPr_rbUpdS_memBkts (γr : ReadNames) (k0 : Nat) (ls lw g : GName) (r : Data) :
    ⊢ rbUpdS (GF := GF) (freshRestPr γr k0 ls lw g) (fun _ => True) r (schema.withMemBkts r) := by
  unfold rbUpdS freshRestPr
  iintro %v0 %v1 %h0 %h1 %_ ⟨Hpr,Hguard⟩
  iunfold srvPr at Hpr
  icases Hpr with ⟨%A,#HA,Hn,%hr⟩
  imodintro
  isplitl [Hn]
  · iunfold srvPr; iexists A; iframe HA Hn
    ipureintro; exact restImg_withMemBkts (fun n => h0 n trivial) (fun n => h1 n trivial) hr
  unfold freshRestProtect
  icases Hguard with (Hcold | ⟨#Hhot,(%hI | Hpub)⟩)
  · ileft; iexact Hcold
  · iright; iframe Hhot; ileft
    ipureintro; exact restImgI_withMemBkts (fun n => h0 n trivial) (fun n => h1 n trivial) hI
  · iright; iframe Hhot; iright; iexact Hpub

end Perennial.EtcdGrove.etcd_dist.Skel
