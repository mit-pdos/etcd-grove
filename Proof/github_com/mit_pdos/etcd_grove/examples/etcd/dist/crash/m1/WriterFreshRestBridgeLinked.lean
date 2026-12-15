/- I-B, I-L. After publication a fresh backend can be used at the same
rest predicate as a saved backend. The physical lock, hook and live
certificate remain those allocated at open. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshCommit
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStageLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.GuardedSpecs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenGate
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.FreezeLink

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The empty prefix needs the actual initial image. Every later prefix
carries its own positive lower bound, which publication makes usable. -/
theorem freshRestPr_published (γr : ReadNames) (k0 : Nat) (ls lw gr : GName) (nm : SrvLate) :
    freshRestHot (GF := GF) gr ∗ latePub lw nm ⊢
      (□ ∀ v : Data, freshRestPr γr k0 ls lw gr v -∗ srvPrI γr k0 ls v) ∗
      (□ ∀ v : Data, srvPrI γr k0 ls v -∗ freshRestPr γr k0 ls lw gr v) := by
  iintro ⟨#Hhot,#Hpub⟩
  isplitr
  · iintro !> %v H
    icases freshRestPr_read γr k0 ls lw gr v $$ [$Hhot $H] with ⟨H,-⟩
    iexact H
  iintro !> %v H
  iunfold srvPrI at H
  icases H with ⟨%A,#HA,Hn,%hI⟩
  ihave #Hlb := monoNatLbOwn_get ls (1 : Qp).half A.length $$ Hn
  iunfold freshRestPr
  isplitl [Hn]
  · iunfold srvPr; iexists A; iframe HA Hn
    ipureintro; exact Or.inl hI
  iunfold freshRestProtect
  iright; iframe Hhot
  by_cases he : A = []
  · ileft; ipureintro; exact he ▸ hI
  iright; iexists nm, A.length; iframe Hpub Hlb
  ipureintro; exact List.length_pos_iff.mpr he

section transport
variable (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (b : Loc)
  (Pr Pr' Hk : Data → IProp GF)

/-- Change only the rest argument of the certificate law, retaining its
private Last witness and the original commit invariant. -/
theorem cmtInvKcH_rest (i0 : Fs.Ino) (KB IC : Data → Data → IProp GF)
    (Out : Data → IProp GF) (gic gout γt : GName) :
    cmtInvKcH γ P W Pk Pkh Pr i0 KB IC Out gic gout γt Hk -∗
    □ (∀ v, Pr v -∗ Pr' v) -∗ □ (∀ v, Pr' v -∗ Pr v) -∗
    cmtInvKcH γ P W Pk Pkh Pr' i0 KB IC Out gic gout γt Hk := by
  unfold cmtInvKcH cmtInvLastR
  iintro ⟨#H1,#H2,#Hg,#Hs,#Hgo,#Hso,%Last,%ht,#Hl,#Hi⟩ #Hto #Hfrom
  iframe H1 H2 Hg Hs Hgo Hso
  iexists Last; iframe Hi
  isplitr; · ipureintro; exact ht
  iunfold cmtLastLawRLC at Hl
  iunfold cmtLastLawRLC
  iintro !> %Dl %Dn %S %X Hlc HK Hlast Ho Hr #Hh
  ihave Hr := Hfrom $$ %(rbData P S) Hr
  imod Hl $$ %Dl %Dn %S %X Hlc HK Hlast Ho Hr Hh with ⟨HK,Hlast,Ho,Hr⟩
  imodintro; iframe HK Hlast Ho
  iapply Hto $$ %(rbData P S) Hr

theorem hooksSpecH_rest (t : Loc) (h : GoInterface) :
    hooksSpecH γ P Pk Pkh Sv b t h Pr Hk -∗
    □ (∀ v, Pr v -∗ Pr' v) -∗ □ (∀ v, Pr' v -∗ Pr v) -∗
    hooksSpecH γ P Pk Pkh Sv b t h Pr' Hk := by
  unfold hooksSpecH
  iintro (Hnil | ⟨%ho,%he,#Hh⟩) #Hto #Hfrom
  · ileft; iexact Hnil
  iright; iexists ho; isplitr; · ipureintro; exact he
  iintro !> %st %stop %m %u %Φ !> ⟨Hlk,Hpk,Hr,Hpre,Hpay⟩ HΦ
  iapply Hh $$ %st %stop %m %u [Hlk Hpk Hr Hpre Hpay]
  · iframe Hlk Hpk Hpre Hpay
    iapply Hfrom $$ %(rbData P st.S) Hr
  iintro !> ⟨%st',Hlk,Hpk,HSv,Hr,#Hk',Hpay,Hstep⟩
  iapply HΦ; iexists st'
  iframe Hlk Hpk HSv Hk' Hpay Hstep
  iapply Hto $$ %(rbData P st'.S) Hr

/-- The old timer and the new caller share the physical batch lock.
Each can restore the other's view of its rest buckets. -/
theorem isBackendS_rest :
    isBackendS γ P W Pk Pkh Sv b Pr Hk -∗
    □ (∀ v, Pr v -∗ Pr' v) -∗ □ (∀ v, Pr' v -∗ Pr v) -∗
    isBackendS γ P W Pk Pkh Sv b Pr' Hk := by
  unfold isBackendS
  iintro #Hb #Hto #Hfrom
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #H10, #H11, #H12,
    #H13, #H14, #H15, #H16, #H17, #H18, %H19, #H20, %H21, #Hhkc, %md, #H22, #Htag⟩
  iintro !>
  iexists t, rt, tm, db, lg, h
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H10 H12 H13 H14 H15 H16 H17 H18 H20 Hhkc
  isplitr
  · iapply hooksSpecH_rest γ P Pk Pkh Sv b Pr Pr' Hk t h $$ H9 Hto Hfrom
  isplitr
  · iapply sync.isMutex_convert_at $$ H11
    · unfold batchFree
      iintro !> (⟨%st,%db',B,C,D,Hw,Hpk,Hr⟩ | H)
      · ileft; iexists st, db'; iframe B C D Hw Hpk
        iapply Hto $$ %(rbData P st.S) Hr
      iright; iexact H
    · unfold batchFree
      iintro !> (⟨%st,%db',B,C,D,Hw,Hpk,Hr⟩ | H)
      · ileft; iexists st, db'; iframe B C D Hw Hpk
        iapply Hfrom $$ %(rbData P st.S) Hr
      iright; iexact H
  isplitr; · ipureintro; exact H19
  isplitr; · ipureintro; exact H21
  iexists md; iframe Htag
  cases md with
  | plain => iExactEq H22; rfl
  | crash i0 KB IC Out gic gout γt _ _ =>
    unfold cmtInvMH
    iapply cmtInvKcH_rest γ P W Pk Pkh Pr Pr' Hk i0 KB IC Out gic gout γt $$ H22 Hto Hfrom

theorem commitReq_rest (X Y : IProp GF) :
    commitReq γ P Pk Pkh Sv b X Y Pr Hk -∗
    □ (∀ v, Pr v -∗ Pr' v) -∗ □ (∀ v, Pr' v -∗ Pr v) -∗
    commitReq γ P Pk Pkh Sv b X Y Pr' Hk := by
  unfold commitReq hooksReq
  iintro (Hplain | ⟨%t,%h,#Ht,#Hh,%ho,%he,#Hreq⟩) #Hto #Hfrom
  · ileft; iexact Hplain
  iright; iexists t,h; iframe Ht Hh
  iexists ho; isplitr; · ipureintro; exact he
  iintro !> %st %stop %m %u %Φ !> ⟨Hlk,Hpk,HX,Hr,Hpre,Hpay⟩ HΦ
  iapply Hreq $$ %st %stop %m %u [Hlk Hpk HX Hr Hpre Hpay]
  · iframe Hlk Hpk HX Hpre Hpay
    iapply Hfrom $$ %(rbData P st.S) Hr
  iintro !> ⟨%st',Hlk,Hpk,HSv,HY,Hr,#Hk',Hpay,Hstep⟩
  iapply HΦ; iexists st'
  iframe Hlk Hpk HSv HY Hk' Hpay Hstep
  iapply Hto $$ %(rbData P st'.S) Hr

private theorem stopReq_rest :
    stopReq γ P W Pk b Pr -∗
    □ (∀ v, Pr v -∗ Pr' v) -∗ □ (∀ v, Pr' v -∗ Pr v) -∗
    stopReq γ P W Pk b Pr' := by
  unfold stopReq
  iintro ⟨%Pkh,%Sv,%Hk,%X,%Y,HX,#Hcr,#HbS,Hrq⟩ #Hto #Hfrom
  iexists Pkh,Sv,Hk,X,Y; iframe HX Hrq
  isplitr
  · iapply commitReq_rest γ P Pk Pkh Sv b Pr Pr' Hk X Y $$ Hcr Hto Hfrom
  iapply isBackendS_rest γ P W Pk Pkh Sv b Pr Pr' Hk $$ HbS Hto Hfrom

theorem isStopChansM_rest (t : Option Fs.Ino) :
    isStopChansM γ P W Pk b t Pr -∗
    □ (∀ v, Pr v -∗ Pr' v) -∗ □ (∀ v, Pr' v -∗ Pr v) -∗
    isStopChansM γ P W Pk b t Pr' := by
  unfold isStopChansM isStopChansAtM
  iintro ⟨%sc,%dc,%γsc,%γdc,#H1,#H2,#H3,#H4,#HI,#Ht⟩ #Hto #Hfrom
  iexists sc, dc, γsc, γdc; iframe H1 H2 H3 H4 Ht
  unfold stopInv
  iapply inv_iff $$ HI
  inext; imodintro
  isplit
  · iintro (Hp | ⟨Hcls,(⟨Ho,Hreq⟩ | Hrt)⟩)
    · ileft; iexact Hp
    · iright; iframe Hcls; ileft; iframe Ho
      iapply stopReq_rest γ P W Pk b Pr Pr' $$ Hreq Hto Hfrom
    iright; iframe Hcls; iright; iexact Hrt
  · iintro (Hp | ⟨Hcls,(⟨Ho,Hreq⟩ | Hrt)⟩)
    · ileft; iexact Hp
    · iright; iframe Hcls; ileft; iframe Ho
      iapply stopReq_rest γ P W Pk b Pr' Pr $$ Hreq Hfrom Hto
    iright; iframe Hcls; iright; iexact Hrt

end transport

/-- A published fresh backend, including its stop channels, at the
saved writer's predicate. No new lock, commit certificate or hook. -/
theorem freshRest_backend (γr : ReadNames) (k0 : Nat) (ls lw gr : GName) (nm : SrvLate)
    (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (b : Loc)
    (Hk : Data → IProp GF) (t : Option Fs.Ino) :
    freshRestHot gr ∗ latePub lw nm ∗
      isBackendS γ P W Pk Pkh Sv b (freshRestPr γr k0 ls lw gr) Hk ∗
      isStopChansM γ P W Pk b t (freshRestPr γr k0 ls lw gr) ⊢
    isBackendS γ P W Pk Pkh Sv b (srvPrI γr k0 ls) Hk ∗
      isStopChansM γ P W Pk b t (srvPrI γr k0 ls) := by
  iintro ⟨#Hhot,#Hpub,#Hb,#Hsc⟩
  icases freshRestPr_published γr k0 ls lw gr nm $$ [$Hhot $Hpub] with ⟨#Hto,#Hfrom⟩
  isplitr
  · iapply isBackendS_rest γ P W Pk Pkh Sv b (freshRestPr γr k0 ls lw gr)
      (srvPrI γr k0 ls) Hk $$ Hb Hto Hfrom
  iapply isStopChansM_rest γ P W Pk b (freshRestPr γr k0 ls lw gr)
    (srvPrI γr k0 ls) t $$ Hsc Hto Hfrom

/-- The actual hook from freshWalkRows, including the apply registration,
is a freeze certificate at the saved predicate once Finalize releases it. -/
theorem freshRest_freezeCert (γr : ReadNames) (k0 : Nat) (lw γil γb : GName)
    (γA : ApplyNames) (γB : BNames) (P : BParams) (hH : storage.hooksParams P) :
    inv applyN (consInv (GF := GF) γA TRow.triv (crLink γr lw k0 γil)) ∗
      srvRaftLogInv γr.raft ∗ monoNatLbOwn γb 2 ∗ applyRegd γA ⊢
    srvFreezeCert γA P (srvPrI γr k0 γA.ph.ls)
      (fun S => iprop(openedHk 2 γb γr k0 γA γA.ph P γB S ∗ applyRegd γA)) := by
  iintro ⟨#Hinv,#Hlog,#Hrel,#Hreg⟩
  icases openedHk_release 2 γb γr k0 γA γA.ph P hH γB $$ Hrel with ⟨#Hsave,#Hlast⟩
  iapply srvFreezeCert_of (Rw := TRow.triv) γA (crLink γr lw k0 γil) P _
    (ilCertI γr k0 (uint.nat γA.ph.m0.1)) _
  iframe Hinv
  isplitr
  · ihave Hcert := lkCertW_writerI γA (writeLink (revisionLink γr lw)) γr k0 γil $$ Hlog
    iExactEq Hcert; rfl
  isplitr
  · iintro !> %S %mm %hm #Hc !>
    ihave #HC := ilCertI_to_ilCert γr k0 (uint.nat γA.ph.m0.1) (rbData P S) mm.1 $$ Hc
    ihave #Hk := Hsave $$ %S %mm %hm HC
    iframe Hk Hreg
  iintro !> %st1 %st' %hs ⟨#Hk,-⟩ !>
  ihave #Hk' := Hlast $$ %st1 %st' %hs Hk
  iframe Hk' Hreg

end Perennial.EtcdGrove.etcd_dist.Skel
