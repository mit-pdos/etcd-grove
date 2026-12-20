/- Keep the retirement name from the first backend open through the
handover to the pinned member. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealWalkLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalOpenLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 4800000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
section memberSel
open Iris.ProgramLogic Robustness Net etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open WalKeepR
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

open Perennial.EtcdGrove.Robust (WalAbs atCtxD)

/-- After the alarm observation, the running half and selected writer
still have the retirement name that the timer and late slot use. -/
def freshPinnedBackend (L : GooseLocalGS etcdDistGF) (γd : GName) (γA : ApplyNames)
    (γB : BNames) (i0 : Ino) (ρw : GName) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ (γt : GName) (g : DataGB) (x : GName × Ino × Option Nat × GName),
    bornPinD γd γt ∗ ⌜gnAtB g γt⌝ ∗
    dataStoreB (memberDataNU c d bl i) (image c d bl) sameImage L g γd γt (seamLbStar c d i L γt) ∗
    ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 x false (some ρw)) ∗
    bootClosed g.γb ∗ ⌜x.2.1 = i0⌝ ∗ selectedWriterB (memberDataNU c d bl i) g.γb x γB ρw γA ∗
    runMoveCellB L x.1 x.2.1 γB)

private def freshPinnedHo (γA : ApplyNames) (ρw p : GName) : FreshBackendHo etcdDistGF :=
  fun L γd _ _ _ _ γB i0 =>
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    iprop(freshPinnedBackend c d bl i L γd γA γB i0 ρw ∗
      applyRegd γA ∗ ghostVar p (1 : Qp).half ρw)

variable (π : NetProtoGS) (a : Inputs)

/-- The one-shot ticket returns the permit from the same floor as the
writer. This changes only the data component of the handover. -/
private def freshPermitSeam (L : GooseLocalGS etcdDistGF) (γw γd γf : GName)
    (γA : ApplyNames) (p : GName) : RestartSeam etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let K := memberPinnedSeam c d bl i π a L γw γd γf γA p
  { K with TkS := fun s c0 B I J idx => iprop(runPermitB γf ∗ K.TkS s c0 B I J idx) }

/-- Recover the pre-open floor and deposit the live store in the fresh
cell. The other running half goes into the ticket at its original writer. -/
private theorem dataHandoverAtPinned (γA : ApplyNames) (ρw p : GName) (hrd : γA.rd = true) :
    ImgR.dataHandoverAt.spec (member c d bl i (pinInputs a))
      (fun L γw γd γf => freshPermitSeam c d bl i π a L γw γd γf γA p)
      (fun _ γd γf => bornPinD (GF := etcdDistGF) γd γf)
      (freshPinnedHo c d bl i γA ρw p) := by
  intro L E γd γf bk Lk Ir cfg γw γB i0 RH WH RU FU γc γt γa
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  dsimp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra, realSD, FDB, freshPinnedHo]
  iintro #Hm #Hav #HP - ⟨Hho, #Hreg, Hpin⟩ Hpre
  ihave #Hmember : bornMember (memberDataNU c d bl i) L γd $$ []
  · iunfold bornMember
    iexists RH, WH, RU, FU, (memberIdD d i), γw, γc, γt, γa
    isplitr; · iExactEq Hm; rfl
    iExactEq Hav; rfl
  iunfold freshPinnedBackend at Hho
  icases Hho with ⟨%γf1, %g, %x, #Hbd, %hgn, #HDS, Hv, #Hcl, %hi, #Hsw, #HmoveCell⟩
  iunfold PreDB at Hpre
  icases Hpre with ⟨%γf0, %g0, #Hbd0, %hgn0, Htok, ⟨Hpend, Hpermit⟩, %w0, #Hb0, %hw0⟩
  ihave %heqf := bornPinD_agree γd γf1 γf0 $$ Hbd Hbd0
  subst heqf
  ihave %heqp := bornPinD_agree γd γf γf1 $$ HP Hbd
  subst heqp
  obtain rfl : g = g0 := gnAtB_agree hgn hgn0
  ihave #Hfm := bornStoreFloor_holds (memberDataNU c d bl i) (image c d bl) sameImage L g γd γf
      (seamLbStar c d i L γf) $$ HDS
  imodintro
  iexists dataKeepB (memberDataNU c d bl i) (image c d bl) sameImage L g γd γf (seamLbStar c d i L γf),
    dataTokB L g
  isplitr
  · ipureintro
    apply dataCrash_of_born c d bl i (pinInputs a) (fun _ _ _ => rfl) L γd γf
    refine ⟨inferInstance, fun L' Q V' hQ => ?_⟩
    exact dataBorn_crashN_holds Q L L' V' (memberDataNU c d bl i) (image c d bl) sameImage
      crashCoreF_law_holds g γd γf (Robust.SDK (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf))
      (walLbF (P := skelP) walOf γf) (nrBOf (memberNr c d i L) L γf) (memberNr c d i L) (memberNr c d i L')
      hQ (fun _ => .rfl) (image_gen c d bl L L')
      (by unfold image sameImage; exact srvImageM_hDet (hG := ⟨G, atCtx L'⟩) (memberClD c d bl).γ)
      (fun _ _ _ => by dsimp only [nrBOf, memberNr]; iintro !> ⟨%w, -, #Hn⟩; isplitr <;> iexact Hn)
  isplitr
  · iunfold dataKeepB; iframe HDS Hcl
  isplitl [Htok]; · iexact Htok
  isplitl [Hv Hpin Hpermit]
  · iunfold freshTicket
    iintro %cfg' %srv %c0 %J %hc #Hdd
    have heq : cfg'.DataDir' = (memberDataNU c d bl i).dd := hc.1
    simp only [freshPermitSeam, memberPinnedSeam]
    iframe Hpermit
    isplitl [Hv Hpin]
    · iunfold memberPinnedTk
      iexists γA.ph, ρw
      iframe Hpin
      rw [show γA.withPh γA.ph = γA from rfl]
      simp only [memberSelectedStoreAt, selectedActiveAt]
      iframe Hreg Hmember
      isplitl [Hv]
      · iexists g, 0, x
        iframe HDS Hv Hsw HmoveCell
        ipureintro; exact ⟨hgn, hi, Nat.zero_le _⟩
      isplitr; · ipureintro; exact hrd
      iexists g; iframe Hcl; ipureintro; exact hgn
    iExactEq Hdd; rw [heq]
  isplitl [Hpend]
  · isplitl [Hpend]
    · iexact Hpend
    iExactEq Hfm; rfl
  iexists w0
  iframe Hb0
  ipureintro; exact hw0.2

/-- The new server consumes the WAL view once. Its stop and snapshot
paths use the same floor and the same writer pin as the opening. -/
def freshPinnedReturn (L : GooseLocalGS etcdDistGF) (γw γd γf : GName) (γA : ApplyNames)
    (γB : BNames) (i0 : Ino) (p : GName) (srv : Loc) (γrn : RNNames etcdDistGF)
    (h : WalH etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let K := memberPinnedSeam c d bl i π a L γw γd γf γA p
  iprop(K.Qo γrn ∗ K.Qs i0 h ∗ K.RD ∗ rnWalViewKF γrn.walK rnViewK0 true ∗
    □ (∀ j : Nat, rnCommitLb γrn.walK.γc j -∗ K.Cb j) ∗
    □ (∀ l : List LogEntry, Perennial.EtcdGrove.walCommitLb γrn.wal l -∗ ⌜l ≠ []⌝ -∗ K.Hn) ∗
    (∀ J : Ino, runPermitB γf ∗ K.TkS srv γrn.commit0 γB i0 J (W64 0)))

/-- Complete the handover at the last step of NewServer. The constructor
uses the WAL handle from bootstrap and the deposit returned by raft.
The ticket has the retirement name shared with the observer. -/
theorem freshPinnedHandover
    (hcw : ∀ L γw γf h, a.codeWF L γw γf h =
      codeWFL (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd L γw γf h)
    (L0 : GooseLocalGS etcdDistGF)
    (γw γd γc γt γa γh γp γl γs γf : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (wh bk srv : Loc) (Lk : TLink etcdDistGF) (γA : ApplyNames) (γB : BNames)
    (i0 : Ino) (ρw p : GName) (γrn : RNNames etcdDistGF) (hw : WalH etcdDistGF)
    (hwal : γrn.wal.h = hw) (hrd : γA.rd = true) (hc : (member c d bl i (pinInputs a)).cfgOk cfg) :
    let L := atCtx L0
    let R := member c d bl i (pinInputs a)
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ memberInvU R.K (RHf (G := G) R L γw γp γs) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γd)
        R.cl R.id γw γd γc γt γa -∗
      £ 1 -∗ £ 1 -∗ □ (R.U L γw -∗ False) -∗
      □ memberRc (G := G) (memberDataNU c d bl i).γsd L γw γf -∗ □ R.rows L -∗
      bornPinD γd γf -∗ freshCell (G := G) R L γw γd γa γh γp γl γs -∗ token (GF := etcdDistGF) γh -∗
      snapAvailR (GF := etcdDistGF) γa 0 -∗ (R.FW L).walHandleHoU γw wh -∗
      (R.FD L).isDataStoreO γd -∗ freshPinnedBackend c d bl i L γd γA γB i0 ρw -∗
      applyRegd γA -∗ ghostVar p (1 : Qp).half ρw -∗
      srvCfgFieldAddr srv go!"DataDir" ↦□ cfg.DataDir' -∗
      □ memberRn (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd L γw γf γrn.walK hw -∗
      notCrashed (hC := L.goose_crashGS) ={⊤}=∗
      notCrashed (hC := L.goose_crashGS) ∗ freshPinnedReturn c d bl i π a L γw γd γf γA γB i0 p srv γrn hw := by
  intro L R
  letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩

  subst hw
  let K := memberPinnedSeam c d bl i π a L γw γd γf γA p
  let Rc := memberRc (G := G) (memberDataNU c d bl i).γsd
  let Rn := memberRn (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd
  haveI : ∀ L' γ, Timeless (R.PreW L' γ) := by
    intro L' γ
    simp only [R, member, ImgR.ofParts, parts, memberParts, WalU.PreW]
    infer_instance
  haveI : ∀ L' γ, Timeless (R.PreD L' γ) := fun L' γ => PreDB_timeless L' γ
  have hWh : ImgR.walHandover.spec R Rc Rn :=
    walHandover c d bl i (pinInputs a) (fun _ _ _ => rfl) hcw
  have hD := dataHandoverAtPinned c d bl i π a γA ρw p hrd
  have hW : ⊢ R.CodeWF L γw γf wh -∗ □ Rn L γw γf γrn.walK γrn.wal.h ={⊤}=∗
      R.CodeWF L γw γf wh ∗ K.Qo γrn ∗ K.Qs i0 γrn.wal.h :=
    freshSeamW c d bl i { pinInputs a with seams := seams G π bl c d i }
      (fun _ _ _ _ => ⟨rfl, rfl⟩) hcw L rfl γw γd γf wh γrn i0
  have hcb : RestartSeam.cb.law K := seams_cb c d bl i π L γw γd γf
  have hhn : RestartSeam.hn.law K := seams_hn c d bl i π L γw γd γf
  have hRD : ⊢ K.RD := by
    show ⊢ (iprop(True) : IProp etcdDistGF)
    ipureintro; trivial
  iintro #Hmi Hlc1 Hlc2 #HnU #HRc #Hrows #HP #Hcell Hth #H0 Hwh Hds Hbk #Hreg Hpin #Hdd #HRn Hnc
  ihave #HC : R.K.Clb [] $$ []
  · have hnil : ⊢ R.K.Clb [] := skelClb_nil (GF := etcdDistGF) (memberClD c d bl).γ.cl
    iapply hnil
  imod fresh_handoverAt R (fun L γw γd γf => freshPermitSeam c d bl i π a L γw γd γf γA p)
    (fun _ γd γf => bornPinD (GF := etcdDistGF) γd γf) hD Rc Rn hWh L rfl
    γw γd γc γt γa γh γp γl γs γf wh bk Lk (fun _ => iprop(True)) [] cfg γB i0
    $$ Hmi Hlc1 Hlc2 HnU HRc Hrows HP Hcell Hth Hnc H0 HC Hwh Hds [Hbk Hpin]
    with ⟨Hnc, Hcw, Hcd, Hvw⟩
  · iunfold freshPinnedHo; iframe Hbk Hreg Hpin
  imod hW $$ Hcw HRn with ⟨-, HQo, HQs⟩
  icases hcb i0 γrn.wal.h γrn $$ [$HQs $HQo] with ⟨HQs, HQo, #Hcb⟩
  icases hhn i0 γrn.wal.h γrn $$ [$HQs $HQo] with ⟨HQs, HQo, #Hhn⟩
  ihave Hview := Hvw $$ %γrn.walK %γrn.wal.h HRn
  ihave HRD : K.RD $$ []
  · iapply hRD
  imodintro
  iframe Hnc
  simp only [freshPinnedReturn]
  isplitl [HQo]; · iExactEq HQo; rfl
  isplitl [HQs]; · iExactEq HQs; rfl
  isplitl [HRD]; · iExactEq HRD; rfl
  isplitl [Hview]; · iExactEq Hview; rfl
  isplitr; · iintro !>; iExactEq Hcb; rfl
  isplitr; · iintro !>; iExactEq Hhn; rfl
  iintro %J
  iunfold freshTicket at Hcd
  ihave Htk := Hcd $$ %cfg %srv %γrn.commit0 %J %hc Hdd
  iExactEq Htk; rfl

end X04
end memberSel
end Perennial.EtcdGrove.etcd_dist.Skel
