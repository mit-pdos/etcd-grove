/- Fresh selected-owner swap with distinct idle and held lock rows. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshInitLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD dataBkPath SDK)
section selOpenAndSwap
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The swap borrows the writer token from the selected data invariant.
It restores the same commit invariant with its held row intact. -/
theorem bornROpen_swap0H (gr : GName) (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (js : Ino) (γo γc ρ0 gic gout : GName) (r : Option Nat) (odb : Option backend.Data)
    (γ0 : ApplyNames) (π0 : ApplyPhys) (Lk : TLink GF) (s0 : ApplyState)
    (path : GoString) (γB : BNames) (P : BParams) (W Pk Pkh : BNames → IProp GF) (noFsync : Bool)
    (R : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (io : Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let md := freshPendingMd gr c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half gic gout γo;
    let Qo := fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph ∗ R y);
    let QoOut := fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗ R y);
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      inv applyN (consInv γ0 TRow.triv Lk) -∗
      openOutMH path γB P W Pk Pkh noFsync Qo io md Pr Hk -∗
      ghostVar γ0.st (1 : Qp).half s0 -∗
      |NC={⊤ \ ↑ciN, ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN}=>
        applyThread γ0 s0 ∗ dghostVar π0.wr (DFrac.own 1) false ∗
        (ghostVar γ0.cur (1 : Qp).half.half (futPhys π0 γB) ={((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN, ⊤ \ ↑ciN}=∗
          openOutMH path γB P W Pk Pkh noFsync QoOut io md Pr Hk) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro md Qo QoOut
  iintro #Hs #HinvA Hout Hs0 Hnc
  iunfold openOutMH at Hout
  isimp only [md, freshPendingMd] at Hout
  icases Hout with ⟨#Hcmt, ⟨%oc, Hv, Hcu0, HR⟩, Hdir⟩
  ihave Hst : applyThread γ0 s0 $$ [Hs0 Hcu0]
  · iunfold applyThread; iunfold curOwn; iframe Hs0 Hcu0
  iunfold dataStoreB at Hs
  icases Hs with ⟨#HinvD, -, -⟩
  have hM := setBackend_masks
  imod inv_acc hM.1 $$ HinvD with ⟨Hi, HcloseD⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hi] with ⟨Hnc, >Hrep⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, #Hl1, #Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨%hpr, %R0, %jd, %jm, %js0, %i0, %hd, %hm, %hs, %D, %M, %E, %γo0, %γc0, %nl,
    %hf, #HpR, #Hpins, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Htm, Hsc, Hdbn, #Hnl, Hpo, Htok,
    Hc1, Hc2, Hc3, #Hfl, #Hfl3, Hraw, Hfr, Hroot⟩
  obtain ⟨hR, hown, hpend, hdb, hi0, hmap, ejs, eo, ec, hn0, hn1⟩ := hf
  subst js0; subst γo0; subst γc0
  isimp only [ropenPinB] at Hpo
  icases Hpo with ⟨Hl0, #Hpin0⟩
  ihave #Hcmt0 := Hcmt
  iunfold cmtInvKcH at Hcmt
  icases Hcmt with ⟨-, -, -, -, -, -, #Hlast⟩
  ihave #Hlast' : cmtInvLastR γB P (W γB) (Pk γB) (Pkh γB) (Pr γB)
      (fun Dl Dn => iprop(srvRetired ρ0 ∨ pendingGuard γ0 (futPhys π0 γB) (1 : Qp).half.half ∗ freshKBStage gr c γc g.γb r Dl Dn))
      γo (Hk γB) $$ []
  · iExactEq Hlast; rfl
  haveI : ∀ Dl Dn, Timeless (freshKBStage (GF := GF) gr c γc g.γb r Dl Dn) := by
    intro Dl Dn; unfold freshKBStage; infer_instance
  iunfold tokQ at Htok
  icases Htok with ⟨Htok, HgqT⟩
  imod writer_pending_access_tok γ0 s0 (futPhys π0 γB) TRow.triv Lk ρ0 (1 : Qp).half.half
      γB P (W γB) (Pk γB) (Pkh γB) (Pr γB) io (freshKBStage gr c γc g.γb r) γo (Hk γB)
      ((⊤ \ ↑ciN) \ ↑dataBN) hM.2.1 hM.2.2 $$ [$HinvA $Hst $Hl0 $Hlast' $Htok]
    with ⟨Hst, Hwr0, HcloseC⟩
  imodintro
  iframe Hnc Hst Hwr0
  iintro Hcu4
  imod HcloseC $$ Hcu4 with ⟨Hl0, Htok⟩
  ihave Htok : tokQ _ $$ [Htok HgqT]
  · iunfold tokQ; iframe Htok HgqT
  imod HcloseD $$ [Hd Hpv Hrow Hn Hpf Hv' Htr Hcd Htd Hcm Htm Hsc Hdbn Hl0 Htok Hc1 Hc2 Hc3 Hraw Hfr Hroot] with -
  · inext; ileft
    iunfold dataRepB
    iexists d
    iframe Hd Hl1 Hl2 Hpv Hrow
    iexists n
    iframe Hn Hpf
    iexists (BornPh.ropen js γo γc odb (some ρ0))
    iframe Hv' Htr
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
    isplitr; · ipureintro; exact hpr
    iexists R0, jd, jm, js, i0, hd, hm, hs, D, M, E, γo, γc, nl
    isplitr; · ipureintro; exact ⟨hR, hown, hpend, hdb, hi0, hmap, rfl, rfl, rfl, hn0, hn1⟩
    iframe HpR Hpins Hcpy H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hnl Htok Hc1 Hc2 Hc3 Hfl Hfl3 Hraw Hfr Hroot
    isimp only [ropenPinB]; iframe Hl0 Hpin0
  imodintro
  iunfold openOutMH
  dsimp only [md, freshPendingMd]
  iframe Hcmt0 Hdir
  iexists oc
  dsimp only [QoOut]
  iframe Hv HR

end selOpenAndSwap

end Perennial.EtcdGrove.etcd_dist.Skel
