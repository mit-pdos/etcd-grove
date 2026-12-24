/- The guarded backend handle across the fresh bootstrap walk. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshFinalizeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshBackendSelLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD dataBkPath)
open go_etcd_io.etcd.server.v3.etcdserver.cindex

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] [HasExt idIssueExt]


def freshWalkRows (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (γd : GName) (bkl : Loc) (lw γl gr : GName) (γr : ReadNames) (γs : srvApi.KVSNames) (k0 : Nat) (Ir : BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (WLb : GName → Nat → IProp GF) (fin : Bool) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  let BQ : BNames → w64 → IProp GF := fun _ _ => iprop(True)
  let TM := freshClaimRow p.cl none lw Ir BQ
  let TMh := heldClaimRow (freshRtMeta p.cl none lw) lw Ir BQ
  iprop(∃ (γf : GName) (g : DataGB) (γo : GName) (i0 : Ino) (r : Option Nat) (γc ρ : GName)
      (γA : ApplyNames) (gBoot : GName) (bk : bootstrappedBackend) (cil : Loc) (d : mvcc.KBReal)
      (D : Data) (gic gout : GName) (Hk : Data → IProp GF),
    bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ dataStoreB c img eqD L g γd γf (WLb γf) ∗
    ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 (γo, i0, r, γc) false (some ρ)) ∗
    bkCloseBG (G := G) L (openingGate 2 g.γb γA) bkl d.γB ∗
    runMoveCellB L γo i0 d.γB ∗
    tmpCell (atCtxD L) (config.snapDirOf c.dd) ∗
    lastWriteHalf γA.ph.q γA.ph.m0.1 ∗ bootSeal gBoot (W64 0) ∗
    bkl ↦□ bk ∗ ⌜bk.snapshot' = null ∧ bootBackendData γA d D⌝ ∗
    bootBackendRowsQGTM cfg bk γA (1 : Qp).half.half cil d p.cl (monoNatLbOwn g.γb 2)
      (ciSavedFreshAt gBoot lw p.cl)
      (Lk := writerLink (gatedLink 2 g.γb (writeLink (revisionLink γr lw))) γr k0 γl) (rd := true)
      (Hp := iprop(cmtInvKcH d.γB d.P (mvcc.api.mvccW d.gx)
          (batchLockInv γA (TM γA.ph d.γB d.P (Ir d.γB) (BQ d.γB)))
          (batchLockInv γA (TMh γA γA.ph d.γB d.P (Ir d.γB) (BQ d.γB)))
          (freshRestPr γr k0 γA.ph.ls lw gr)
          (freshPendingKB gr c γc g.γb ρ r γA γA.ph (1 : Qp).half.half) (kbStageIC c g.γb)
          (pendingOut ρ γc) gic gout γo Hk ∗
        ∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗ dataHalfKA cfg.DataDir' ∗
    ⌜Hk = fun S => iprop(openedHk 2 g.γb γr k0 γA γA.ph d.P d.γB S ∗ applyRegd γA)⌝ ∗
    (freshPhaseTicket γr γA.ph {d with cm := true} D γs lw gr ρ .installed ∗
      freshSnapshot γr {d with cm := true}
        (batchLockInv γA (TM γA.ph d.γB d.P (Ir d.γB) (BQ d.γB))) (freshRestPr γr k0 γA.ph.ls lw gr)) ∗
    isBackendSG (openingGate 2 g.γb γA) d.γB d.P (mvcc.api.mvccW d.gx)
      (batchLockInv γA (TM γA.ph d.γB d.P (Ir d.γB) (BQ d.γB)))
      (batchLockInv γA (TMh γA γA.ph d.γB d.P (Ir d.γB) (BQ d.γB)))
      iprop(True) d.be (freshRestPr γr k0 γA.ph.ls lw gr) Hk ∗
    isStopChansMG (openingGate 2 g.γb γA) d.γB d.P (mvcc.api.mvccW d.gx)
      (batchLockInv γA (TM γA.ph d.γB d.P (Ir d.γB) (BQ d.γB))) d.be (some i0)
      (freshRestPr γr k0 γA.ph.ls lw gr) ∗ bootLeftW p.N d.γB ∗
    freshStorageReserve {d with cm := true}
      (batchLockInv γA (TM γA.ph d.γB d.P (Ir d.γB) (BQ d.γB))) D
      (freshRestPr γr k0 γA.ph.ls lw gr) ∗
    plHook d.γB func.nil ∗ rbOwnIn d.γB (fun _ => True)
      (if fin then schema.withMemBkts (rbData d.P D) else rbData d.P D) ∗
    backendReaderTokens rdSlotsN d.γB d.P d.be ∗ dlInit d.γB ∗ hvV d.γB (hvWInit d.P D) ∗
    srSlot d.γB d.be ∗ rbClaimToks d.γB d.P (fun _ => True) ∗ okCl d.γB d.P D ∗
    (if fin then monoNatLbOwn g.γb 2 else backend.wbTok d.γB))

/-- These two extra linear resources travel to the open with the initial link. -/
def freshWalkLink (L : GooseLocalGS GF) (lw γl gr : GName) (γr : ReadNames) (k0 : Nat) : TLink GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  let K : TLink GF := crLink γr lw k0 γl
  ⟨iprop(K.B ∗ freshRestCold gr ∗ dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate)),
    K.IL, by infer_instance, fun _ _ => by infer_instance⟩

def freshWalkData (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (lw γl gr : GName) (γs : srvApi.KVSNames) (WLb : GName → Nat → IProp GF) : DataUI GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  { FDB c img eqD p L WLb with
    backendU := fun γd bkl _ γr k0 Ir cfg fin =>
      freshWalkRows c img eqD p L γd bkl lw γl gr γr γs k0 Ir cfg WLb fin
    openCertU := fun _ => iprop(True)
    openLinkU := fun Lk γr k0 => iprop(
      ⌜Lk = freshWalkLink L lw γl gr γr k0 ∧ γr.raft = ⟨{ c.γ with reg := γr.raft.raft.reg }, [], W64 0⟩ ∧ kvPin c.γ γr.kv⌝ ∗
      srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft [])
    openLinkU_persistent := by intros; infer_instance }

variable (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (lw γl gr : GName) (γs : srvApi.KVSNames) (WLb : GName → Nat → IProp GF)

/-- `dataU.bootstrapBackend_freshWalk` for any predicate of the error (p2-su-err). -/
theorem dataU.bootstrapBackend_freshWalkErr (Er : GoInterface → IProp GF) [HasExt reflectExt]
    [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
    [∀ γf j, Timeless (WLb γf j)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir') (hcl : p.cl = c.cl)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (hwb : p.N + 7 + bootWB ≤ backend.wbInit) (hdbo : storage.dbOpensOk)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ThreadBoundLe GF (2 ^ 29))
    (hR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ReceiptBoundLe GF (2 ^ 60))
    (hVal : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.Validate.specErr Er (GF := GF)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataU.bootstrapBackend.specErr Er (freshWalkData c img eqD p L lw γl gr γs WLb) cfg := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro γd ss Q Lk γr k0 Ir
  simp only [freshWalkData, FDB]
  iintro %Φ ⟨Hpkg, Hzap, Hcfg, Hfg, Hev, #Htp, Hlc, HUS, Hsn, -, ⟨%hl, #Hlog, #Hlb⟩, HLB, HIr, HAU⟩ HΦ
  obtain ⟨rfl, hpin⟩ := hl
  isimp only [freshWalkLink] at HLB
  icases HLB with ⟨HLB, Hcold, Hlw⟩
  let C := { c with γ := { c.γ with reg := γr.raft.raft.reg } }
  have hUS : isDataStoreUB C img eqD L γd WLb = isDataStoreUB c img eqD L γd WLb := rfl
  have hO : isDataStoreOB C img eqD L γd WLb = isDataStoreOB c img eqD L γd WLb := rfl
  have hSn : snapUB (G := G) C L γd ss = snapUB c L γd ss := rfl
  have hRows : ∀ bkl, freshOuterRows C img eqD p L γd bkl lw γl gr γr γs k0 Ir cfg WLb =
      freshOuterRows c img eqD p L γd bkl lw γl gr γr γs k0 Ir cfg WLb := fun _ => rfl
  have h := dataU.bootstrapBackend_freshWriterErr Er C img eqD p L cfg hdd hcl htrans hwb hdbo hT hR hVal WLb
    γd ss Q lw γl gr γr γs k0 Ir
  simp only [hUS, hO, hSn, hRows] at h
  iapply h $$ [Hpkg Hzap Hcfg Hfg Hev Hlc HUS Hsn HLB Hcold Hlw HIr HAU]
  · iframe Hpkg Hzap Hcfg Hfg Hev Htp Hlc HUS Hsn Hlog Hlb Hcold Hlw HLB HIr HAU
    ipureintro; exact hpin
  inext
  iintro %bkl %err Hpost
  iapply HΦ
  icases Hpost with (⟨%He, HQ, HO, Hsn, HB⟩ | He)
  · ileft
    iframe HQ HO Hsn
    isplitr; · ipureintro; exact He
    iExactEq HB; rfl
  · iright; iexact He

theorem dataU.bootstrapBackend_freshWalk [HasExt reflectExt]
    [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
    [∀ γf j, Timeless (WLb γf j)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir') (hcl : p.cl = c.cl)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (hwb : p.N + 7 + bootWB ≤ backend.wbInit) (hdbo : storage.dbOpensOk)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ThreadBoundLe GF (2 ^ 29))
    (hR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ReceiptBoundLe GF (2 ^ 60)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataU.bootstrapBackend.spec (freshWalkData c img eqD p L lw γl gr γs WLb) cfg :=
  dataU.bootstrapBackend_freshWalkErr c img eqD p L lw γl gr γs WLb errNe cfg hdd hcl htrans hwb hdbo hT hR
    (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.Validate.specErr_errNe schema.wp_Validate)

theorem dataU.backendClose_freshWalk [HasExt reflectExt] :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataU.backendClose.spec (freshWalkData c img eqD p L lw γl gr γs WLb) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro γd bkl Lk γr k0 Ir cfg fin
  simp only [freshWalkData, FDB]
  iintro %Φ ⟨#Hpkg, HO, HU⟩ HΦ
  iunfold freshWalkRows at HU
  icases HU with ⟨%γf, %g, %γo, %i0, %r, %γc, %ρ, %γA, %gBoot, %bk0, %cil, %d, %D, %gic, %gout, %Hk,
    -, -, -, -, HC, -⟩
  iunfold bkCloseBG at HC
  icases HC with ⟨%bk, %P, %W, %Pk, %Pr, %be, %t, #Hbk, %Hbe, #HB, #HSC, Hopen⟩
  wp_apply (bootstrappedBackend.wp_CloseG (openingGate 2 g.γb γA) bkl bk d.γB P W Pk Pr be t) $$ [Hopen]
  · iframe Hopen; iframe #; ipureintro; exact Hbe
  iapply HΦ
  iexact HO

end Perennial.EtcdGrove.etcd_dist.Skel
