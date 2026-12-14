/- Lean-first (no Rocq counterpart).

**W06 `hBootOpen` at real `Pr := srvPr` and existential `Hk` (`dataR.bootstrapBackend.specPr`, `X04.restart_backend_Pr`)**
(I-B, I-L, I-S, I-W, I-F; 2026-12-13; codex-1 #92 7683494940, 7682413327).

Linking tier:
* Replaces the unprovable `bornRestartBootOpenLaw` (`Pr = True, Hk = True`, arbitrary `Lk`) with the real
  restart opener certificate contract `openCertBR` + `bootLinkCert Lk (readNamesAt γ ρo) k0`:
  - `dataR.bootstrapBackend_holdsB_Pr`: proves `dataR.bootstrapBackend.specPr` over `bootstrapBackend.specVse`,
    `existHalfIff.law`, `openCertBR c L`, and `BornRestartRecDataPr`, seeding `Pr := srvPr (readNamesAt γ ρo) k0 γA.ph.ls`
    on both the kept arm (`D0`, via `openCertBR_bootOpenLawR`) and the recovery arm (`Dj`, via
    `openCertBR_bootOpenLawRF_fam`), and keeping the hook certificate `Hk` existential throughout `runHBAt` and
    `bootBackendNewIn`.
  - `bootLinkCert_writer_readNamesAt`: confirms `writerLink (srvLink γ lw) (readNamesAt γ ρo) k0 γl`
    satisfies `LkP` directly from `WriterHooks.bootLinkCert_writer`.
  - `X04.restart_backend_Pr`: instantiates `dataR.bootstrapBackend_holdsB_Pr` at the member
    (`member c d bl i (pinInputs a)`, `seamWI`, `seamDM`, `γ := { c.γ with reg := r }`, `k0 := c.γ.boot.length`,
    `rd := true`), over `X04.w06_vse`, `openCertBR (memberDataNU c d bl i) L`, and `BornRestartRecDataPr`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartBackendLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertRestart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHooks

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD dataBkPath SDK)

/-- Restart read names at the generation's raft names `γ` (empty prefix, `ai0 = 0`, `ρo`'s KV names). -/
abbrev readNamesAt [GooseExts] (γ : SrvRaft) (ρo : ReqNames) : ReadNames :=
  { ρo.rd with raft := ⟨γ, [], W64 0⟩ }

section linkCheck
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. The restart server's combined link `writerLink (srvLink γ lw) (readNamesAt γ ρo) k0 γl`
directly satisfies `dataR.bootstrapBackend.specPr`'s `LkP` (`bootLinkCert`), identically to fresh boot. -/
theorem bootLinkCert_writer_readNamesAt (γ : SrvRaft) (ρo : ReqNames) (k0 : Nat) (lw γl : GName) :
    srvRaftLogInv (GF := GF) ⟨γ, [], W64 0⟩ ⊢
      bootLinkCert (writerLink (srvLink γ lw) (readNamesAt γ ρo) k0 γl) (readNamesAt γ ρo) k0 :=
  bootLinkCert_writer (srvLink γ lw) (readNamesAt γ ρo) k0 γl

end linkCheck

section holdsBPr
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-L, I-S, I-W, I-F. `dataR.bootstrapBackend.specPr` at the born data store (`restartDMB`),
proved over `bootstrapBackend.specVse`, `existHalfIff.law`, `openCertBR c L`, and `BornRestartRecDataPr`
(at real `Pr := srvPr (readNamesAt γ ρo) k0 γA.ph.ls`, `LkP := bootLinkCert Lk (readNamesAt γ ρo) k0`,
and existential `Hk`). -/
theorem dataR.bootstrapBackend_holdsB_Pr
    (R : ImgR GF) (W : RestartWI GF) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop)
    (WLb : GooseLocalGS GF → GName → Nat → IProp GF)
    [∀ L γf j, Timeless (WLb L γf j)]
    (γ0 γ : SrvRaft) (k0 : Nat) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (rd : Bool)
    (hdd : c.dd = cfg.DataDir') (hwne : cfg.DedicatedWALDir' ≠ [])
    (hγreg : { γ with reg := c.γ.reg } = c.γ)
    (hSD : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γd γf j, R.SD (atCtxD L) γd γf j = SDK (bkImage.srvSnapSd c.γsd γf) j)
    (hWLb : ∀ γf j, R.WLb (atCtxD L) γf j = WLb L γf j)
    (hImgOn : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ∀ j D, img L j D ⊢ srvImageOn c.γ j D)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (hso : storage.snapOpensOk)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ThreadBoundLe GF (2 ^ 29))
    (hR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ReceiptBoundLe GF (2 ^ 60))
    (hSpecVse : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γw γd γf,
        EtcdGrove.bootstrapBackend.specVse (GF := GF) cfg
          iprop(W.sdAt γw γd γf ∗ R.CodeW (atCtxD L) γw γf)
          (R.CodeW (atCtxD L) γw γf)
          iprop(False)
          (fun s => iprop(□ (W.newestR γw s ∨ W.tornR γw)))
          (fun j => iprop(SDK (bkImage.srvSnapSd c.γsd γf) (uint.nat j) ∨ snapSaved c.γsd j))
          (fun b => iprop(⌜b = true⌝)) rd)
    (hEx : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      EtcdGrove.bootstrapBackend.existHalfIff.law (GF := GF))
    (hOpenCert : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ⊢ openCertBR c L)
    (hRec : ∀ γd γf, BornRestartRecDataPr c img eqD L cfg γd γf (WLb L γf)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
      dataStoreB c img eqD L g γd γf (WLb L γf) ∗ □ bootClosed g.γb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ snapHB c L g ss)
    dataR.bootstrapBackend.specPr R W (restartDMB c img eqD WLb γ0 L) cfg γ S rd
      (fun ρo γA => srvPr (readNamesAt γ ρo) k0 γA.ph.ls)
      (fun ρo Lk => bootLinkCert Lk (readNamesAt γ ρo) k0) := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  haveI := hT
  haveI := hR
  have hγcl : c.γ.cl = γ.cl := by rw [← hγreg]
  have hγboot : c.γ.boot = γ.boot := by rw [← hγreg]
  have hγmt : c.γ.mt = γ.mt := by rw [← hγreg]
  dsimp only
  intro ρo N γw γd γf Lk Ir hwb
  iintro %Φ ⟨#Hpkg, #Hz, %hcfg, Hfg, #Hvoff, #Htp, %hPin, #Hsrl, #Hkv, Hlc, HS, Hcw, HsdAt, HLB, #HLc, #HIr⟩ HΦ
  -- (I-L; D67 lead 17) Same `reg := c.γ.reg` normalization as `DataBornBackend.lean`:
  -- `srvRaftLogInv`, `kvInv`, `bootLinkCert`, and `srvPr` do not read `reg`.
  let γr : ReadNames := readNamesAt γ ρo
  let γr' : ReadNames := { γr with raft := { γr.raft with raft := { γr.raft.raft with reg := c.γ.reg } } }
  have hraft' : γr'.raft.raft = c.γ := hγreg
  have eHlog : srvRaftLogInv (GF := GF) γr.raft ⊢ srvRaftLogInv (GF := GF) γr'.raft := BIBase.Entails.rfl
  ihave #Hsrl' := eHlog $$ Hsrl
  have eHkv : kvInv (GF := GF) γr.raft γr.kv ⊢ kvInv (GF := GF) γr'.raft γr'.kv := BIBase.Entails.rfl
  ihave #Hkv' := eHkv $$ Hkv
  have eHlk : bootLinkCert (GF := GF) Lk γr k0 ⊢ bootLinkCert (GF := GF) Lk γr' k0 := BIBase.Entails.rfl
  ihave #HLc' := eHlk $$ HLc
  have hlim : 0 < sint.Z (storage.openLimit cfg) ∧ sint.Z (storage.openLimit cfg) ≤ 2 ^ 57 :=
    ⟨hcfg.2.1, hcfg.2.2.1⟩
  have hfacts : γr'.raft.raft = c.γ ∧ γr'.raft.pre = [] ∧ γr'.raft.ai0 = W64 0 ∧ γr'.kv.c0 = W64 0 ∧
      γr'.kv.ch0 = apply.alarmChain true false false ∧ γr'.kv.log0 = [[], []] ∧ γr'.kv.lt.mt = c.γ.mt :=
    ⟨hraft', rfl, rfl, hPin.1, hPin.2.1, hPin.2.2.1, hPin.2.2.2.trans hγmt.symm⟩
  icases HS with ⟨%g, %ss, #Hs, #HclB, Hv, ⟨%pv, Hpc⟩, Hsnap⟩
  obtain ⟨r, odb⟩ := pv
  iunfold snapHB at Hsnap
  icases Hsnap with ⟨%R0, %q, #HpR, Hq, -⟩
  ihave #Hs' := Hs
  iunfold dataStoreB at Hs'
  icases Hs' with ⟨-, ⟨%hg, %hfs, %hfit⟩, #Hh, -⟩
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, -⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, #Hab, -, %R', %M0, #HpR', -, #Hsi, -⟩
  ihave %eR := dataPin_agreeB g.γR R' R0 $$ HpR' HpR
  subst R'
  obtain ⟨cf, hcf⟩ := hfs
  haveI hneF : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne
    rw [hS] at h1
    exact h1
  have hlen : cfg.DataDir'.length < 2 ^ 60 := by rw [← hdd]; have := hfit.1; omega
  have hnf : cfg.UnsafeNoFsync' = false := hcfg.2.2.2.2.2.2.1
  icases (lc_split (n := 3) (m := 3)).1 $$ Hlc with ⟨HlcO, HlcR⟩
  icases (lc_split (n := 1) (m := 2)).1 $$ HlcR with ⟨Hlc1, HlcR2⟩
  icases (lc_split (n := 1) (m := 1)).1 $$ HlcR2 with ⟨Hlc2, Hlc3⟩
  -- Entry: open `dataStoreB` at `rest none none` with `bootClosed`, get `D0`, `dbCertS`, `optLb`
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod bornRestartEntry c img eqD L g γd γf (WLb L γf) R0 q r odb
    $$ Hnc Hs HclB Hv Hpc HpR Hq with ⟨Hnc, %js, %hs, %D0, ⟨%hfile, %hname, %hodb⟩, Hpc, #Hcert0, #HprovLb, #HpS, Hdbc, Hcp, Hv⟩
  subst hodb
  imod dbCertS_restartImgFacts c.γ γ ρo hγcl hγboot hγmt hPin r D0 $$ Hsrl Hkv Hcert0
    with ⟨#Hdb0, %A0, %u0, %hImg0, #HLb0, #Hmv0, #Hpair0, #Hconf0⟩
  obtain ⟨hD0ne, hm0, hLen0, hRest0, hSt0, hClm0, hAtP0, hAtV0, hCvl0, hCio0, hPurl0⟩ := hImg0
  imod token_alloc (GF := GF) with ⟨%γo, Ho⟩
  imod mono_nat_own_alloc (GF := GF) (uint.nat (metaIdx D0)) with ⟨%γc, Hcap, -⟩
  let Out : Data → IProp GF := fun D => monoNatLbOwn γc (uint.nat (metaIdx D))
  imod saved_pred_alloc (GF := GF) (fun x : Data × Data => kbStageIC c g.γb x.1 x.2)
    DFrac.discard DFrac.valid_discard with ⟨%gic, #Hgic⟩
  imod saved_pred_alloc (GF := GF) Out DFrac.discard DFrac.valid_discard with ⟨%gout, #Hgout⟩
  imodintro
  iframe Hnc
  let md0 := openSeedMd c γc g.γb r (kbStageIC c g.γb) Out gic gout γo
  let A := iprop(ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0)) ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0))
  let Qc0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
    iprop(A ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js))
  let QcS : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
    iprop(A ∗ onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js))
  let Qs : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
    iprop(A ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js))
  have hnd : ∀ J, hs.cur !! go!"db" ≠ some (.dir J) := by
    intro J hJ
    rcases hfile with h | ⟨i, h⟩ <;> rw [h] at hJ <;> cases hJ
  isimp only [hdd] at HpS Hcp
  ihave HFx := existHalfPre_ofU cfg R0 js q hs (by rw [← hdd]; exact hfit) hnd $$ [Hcp Hdbc]
  · iframe Hos Hsi HpS Hcp Hdbc
  let Qtriv : DA → Unit → IProp GF := fun _ _ => iprop(False)
  have hQu : ∀ _ : Option (Nat × Nat × Ino) × Ino,
      ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0)) ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗ ((∃ d, Qtriv d ()) ∨ ⌜true = true ∧ (some D0 : Option Data) ≠ none⌝) ⊢ A := by
    intro _
    iintro ⟨Hv, Hp, -⟩
    dsimp only [A]; iframe Hv Hp
  -- First open (`newFileM` over `bornOpenGlue_holds` at `isRestart = true` + `dataOpen0KC`)
  ihave HnewF : iprop(bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs -∗
      £ 1 -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
      newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D0 (fun _ => A) Qc0 P W Pk md0) $$ [Hv Hpc Ho HlcO Hcap]
  · iintro Hpre HlcO1
    ihave Hupd := bornOpenGlue_holds cfg c img eqD L g γd γf (WLb L γf) js hs r (some D0) D0 γo γc Out
      gic gout true Qtriv (Or.inl rfl) (fun _ => A) hQu $$ [Hv Hpc Ho HlcO HlcO1 Hcap]
    · iframe Hs Hv Hpc Ho Hcap
      isplitl [HlcO HlcO1]
      · iapply (lc_split (n := 3) (m := 1)).2; iframe HlcO HlcO1
      isplitr
      · iintro !> %hn; cases hn
      iright; isplitr; · ipureintro; exact ⟨rfl, by simp⟩
      iintro !>; iexact HclB
    ihave Hn0 := existHalfPre_openU cfg js hs (fun _ => iprop(True)) hfile $$ [Hpre]
    · isplitl [Hpre]; · iexact Hpre
      imodintro; itrivial
    ihave #Hst := kbStageB_stepI (GF := GF) c γc g.γb r
    ihave #Hsy := kbStageB_syncCap (GF := GF) c γc g.γb r
    dsimp only [md0, openSeedMd]
    iapply dataOpen0KC cfg js hs D0 (kbStageB c γc g.γb r) (fun _ _ => inferInstance)
      (kbStageIC c g.γb) Out gic gout γo (config.snapDirOf cfg.DataDir') hnf rfl (fun _ => A)
      (fun _ => A) Qc0 (fun _ => .rfl) (fun _ => .rfl) (fun _ => iprop(True))
    iframe Hn0 Hst Hsy Hgic Hgout Hupd
  -- First open's `bootOpenLawR` at real `Pr := srvPr γr k0 γA.ph.ls` via `openCertBR_bootOpenLawR`
  ihave #HopenC := hOpenCert
  ihave #Himg0M : srvImageM (GF := GF) γr'.raft.raft (metaIdx D0) D0 $$ []
  · rw [hraft']
    iunfold dbCertS at Hcert0
    icases Hcert0 with ⟨#Hi0, -, -⟩
    iunfold srvImageM; iexact Hi0
  ihave #Hlaw0' := openCertBR_bootOpenLawR c L γc g.γb r (kbStageIC c g.γb) Out gic gout γo cfg
    γr' k0 Lk Ir (fun _ _ => iprop(True)) D0 hlim hfacts $$
    HopenC HclB Himg0M Hsrl' Hkv' [] HLc'
  · iintro !> %_ %_ %_ %_ -; imodintro; itrivial
  have eLaw0 : bootOpenLawR c.cl (bootP (storage.openLimit cfg)) md0 D0 Lk Ir
      (fun _ _ => iprop(True)) (fun γA => srvPr (GF := GF) γr' k0 γA.ph.ls) (fun _ => True) ⊢
    bootOpenLawR c.cl (bootP (storage.openLimit cfg)) md0 D0 Lk Ir
      (fun _ _ => iprop(True)) (fun γA => srvPr (GF := GF) γr k0 γA.ph.ls) (fun _ => True) :=
    BIBase.Entails.rfl
  ihave #Hlaw0 := eLaw0 $$ Hlaw0'
  ihave #Hsync := bornRestart_syncFrames cfg c γc g.γb r gic gout γo js A ⟨cf, hcf⟩
  let recD := hRec γd γf
  let Rk : IProp GF := iprop(£ 1 ∗ £ 1 ∗ £ 1)
  let PrA : ApplyNames → GMap GoString backend.BktData → IProp GF := fun γA => srvPr γr k0 γA.ph.ls
  have hS := hSpecVse γw γd γf N γ.cl D0 (metaIdx D0, metaTermOf D0) Rk Lk Ir
    (fun _ _ => iprop(True)) PrA (fun _ => True)
    (bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs)
    md0 (fun _ => A) Qc0 QcS Qs iprop(True) ((some D0 : Option Data) ≠ none)
    srvRowShare (some (1 : Qp).half)
    recD.bmJ recD.QuJ recD.QcJ recD.QrJ PrA (fun _ => True) (fun _ _ => iprop(True))
    hlen hwne hcfg hwb trivial (by unfold fracRest srvRowShare; exact Qp.half_add_half 1) bootQMono_true
    (bornExistHalf_trueR hEx cfg js hs D0 hname)
  iapply wp_ncfupd_post _ _ rfl
  wp_apply hS $$ [Hfg HFx HnewF Hcw HsdAt HLB Hlc1 Hlc2 Hlc3] as %bkl %err Hr
  · iframe Hfg HFx HnewF Hcw HsdAt HLB Hz Hvoff Htp Hsync
    isplitr; · ipureintro; exact hm0
    isplitr; · rw [← hγcl]; iexact Hlaw0
    isplitr
    · iintro !> %y Hy Hnc; imodintro; iframe Hnc Hy
    isplitr
    · iintro !> %y ⟨HA, Hn⟩ Hnc
      dsimp only [Qs]
      imodintro; iframe Hnc HA
      isimp only [onFs_some hcf] at Hn
      isimp only [onFs_some hcf]
      iunfold nameAtFQJD at Hn
      icases Hn with ⟨%R1, %d1, %b1, %dq1, %qc1, %h1, %hp1, #Hi1, #Hs1, Hp1, Hcp1, Hn1, -⟩
      iunfold nameAtFQJ
      iexists R1, d1, b1, dq1, qc1, h1
      iframe Hi1 Hs1 Hp1 Hcp1 Hn1
      ipureintro; exact hp1
    isplitr
    · icases Hpair0 with (%h0 | #Hc)
      · ileft; ipureintro; exact h0
      · iright; iintro !>; iexact Hc
    isplitl [Hlc1 Hlc2 Hlc3]; · dsimp only [Rk]; iframe Hlc1 Hlc2 Hlc3
    isplitr
    · -- Uniform recovery wand (`uint.Z (metaIdx D0) < uint.Z p.1`)
      iintro %p %i0 %γoB %P0 %W0 %Pk0 %γA0 %π0 %Hk0 ⟨%hlt, -⟩ Htk #Hpp ⟨Hlc1, Hlc2, Hlc3⟩ - #Htag Hout _ Hnc
      isimp only [storage.openOutM, md0, openSeedMd] at Hout
      icases Hout with ⟨#Hci, ⟨%oc, ⟨Hv, Hpc⟩, Hname⟩, -⟩
      ihave #Hrun : runHBAt c L γf g.γb (γo, i0, r, γc) γoB $$ []
      · iunfold runHBAt
        iexists P0, W0 γoB, Pk0 γoB, gic, gout, Hk0 γoB, PrA (γA0.withPh (futPhys π0 γoB))
        iExactEq Hci; rfl
      have hltN : uint.nat (metaIdx D0) < uint.nat p.1 := by
        dsimp only at hlt; have := uint_nat_eq (metaIdx D0); have := uint_nat_eq p.1; omega
      imod bornRestartTake c img eqD L g γd γf (WLb L γf) js i0 γo γc r D0 γoB
          (config.snapDirOf cfg.DataDir') htrans p.1 hltN
        $$ Hs HclB Hv Hpc Hrun [Hname] Htk Hlc1 Hlc2 Hlc3 Hnc
        with ⟨Hnc, Hname, -, -, -, %Dj, %js', %isrc, Hv, #Hip, #Hlit, #HimgJ, #HsvJ, Hheld⟩
      · iExactEq Hname; rfl
      isimp only [md0, openSeedMd, BModeF.at, BMode.tagOf] at Htag
      ihave Hbp := dataBPathQU γoB.db (config.backendPathOf cfg.DataDir') i0 js $$ [Hname]
      · iframe Htag; iExactEq Hname; rfl
      ihave #HonJ := hImgOn p.1 Dj $$ HimgJ
      icases srvImageOn_meta_ci c.γ p.1 Dj $$ HonJ with ⟨%hmJ, #HciJ⟩
      have hmiJ : metaIdx Dj = p.1 := metaIdx_of_metaIs hmJ
      ihave #HimgJM : srvImageM (GF := GF) γr'.raft.raft (metaIdx Dj) Dj $$ []
      · rw [hraft', hmiJ]; iunfold srvImageM; iexact HonJ
      imod recD.hRec g js i0 js' isrc γo γc r D0 Dj p.1 γoB Lk Ir PrA hltN
        $$ Hs HclB Hv Hrun Hbp Hip Hlit HimgJ HsvJ [] Hnc with ⟨Hnc, #HlawJ, HbkRec⟩
      · iintro %γc' %r' %IC' %Out' %gic' %gout' %γt'
        ihave #Hrf := openCertBR_bootOpenLawRF_fam c L g.γb r' γc' IC' Out' gic' gout' γt' cfg
          γr' k0 Lk Ir (fun _ _ => iprop(True)) Dj hlim hfacts $$
          HopenC HclB HimgJM Hsrl' Hkv' [] HLc'
        · iintro !> %_ %_ %_ %_ -; imodintro; itrivial
        have eRf : bootOpenLawRF c.cl (bootP (storage.openLimit cfg))
            (fun is => openSeedMd c (γc' is) g.γb r' (IC' is) (Out' is) (gic' is) (gout' is) (γt' is))
            Dj Lk Ir (fun _ _ => iprop(True)) (fun γA => srvPr (GF := GF) γr' k0 γA.ph.ls) (fun _ => True) ⊢
          bootOpenLawRF c.cl (bootP (storage.openLimit cfg))
            (fun is => openSeedMd c (γc' is) g.γb r' (IC' is) (Out' is) (gic' is) (gout' is) (γt' is))
            Dj Lk Ir (fun _ _ => iprop(True)) PrA (fun _ => True) :=
          BIBase.Entails.rfl
        iapply eRf $$ Hrf
      isimp only [hdd] at Hheld
      imodintro
      iframe Hnc Hpp
      iexists Dj, (1 : Qp).half, some (1 : Qp).half, js', (fun i' => iprop(⌜i' = isrc⌝))
      dsimp only [md0, openSeedMd, BModeF.at, BMode.tagOf]
      iframe Hheld HbkRec
      isplitr
      · ipureintro; exact ⟨by unfold fracRest; exact Qp.half_add_half 1, hso⟩
      isplitr; · ipureintro; exact hmJ
      isplitr; · rw [← hγcl]; iexact HciJ
      isplitr; · rw [← hγcl]; iexact HlawJ
      isplitr; · iexact HIr
      iintro %_; itrivial
    isplitr; · iexact HIr
    iintro %_; itrivial
  -- Postcondition
  icases Hr with (%herr | ⟨%herr, Hcw, (⟨Hfalse, -⟩ | ⟨%p, #Hpp, %bk, %γA, %cil, %d, %Dn, Hbk, %hpp, ⟨%co, Hsn⟩, Hwb, Hbranch⟩)⟩)
  · iintro Hnc; imodintro; iframe Hnc; iapply HΦ; ileft; ipureintro; exact herr
  · iintro Hnc; iexfalso; iexact Hfalse
  obtain ⟨hbeF, hbeT, hbd⟩ := hpp
  have hbeTrue : bk.beExist' = true := by
    cases h : bk.beExist' with
    | false => exact absurd (hbeF h) hD0ne
    | true => rfl
  let so : Option SnapC := some ⟨none, some ⟨co, some p.1, some p.2, []⟩, []⟩
  have hpair_so : snapPairOf (so.map SnapC.model) = p := by
    simp [so, snapPairOf, SnapC.model, SnapMetaC.model]
  have hshape_so : recoveredSnapShape so := ⟨co, by simp [so, snapPairOf, SnapC.model, SnapMetaC.model]⟩
  ihave HsnapOpt : snapOptCC bk.snapshot' (DFrac.own 1) so $$ [Hsn]
  · iunfold snapOptCC; iexact Hsn
  icases Hbranch with (⟨⟨%hle, %hDn, %hγm0⟩, ⟨Hlc1, -, -⟩, -, %i0, %Hk0, -, Hrows, Hnew⟩ |
                       ⟨⟨%hlt, %hγm0⟩, -, -, %Hk1, %is, %i1, -, Hrows, Hnew⟩)
  · -- Kept arm (`uint.Z p.1 ≤ uint.Z (metaIdx D0)`, `Dn = D0`)
    subst Dn
    iintro Hnc
    iunfold bootBackendRowsRX at Hrows
    icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, #Hrt0, H12, H13, H14, H15, H16, Hpath, H18⟩
    isimp only [hbeTrue, cond, storage.openOutM, md0, openSeedMd] at Hpath
    icases Hpath with ⟨#Hci, ⟨%oc, ⟨Hv, Hpc⟩, Hname⟩, -⟩
    ihave #Hrun : runHBAt c L γf g.γb (γo, i0, r, γc) d.γB $$ []
    · iunfold runHBAt
      iexists d.P, mvcc.api.mvccW d.gx, batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB)),
        gic, gout, Hk0 d.γB, PrA γA
      iExactEq Hci; rfl
    imod bornROpen_runName_closed c img eqD L g γd γf (WLb L γf) js i0 γo γc r (some D0) D0 d.γB
        (config.snapDirOf cfg.DataDir') htrans
      $$ Hs HclB Hv Hpc Hrun Hlc1 [Hname] Hnc with ⟨Hnc, Hname, #Hfl, #Hdir, -, Hv⟩
    · iright; isplitr; · ipureintro; simp
      iExactEq Hname; rfl
    isimp only [md0, openSeedMd, BModeF.at, BMode.tagOf] at Hnew
    iunfold bootBackendNewInM at Hnew
    icases Hnew with ⟨Hnk, Hck⟩
    iunfold backend.newPostKMIn at Hnk
    icases Hnk with ⟨Hnk1, #Hsc, Hnk3⟩
    ihave #Htag : tagIno d.γB.db (some i0) $$ []
    · iapply isStopChansM_tagInoR d.γB d.P _ _ d.be (some i0) (PrA γA) $$ Hsc
    ihave Hbp := dataBPathQU d.γB.db (config.backendPathOf cfg.DataDir') i0 js $$ [Hname]
    · iframe Htag; iExactEq Hname; rfl
    ihave HnewIn := bootBackendNewIn_of_newPostKMIn γ.cl N γA d D0 (some i0) Ir (Pr := PrA γA) (Hk := Hk0 d.γB)
      $$ [Hnk1 Hnk3 Hck]
    · iframe Hck; iunfold backend.newPostKMIn; iframe Hnk1 Hsc Hnk3
    imodintro
    iframe Hnc
    iapply HΦ
    iright
    isplitr; · ipureintro; exact herr
    iframe Hcw
    iexists bk, γA, cil, d, D0, i0, r, so, A0, u0, Hk0 d.γB
    iframe Hbk HsnapOpt Hwb HnewIn Hdb0 Hrt0 HLb0 Hmv0 Hpair0 Hconf0
    isplitr
    · ipureintro; exact ⟨hbeTrue, hbd, by rw [hγm0]⟩
    isplitr; · ipureintro; exact hshape_so
    isplitr; · rw [hpair_so]; iexact Hpp
    isplitr
    · ipureintro; rw [hpair_so]; have := uint_nat_eq p.1; have := uint_nat_eq (metaIdx D0); omega
    isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 Hbp H18]
    · iunfold bootBackendRowsRX
      iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 Hrt0 H12 H13 H14 H15 H16 H18
      iexists js; iexact Hbp
    isplitr
    · iintro !> %j %hrj
      isimp only [hrj] at HprovLb
      rw [hWLb]
      ileft
      iapply optLb_some (WLb L γf) j $$ HprovLb
    isplitr
    · rw [hSD]
      iintro !>
      iunfold Robust.SDK
      iright; iexists metaIdx D0
      isplitr; · ipureintro; rfl
      iintro !>; iunfold bkImage.srvSnapSd; iright; iexact Hfl
    isplitr
    · ipureintro; exact ⟨hLen0, hRest0, hSt0, hClm0, hAtP0, hAtV0, hCvl0, hCio0, hPurl0⟩
    simp only [restartDMB]
    iframe Hfl Hdir
    iunfold bornRunCode
    iexists g, uint.nat (metaIdx D0), (γo, i0, r, γc)
    isimp only [runWriterB]
    iframe Hs Hv Hrun
    ipureintro; first | exact ⟨hg, rfl, Nat.le_refl _⟩ | simp [hg]
  · -- Recovery arm (`uint.Z (metaIdx D0) < uint.Z p.1`, `Dn = Dj`)
    iintro Hnc
    iunfold bootBackendRowsRX at Hrows
    icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, #Hrt0, H12, H13, H14, H15, H16, Hpath, H18⟩
    imod recD.hPost p.1 Dn is i1 d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) (fun _ => PrA γA) (fun _ => Hk1 d.γB)
      $$ Hpath Hnc
      with ⟨Hnc, %htag1, Hbp, #Hcert1, #Hwl1, Hrc1, #Hfl1, #Hdir1⟩
    imod dbCertS_restartImgFacts c.γ γ ρo hγcl hγboot hγmt hPin (some (uint.nat p.1)) Dn
      $$ Hsrl Hkv Hcert1 with ⟨#Hdb1, %A1, %u1, %hImg1, #HLb1, #Hmv1, #Hpair1, #Hconf1⟩
    obtain ⟨-, hm1, hLen1, hRest1, hSt1, hClm1, hAtP1, hAtV1, hCvl1, hCio1, hPurl1⟩ := hImg1
    have hidx1 : metaIdx Dn = p.1 := metaIdx_of_metaIs (by rw [← hγm0]; exact hbd.1)
    isimp only [htag1] at Hnew
    iunfold bootBackendNewInM at Hnew
    icases Hnew with ⟨Hnk, Hck⟩
    ihave HnewIn := bootBackendNewIn_of_newPostKMIn γ.cl N γA d Dn (some i1) Ir (Pr := PrA γA) (Hk := Hk1 d.γB)
      $$ [Hnk Hck]
    · iframe Hnk Hck
    imodintro
    iframe Hnc
    iapply HΦ
    iright
    isplitr; · ipureintro; exact herr
    iframe Hcw
    iexists bk, γA, cil, d, Dn, i1, some (uint.nat p.1), so, A1, u1, Hk1 d.γB
    iframe Hbk HsnapOpt Hwb HnewIn Hdb1 Hrt0 HLb1 Hmv1 Hpair1 Hconf1
    isplitr
    · ipureintro; exact ⟨hbeTrue, hbd, by rw [hγm0, hidx1]⟩
    isplitr; · ipureintro; exact hshape_so
    isplitr; · rw [hpair_so]; iexact Hpp
    isplitr
    · ipureintro; rw [hpair_so, hidx1]; exact Nat.le_refl _
    isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 Hbp H18]
    · iunfold bootBackendRowsRX
      iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 Hrt0 H12 H13 H14 H15 H16 Hbp H18
    isplitr
    · iintro !> %j %hrj
      cases hrj
      rw [hWLb]; ileft; iexact Hwl1
    isplitr
    · rw [hSD]
      iintro !>
      iunfold Robust.SDK
      iright; iexists metaIdx Dn
      isplitr; · ipureintro; rfl
      iintro !>; iunfold bkImage.srvSnapSd; iright; iexact Hfl1
    isplitr
    · ipureintro; exact ⟨hLen1, hRest1, hSt1, hClm1, hAtP1, hAtV1, hCvl1, hCio1, hPurl1⟩
    simp only [restartDMB]
    iframe Hrc1 Hfl1 Hdir1

end holdsBPr

/-! ### Member-level linking (`X04.restart_backend_Pr`) -/

section memberPr
open Iris.ProgramLogic Robustness Net etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- I-B, I-L, I-S, I-W, I-F. **W06 `hBootOpen` at the member (`specPr`, real `srvPr`, existential `Hk`)**:
replaces `bornRestartBootOpenLaw` (`Pr = True, Hk = True`) with `openCertBR (memberDataNU c d bl i) L`
and `bootLinkCert Lk (readNamesAt { c.γ with reg := r } ρo) c.γ.boot.length` (matching fresh boot's `k0`). -/
theorem restart_backend_Pr (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (r : GName)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (hso : storage.snapOpensOk)
    (hOpenCert : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ⊢ openCertBR (memberDataNU c d bl i) L)
    (hRec : ∀ γd γf, BornRestartRecDataPr (memberDataNU c d bl i) (image c d bl) sameImage L cfg γd γf
      ((pinInputs a).lb L γf)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let R := member c d bl i (pinInputs a)
    let C := memberDataNU c d bl i
    let γ := { c.γ with reg := r }
    let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
      dataStoreB C (image c d bl) sameImage L g γd γf ((pinInputs a).lb L γf) ∗ □ bootClosed g.γb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ snapHB C L g ss)
    dataR.bootstrapBackend.specPr R (seamWI c d bl i L cfg) (seamDM c d bl i L) cfg γ S true
      (fun ρo γA => srvPr (readNamesAt γ ρo) c.γ.boot.length γA.ph.ls)
      (fun ρo Lk => bootLinkCert Lk (readNamesAt γ ρo) c.γ.boot.length) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hT : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [ht]; unfold etcdThreads; omega⟩
  have hR : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hb; omega⟩
  have hdd : (memberDataNU c d bl i).dd = cfg.DataDir' := hc.1.symm
  have hwne : cfg.DedicatedWALDir' ≠ [] := by rw [hc.2]; unfold srvWalDirOf; simp
  haveI : ∀ L' γf j, Timeless ((pinInputs a).lb L' γf j) := fun L' γf => restartLb_timeless a L' γf
  have hSpecVse : ∀ γw γd γf,
      EtcdGrove.bootstrapBackend.specVse (GF := etcdDistGF) cfg
        iprop((seamWI c d bl i L cfg).sdAt γw γd γf ∗ (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
        ((member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
        iprop(False)
        (fun s => iprop(□ ((seamWI c d bl i L cfg).newestR γw s ∨ (seamWI c d bl i L cfg).tornR γw)))
        (fun j => iprop(SDK (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) (uint.nat j) ∨
          snapSaved (memberDataNU c d bl i).γsd j))
        (fun b => iprop(⌜b = true⌝)) true := fun γw γd γf =>
    wp_bootstrapBackendVse cfg
      iprop((seamWI c d bl i L cfg).sdAt γw γd γf ∗ (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
      ((member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
      iprop(False)
      (fun s => iprop(□ ((seamWI c d bl i L cfg).newestR γw s ∨ (seamWI c d bl i L cfg).tornR γw)))
      (w06Tk c d bl i L γf)
      (fun b => iprop(⌜b = true⌝))
      (w06_vse c d bl i (pinInputs a) L cfg hc γw γd γf)
  exact dataR.bootstrapBackend_holdsB_Pr (member c d bl i (pinInputs a)) (seamWI c d bl i L cfg)
    (memberDataNU c d bl i) (image c d bl) sameImage (pinInputs a).lb c.γ { c.γ with reg := r }
    c.γ.boot.length L cfg true hdd hwne rfl (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => .rfl)
    (fun _ _ _ h1 h2 => h1.trans h2) hso hT hR hSpecVse (fresh_exist_half L) hOpenCert hRec

end X04
end memberPr

end Skel
end etcd_dist
end EtcdGrove
end Perennial
