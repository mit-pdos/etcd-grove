/- Lean-first (no Rocq counterpart).

**W06 `hBootOpen` + concrete recovery arm `hRec` at real `Pr := srvPr`, existential `Hk`, `wal-floor` `floorNz`,
and `W*` provenance (`dataR.bootstrapBackend_holdsB_Pr`, `X04.restart_backend_Pr`)**
(I-B, I-L, I-S, I-W, I-F; 2026-12-13; codex-1 #92 7683494940, 7684039506).

Linking tier:
* **Discharges `hRec` completely (`BornRestartRecDataPr` eliminated):**
  - Pre-allocates replacement ghost names `(γo', γc', gic', gout')` after `bornRestartEntry` (once `g : DataGB` and
    `js : Ino` are unpacked, before `wp_apply hS`), carrying `Kp := token γo' ∗ monoNatAuthOwn γc' 1 0 ∗ £ 1` so
    `bmJ`, `QuJ`, `QcJ`, `QrJ` are concrete over `openSeedMd` with `((bmJ p.1 Dn is).at i1).tagOf = some i1` (`rfl`).
  - Uses `openCertBR_bootOpenLawR` for `D0` and `openCertBR_bootOpenLawRF` for `bmJ p.1 Dj`, both at real
    `Pr := srvPr (readNamesAt γ ρo) k0 γA.ph.ls` and `HkOk := fun _ => True`.
  - Runs `bornRestartTake` → `srvImageOn_dbLive` / `srvImageOn_confRowW` / `bornInstall_certificate` →
    `bornRestartRec_bundle` (with `wal-floor`'s `floorNz γf` extracted from `CodeW`) → concrete `openOutM`
    postcondition (`runHBAt` at real `Pr := srvPr` and existential `Hk := Hk1 d.γB`).
  - Carries the full `W*` provenance (`W.newestR γw p ∨ W.tornR γw -∗ WLb L γf (uint.nat p.1)`) from `CodeW`
    before `VSE` and discharges both kept and recovery provenance arms via `hWLb : WLb ⊢ R.WLb ∨ ImgR.NRB R`
    (no hardcoded `ileft`).
* `bootLinkCert_writer_readNamesAt`: confirms `writerLink (srvLink γ lw) (readNamesAt γ ρo) k0 γl`
  satisfies `LkP` directly from `WriterHooks.bootLinkCert_writer`.
* `X04.restart_backend_Pr`: instantiates `dataR.bootstrapBackend_holdsB_Pr` at `memberWstar` (`member` with
  `NR := monoNatLbOwn (c.tornF id) 1`, matching WAL lead 90's `W*` switch), discharging `hRec`, `hFloorNz`
  (directly from `r27`'s `codeW`), `hMem`, `hTorn` (`codeW_tornNR`), `hWlbMono`, `hWLb`, `hMetaRT0`, and
  `bornRestartBootOpenLaw`, leaving only `hso`, `hOpenCert : ⊢ openCertBR`, and WAL lead 90's `codeW_newest_walLbF`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartBackendLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertRestart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHooks

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2800000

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
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-L, I-S, I-W, I-F. `dataR.bootstrapBackend.specPr` at the born data store (`restartDMB`),
completely discharging `hRec` (`bornRestartRec_bundle` with `wal-floor`'s `floorNz γf`), at real
`Pr := srvPr (readNamesAt γ ρo) k0 γA.ph.ls`, `LkP := bootLinkCert`, existential `Hk`, and general
`W*` provenance (`hWLb : WLb ⊢ R.WLb ∨ ImgR.NRB R`). -/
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
    (hWLb : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γf j, WLb L γf j ⊢ R.WLb (atCtxD L) γf j ∨ ImgR.NRB R (atCtxD L) γf)
    (hWlbMono : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γf a b, a ≤ b → (WLb L γf b ⊢ WLb L γf a))
    (hImgEq : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; img L = srvImageM c.γ)
    (hMem : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γw γd, memberReceipt R (atCtxD L) γw γd ⊢ bornMember c L γd)
    (hWlbPost : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γw γf, R.CodeW (atCtxD L) γw γf ⊢ R.CodeW (atCtxD L) γw γf ∗
        □ (∀ p : w64 × w64, (W.newestR γw p ∨ W.tornR γw) -∗ WLb L γf (uint.nat p.1)))
    (hFloorNz : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γw γf, R.CodeW (atCtxD L) γw γf ⊢ R.CodeW (atCtxD L) γw γf ∗ floorNz γf)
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
    (hOpenCert : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ⊢ openCertBR c L) :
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
  iintro %Φ ⟨#Hpkg, #Hz, %hcfg, Hfg, #Hvoff, #Htp, %hPin, #Hsrl, #Hkv, Hlc, HS, Hcw, HsdAt, Hrcpt, HLB, #HLc, #HIr⟩ HΦ
  -- (I-L; D67 lead 17) Same `reg := c.γ.reg` normalization as `DataBornBackend.lean`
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
  -- Extract persistent `bornMember`, `W*` provenance split, and `floorNz` before `VSE` consumes `CodeW`
  ihave #Hmem : bornMember c L γd $$ [Hrcpt]
  · iapply hMem γw γd $$ Hrcpt
  icases hWlbPost γw γf $$ Hcw with ⟨Hcw, #HwlPost⟩
  icases hFloorNz γw γf $$ Hcw with ⟨Hcw, #Hfz⟩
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
  -- Split the 7 credits: 3 for first open, 3 for `bornRestartTake`, 1 for `Kp` (`bornOpen_runPin`)
  icases (lc_split (n := 3) (m := 4)).1 $$ Hlc with ⟨HlcO, HlcR⟩
  icases (lc_split (n := 1) (m := 3)).1 $$ HlcR with ⟨Hlc1, HlcR2⟩
  icases (lc_split (n := 1) (m := 2)).1 $$ HlcR2 with ⟨Hlc2, HlcR3⟩
  icases (lc_split (n := 1) (m := 1)).1 $$ HlcR3 with ⟨Hlc3, Hlc4⟩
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
  -- Pre-allocate replacement backend ghost names for the recovery arm (once `g` and `js` are known)
  imod token_alloc (GF := GF) with ⟨%γo', Ho'⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γc', Hcap', -⟩
  let Out' : Data → IProp GF := fun D => monoNatLbOwn γc' (uint.nat (metaIdx D))
  imod saved_pred_alloc (GF := GF) (fun x : Data × Data => kbStageIC c g.γb x.1 x.2)
    DFrac.discard DFrac.valid_discard with ⟨%gic', #Hgic'⟩
  imod saved_pred_alloc (GF := GF) Out' DFrac.discard DFrac.valid_discard with ⟨%gout', #Hgout'⟩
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
  let PrA : ApplyNames → GMap GoString backend.BktData → IProp GF := fun γA => srvPr γr k0 γA.ph.ls
  have eLaw0 : bootOpenLawR c.cl (bootP (storage.openLimit cfg)) md0 D0 Lk Ir
      (fun _ _ => iprop(True)) (fun γA => srvPr (GF := GF) γr' k0 γA.ph.ls) (fun _ => True) ⊢
    bootOpenLawR c.cl (bootP (storage.openLimit cfg)) md0 D0 Lk Ir
      (fun _ _ => iprop(True)) PrA (fun _ => True) :=
    BIBase.Entails.rfl
  ihave #Hlaw0 := eLaw0 $$ Hlaw0'
  ihave #Hsync := bornRestart_syncFrames cfg c γc g.γb r gic gout γo js A ⟨cf, hcf⟩
  -- Concrete recovery mode family & frames over `openSeedMd`
  let bmJ : w64 → Data → Fs.Ino → BModeF HasLC.hasLC GF := fun j _ _ =>
    openSeedMd c γc' g.γb (some (uint.nat j)) (kbStageIC c g.γb) Out' gic' gout' γo'
  let QuJ : w64 → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun j y =>
    iprop(⌜y.1 = none⌝ ∗
      ghostVar g.γv (1 : Qp).half (BornPh.run (uint.nat j) (γo', y.2, some (uint.nat j), γc')) ∗
      monoNatLbOwn γf (uint.nat j) ∗
      onFs (iprop(∃ h : NamesH, ⌜h.cur !! go!"db" = some (.file y.2)⌝ ∗
        osNames (L := atCtxD L) js (.only [go!"db"]) (.own Qp.quarter) h)))
  let QcJ : w64 → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun j y =>
    iprop(ghostVar g.γv (1 : Qp).half (BornPh.run (uint.nat j) (γo', y.2, some (uint.nat j), γc')) ∗
      monoNatLbOwn γf (uint.nat j) ∗
      snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb L γf)) ∗
      □ WLb L γf (uint.nat j) ∗
      (∃ J' : Fs.Ino, onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare y.2 J')))
  let QrJ : w64 → Data → Fs.Ino → IProp GF := fun j _ _ =>
    iprop(∃ (i0 : Ino) (γoB : BNames) (D0' : Data),
      ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none (uint.nat (metaIdx D0)) (γo, i0, r, γc) true) ∗
      bornInstallReceipt c L γd j ∗
      runHBAt c L γf g.γb (γo, i0, r, γc) γoB ∗
      recClosedAt γoB D0')
  let Rk : IProp GF := iprop(£ 1 ∗ £ 1 ∗ £ 1)
  let Kp : IProp GF := iprop(token γo' ∗ monoNatAuthOwn γc' 1 0 ∗ £ 1)
  have hS := hSpecVse γw γd γf N γ.cl D0 (metaIdx D0, metaTermOf D0) Rk Lk Ir
    (fun _ _ => iprop(True)) PrA (fun _ => True)
    (bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs)
    md0 (fun _ => A) Qc0 QcS Qs Kp ((some D0 : Option Data) ≠ none)
    srvRowShare (some (1 : Qp).half)
    bmJ QuJ QcJ QrJ PrA (fun _ => True) (fun j D => dbCertS c.γ (some (uint.nat j)) D)
    hlen hwne hcfg hwb trivial (by unfold fracRest srvRowShare; exact Qp.half_add_half 1) bootQMono_true
    (bornExistHalf_trueR hEx cfg js hs D0 hname)
  iapply wp_ncfupd_post _ _ rfl
  wp_apply hS $$ [Hfg HFx HnewF Hcw HsdAt HLB Hlc1 Hlc2 Hlc3 Ho' Hcap' Hlc4] as %bkl %err Hr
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
    isplitl [Ho' Hcap' Hlc4]; · dsimp only [Kp]; iframe Ho' Hcap' Hlc4
    isplitr
    · icases Hpair0 with (%h0 | #Hc)
      · ileft; ipureintro; exact h0
      · iright; iintro !>; iexact Hc
    isplitl [Hlc1 Hlc2 Hlc3]; · dsimp only [Rk]; iframe Hlc1 Hlc2 Hlc3
    isplitr
    · -- Uniform recovery wand (`uint.Z (metaIdx D0) < uint.Z p.1`)
      iintro %p %i0 %γoB %P0 %W0 %Pk0 %γA0 %π0 %Hk0 ⟨%hlt, -⟩ Htk #Hpp ⟨Hlc1, Hlc2, Hlc3⟩ ⟨Ho', Hcap', Hlc4⟩ #Htag Hout Hlc5 Hnc
      isimp only [storage.openOutM, md0, openSeedMd] at Hout
      icases Hout with ⟨#Hci, ⟨%oc, ⟨Hv, Hpc⟩, Hname⟩, -⟩
      ihave #Hrun : runHBAt c L γf g.γb (γo, i0, r, γc) γoB $$ []
      · iunfold runHBAt
        iexists P0, W0 γoB, Pk0 γoB, gic, gout, Hk0 γoB, PrA (γA0.withPh (futPhys π0 γoB))
        iExactEq Hci; rfl
      have hltN : uint.nat (metaIdx D0) < uint.nat p.1 := by
        dsimp only at hlt; have := uint_nat_eq (metaIdx D0); have := uint_nat_eq p.1; omega
      have hp_ne : p.1 ≠ W64 0 := by intro h0; rw [h0] at hltN; simp at hltN
      imod bornRestartTake c img eqD L g γd γf (WLb L γf) js i0 γo γc r D0 γoB
          (config.snapDirOf cfg.DataDir') htrans p.1 hltN
        $$ Hs HclB Hv Hpc Hrun [Hname] Htk Hlc1 Hlc2 Hlc3 Hnc
        with ⟨Hnc, Hname, -, #HdirJ, -, %Dj, %js', %isrc, Hv, #Hip, #Hlit, #HimgJ, #HsvJ, Hheld⟩
      · iExactEq Hname; rfl
      isimp only [md0, openSeedMd, BModeF.at, BMode.tagOf] at Htag
      ihave Hbp := dataBPathQU γoB.db (config.backendPathOf cfg.DataDir') i0 js $$ [Hname]
      · iframe Htag; iExactEq Hname; rfl
      ihave #HsrvJ : srvImageM c.γ p.1 Dj $$ []
      · rw [← hImgEq]; iexact HimgJ
      ihave #HonJ : srvImageOn c.γ p.1 Dj $$ []
      · iunfold srvImageM at HsrvJ; iexact HsrvJ
      icases srvImageOn_meta_ci c.γ p.1 Dj $$ HonJ with ⟨%hmJ, #HciJ⟩
      ihave %hliveJ := srvImageOn_dbLive c.γ p.1 Dj hp_ne $$ HonJ
      ihave #HonJγ : srvImageOn γ p.1 Dj $$ []
      · iapply srvImageOn_congr c.γ γ hγcl hγboot hγmt p.1 Dj $$ HonJ
      imod srvImageOn_confRowW γ p.1 Dj $$ [$Hsrl $HonJγ] with #HconfJγ
      ihave #HconfJ : iprop(∃ m : Membership, confAt c.γ.cl (uint.nat p.1) m ∗ confRowW c.γ.cl p.1 Dj m) $$ []
      · rw [hγcl]; iexact HconfJγ
      have hmiJ : metaIdx Dj = p.1 := metaIdx_of_metaIs hmJ
      have hidxJ : uint.nat p.1 = uint.nat (metaIdx Dj) := by rw [hmiJ]
      ihave #HcertJ := bornInstall_certificate c p.1 Dj hidxJ $$ [$HsrvJ $HconfJ]
      ihave #HwlJ : □ WLb L γf (uint.nat p.1) $$ []
      · iintro !>; iapply HwlPost $$ %p Hpp
      imod mono_nat_own_update (GF := GF) (γ := γc') (uint.nat (metaIdx Dj)) (Nat.zero_le _) $$ Hcap'
        with ⟨Hcap', #HcapLb'⟩
      imod bornRestartRec_bundle c img eqD L cfg g γd γf (WLb L γf) (hWlbMono γf) hdd hnf hImgEq
          γo γc r i0 js js' isrc (uint.nat (metaIdx D0)) γoB γo' γc' gic' gout' p.1 Dj
          hliveJ hltN hg
        $$ Hs HclB Hfz Hv Hmem Hrun Hbp Hip Hlit HimgJ HsvJ HcertJ HdirJ HwlJ
          Ho' Hcap' HcapLb' Hgic' Hgout' Hlc4 Hlc5 with HbkRec
      ihave #HimgJM : srvImageM (GF := GF) γr'.raft.raft (metaIdx Dj) Dj $$ []
      · rw [hraft', hmiJ]; iunfold srvImageM; iexact HonJ
      ihave #HlawJ' := openCertBR_bootOpenLawRF c L γc' g.γb (some (uint.nat p.1))
        (kbStageIC c g.γb) Out' gic' gout' γo' cfg γr' k0 Lk Ir (fun _ _ => iprop(True)) Dj hlim hfacts $$
        HopenC HclB HimgJM Hsrl' Hkv' [] HLc'
      · iintro !> %_ %_ %_ %_ -; imodintro; itrivial
      have eLawJ : bootOpenLawRF c.cl (bootP (storage.openLimit cfg)) (bmJ p.1 Dj) Dj Lk Ir
          (fun _ _ => iprop(True)) (fun γA => srvPr (GF := GF) γr' k0 γA.ph.ls) (fun _ => True) ⊢
        bootOpenLawRF c.cl (bootP (storage.openLimit cfg)) (bmJ p.1 Dj) Dj Lk Ir
          (fun _ _ => iprop(True)) PrA (fun _ => True) :=
        BIBase.Entails.rfl
      ihave #HlawJ := eLawJ $$ HlawJ'
      isimp only [hdd] at Hheld
      ihave Hheld' := storage.snapHeldQ_frame (snap.snapDBPath (config.snapDirOf cfg.DataDir') p.1)
          (1 : Qp).half js' (fun i' => iprop(⌜i' = isrc⌝)) (dbCertS c.γ (some (uint.nat p.1)) Dj)
        $$ [$Hheld $HcertJ]
      imodintro
      iframe Hnc Hpp
      iexists Dj, (1 : Qp).half, some (1 : Qp).half, js', (fun i' => iprop(⌜i' = isrc⌝))
      iframe Hheld'
      dsimp only [md0, bmJ, QuJ, QcJ, QrJ, Out', openSeedMd, BModeF.at, BMode.tagOf]
      iframe HbkRec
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
                       ⟨⟨%hlt, %hγm0⟩, #Hcert1, -, %Hk1, %is, %i1, -, Hrows, Hnew⟩)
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
      iapply hWLb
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
    isimp only [BornPh.run] at Hv
    isimp only [runWriterB]
    iframe Hs Hv Hrun
    ipureintro; exact ⟨hg, trivial, Nat.le_refl _⟩
  · -- Recovery arm (`uint.Z (metaIdx D0) < uint.Z p.1`, `Dn = Dj`, concrete `bmJ`/`QcJ` at real `Pr`/`Hk`)
    iintro Hnc
    iunfold bootBackendRowsRX at Hrows
    icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, #Hrt0, H12, H13, H14, H15, H16, Hpath, H18⟩
    isimp only [storage.openOutM, bmJ, openSeedMd] at Hpath
    icases Hpath with ⟨#Hci1, ⟨%oc1, Hv1, #Hfl1, #Hdir1, #Hwl1, ⟨%J1, Hname1⟩⟩, -⟩
    ihave #Hrun1 : runHBAt c L γf g.γb (γo', i1, some (uint.nat p.1), γc') d.γB $$ []
    · iunfold runHBAt
      iexists d.P, mvcc.api.mvccW d.gx, batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB)),
        gic', gout', Hk1 d.γB, PrA γA
      iExactEq Hci1; rfl
    imod dbCertS_restartImgFacts c.γ γ ρo hγcl hγboot hγmt hPin (some (uint.nat p.1)) Dn
      $$ Hsrl Hkv Hcert1 with ⟨#Hdb1, %A1, %u1, %hImg1, #HLb1, #Hmv1, #Hpair1, #Hconf1⟩
    obtain ⟨-, hm1, hLen1, hRest1, hSt1, hClm1, hAtP1, hAtV1, hCvl1, hCio1, hPurl1⟩ := hImg1
    have hidx1 : metaIdx Dn = p.1 := metaIdx_of_metaIs (by rw [← hγm0]; exact hbd.1)
    isimp only [bmJ, openSeedMd, BModeF.at, BMode.tagOf] at Hnew
    iunfold bootBackendNewInM at Hnew
    icases Hnew with ⟨Hnk, Hck⟩
    iunfold backend.newPostKMIn at Hnk
    icases Hnk with ⟨Hnk1, #Hsc1, Hnk3⟩
    ihave #Htag1 : tagIno d.γB.db (some i1) $$ []
    · iapply isStopChansM_tagInoR d.γB d.P _ _ d.be (some i1) (PrA γA) $$ Hsc1
    ihave Hbp := dataBPathQU d.γB.db (config.backendPathOf cfg.DataDir') i1 J1 $$ [Hname1]
    · iframe Htag1; iExactEq Hname1; rfl
    ihave HnewIn := bootBackendNewIn_of_newPostKMIn γ.cl N γA d Dn (some i1) Ir (Pr := PrA γA) (Hk := Hk1 d.γB)
      $$ [Hnk1 Hnk3 Hck]
    · iframe Hck; iunfold backend.newPostKMIn; iframe Hnk1 Hsc1 Hnk3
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
      iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 Hrt0 H12 H13 H14 H15 H16 H18
      iexists J1; iexact Hbp
    isplitr
    · iintro !> %j %hrj
      cases hrj
      iapply hWLb; iexact Hwl1
    isplitr
    · rw [hSD]
      iintro !>
      iunfold Robust.SDK
      iright; iexists metaIdx Dn
      isplitr; · ipureintro; rfl
      iintro !>; iunfold bkImage.srvSnapSd; iright; rw [hidx1]; iexact Hfl1
    isplitr
    · ipureintro; exact ⟨hLen1, hRest1, hSt1, hClm1, hAtP1, hAtV1, hCvl1, hCio1, hPurl1⟩
    simp only [restartDMB]
    rw [hidx1]
    iframe Hfl1 Hdir1
    iunfold bornRunCode
    iexists g, uint.nat p.1, (γo', i1, some (uint.nat p.1), γc')
    isimp only [BornPh.run] at Hv1
    isimp only [runWriterB]
    iframe Hs Hv1 Hrun1
    ipureintro; exact ⟨hg, trivial, Nat.le_refl _⟩

end holdsBPr

/-! ### Member-level linking (`X04.restart_backend_Pr`, `hRec` discharged over `W*` + `floorNz`) -/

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

/-- The member's `W*` `ImgR` (`member` with `NR := monoNatLbOwn (c.tornF id) 1`, which becomes
definitionally equal to `member` once WAL lead 90 lands the `W*` switch in `RealRowsLinked.lean`). -/
def memberWstar (a : Inputs) : ImgR etcdDistGF :=
  { member c d bl i (pinInputs a) with
    NR := fun _ _ => monoNatLbOwn (c.tornF (memberIdD d i)) 1 }

/-- The member's `W*` lower bound (`walLbF ∨ NRB` at `memberWstar`). -/
def wstarLb (a : Inputs) (L : GooseLocalGS etcdDistGF) (γf : GName) (j : Nat) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop((pinInputs a).lb L γf j ∨ ImgR.NRB (memberWstar c d bl i a) (atCtx L) γf)

/-- `codeW` on `r27` already carries the restart floor-raise witness `floorNz γf` (WAL lead 84). -/
theorem codeW_floorNz (L : GooseLocalGS etcdDistGF) (γw γf : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    codeW c d bl i L γw γf ⊢ codeW c d bl i L γw γf ∗ floorNz γf := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  unfold codeW
  iintro ⟨Hw, Ha, %Hs, %S, %γb, %xc, #Hr, Hnz, #Hci, #Hb, #Hpn, #Hcv, #Hrows, #Hrec, #Hfz, #Hnm, #Hbp⟩
  isplitl
  · iframe Hw Ha
    iexists Hs, S, γb, xc
    iframe Hr Hnz Hci Hb Hpn Hcv Hrows Hrec Hfz Hnm Hbp
  · iexact Hfz

/-- I-B, I-L, I-S, I-W, I-F. **W06 `hBootOpen` + discharged `hRec` at the member (`specPr`, real `srvPr`,
existential `Hk`, `wal-floor` `floorNz`, `W*` provenance)**:
discharges `hRec` completely (zero `BornRestartRecData` premise), discharges `hFloorNz` directly from `r27`'s
`codeW`, discharges the torn arm via `codeW_tornNR`, and leaves only `hso`, `hOpenCert : ⊢ openCertBR`,
and WAL lead 90's `codeW_newest_walLbF` (`hClean`). -/
theorem restart_backend_Pr (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (r : GName)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (hso : storage.snapOpensOk)
    (hOpenCert : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ⊢ openCertBR (memberDataNU c d bl i) L)
    (hClean : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ γw γf, codeW c d bl i L γw γf ⊢ codeW c d bl i L γw γf ∗
        □ (∀ p : w64 × w64, WalKeepR.newestRR γw p -∗ walLbF (P := skelP) walOf γf (uint.nat p.1))) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let R := memberWstar c d bl i a
    let C := memberDataNU c d bl i
    let γ := { c.γ with reg := r }
    let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
      dataStoreB C (image c d bl) sameImage L g γd γf (wstarLb c d bl i a L γf) ∗ □ bootClosed g.γb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ snapHB C L g ss)
    dataR.bootstrapBackend.specPr R (seamWI c d bl i L cfg)
      (restartDMB C (image c d bl) sameImage (wstarLb c d bl i a) c.γ L) cfg γ S true
      (fun ρo γA => srvPr (readNamesAt γ ρo) c.γ.boot.length γA.ph.ls)
      (fun ρo Lk => bootLinkCert Lk (readNamesAt γ ρo) c.γ.boot.length) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hT : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [ht]; unfold etcdThreads; omega⟩
  have hR : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hb; omega⟩
  have hdd : (memberDataNU c d bl i).dd = cfg.DataDir' := hc.1.symm
  have hwne : cfg.DedicatedWALDir' ≠ [] := by rw [hc.2]; unfold srvWalDirOf; simp
  haveI : ∀ L' γf j, Timeless (wstarLb c d bl i a L' γf j) := fun L' γf j => by
    haveI := restartLb_timeless a L' γf j
    simp only [wstarLb, ImgR.NRB, memberWstar, member, ImgR.ofParts, parts, memberParts, extra, realExtra]
    infer_instance
  have hMem : ∀ γw γd, memberReceipt (memberWstar c d bl i a) (atCtx L) γw γd ⊢
      bornMember (memberDataNU c d bl i) L γd := by
    intro γw γd
    iintro Hm
    iunfold memberReceipt at Hm
    icases Hm with ⟨%γr, %γc, %γt, %γa, #Hmi, #Hav⟩
    let R := memberWstar c d bl i a
    iunfold bornMember
    iexists (R.RH (atCtx L) γw γr), (R.WH (atCtx L) γw), iprop(emp), iprop(emp), R.id, γw, γc, γt, γa
    isplitr
    · iExactEq Hmi; rfl
    iExactEq Hav; rfl
  have hWlbPost : ∀ γw γf, (memberWstar c d bl i a).CodeW (atCtx L) γw γf ⊢
      (memberWstar c d bl i a).CodeW (atCtx L) γw γf ∗
        □ (∀ p : w64 × w64, ((seamWI c d bl i L cfg).newestR γw p ∨ (seamWI c d bl i L cfg).tornR γw) -∗
          wstarLb c d bl i a L γf (uint.nat p.1)) := by
    intro γw γf
    iintro Hcw
    ihave Hcw' : codeW c d bl i L γw γf $$ [Hcw]
    · iExactEq Hcw; rfl
    icases hClean γw γf $$ Hcw' with ⟨Hcw', #Hnw⟩
    icases codeW_tornNR c d bl i L γw γf $$ Hcw' with ⟨Hcw', #Htn⟩
    isplitl [Hcw']
    · iExactEq Hcw'; rfl
    iintro !> %p (Hn | Ht)
    · isimp only [seamWI] at Hn
      iunfold wstarLb
      ileft
      simp only [pinInputs]
      iapply Hnw $$ %p Hn
    · isimp only [seamWI] at Ht
      iunfold wstarLb
      iright
      iunfold ImgR.NRB
      dsimp only [memberWstar, member, ImgR.ofParts, parts, memberParts, extra, realExtra]
      iapply Htn $$ Ht
  have hFloorNz : ∀ γw γf, (memberWstar c d bl i a).CodeW (atCtx L) γw γf ⊢
      (memberWstar c d bl i a).CodeW (atCtx L) γw γf ∗ floorNz γf := by
    intro γw γf
    iintro Hcw
    ihave Hcw' : codeW c d bl i L γw γf $$ [Hcw]
    · iExactEq Hcw; rfl
    icases codeW_floorNz c d bl i L γw γf $$ Hcw' with ⟨Hcw', #Hfz⟩
    iframe Hfz
    iExactEq Hcw'; rfl
  have hWlbMono : ∀ γf j k, j ≤ k → (wstarLb c d bl i a L γf k ⊢ wstarLb c d bl i a L γf j) := by
    intro γf j k hjk
    iunfold wstarLb
    iintro (Hl | Hr)
    · ileft
      isimp only [pinInputs] at Hl
      dsimp only [pinInputs]
      iapply walLbF_mono walOf γf j k hjk $$ Hl
    · iright; iexact Hr
  have hSpecVse : ∀ γw γd γf,
      EtcdGrove.bootstrapBackend.specVse (GF := etcdDistGF) cfg
        iprop((seamWI c d bl i L cfg).sdAt γw γd γf ∗ (memberWstar c d bl i a).CodeW (atCtx L) γw γf)
        ((memberWstar c d bl i a).CodeW (atCtx L) γw γf)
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
  exact dataR.bootstrapBackend_holdsB_Pr (memberWstar c d bl i a) (seamWI c d bl i L cfg)
    (memberDataNU c d bl i) (image c d bl) sameImage (wstarLb c d bl i a) c.γ { c.γ with reg := r }
    c.γ.boot.length L cfg true hdd hwne rfl (fun _ _ _ => rfl)
    (fun _ _ => .rfl) hWlbMono rfl hMem hWlbPost hFloorNz
    (fun _ _ _ h1 h2 => h1.trans h2) hso hT hR hSpecVse (fresh_exist_half L) hOpenCert

end X04
end memberPr

end Skel
end etcd_dist
end EtcdGrove
end Perennial
