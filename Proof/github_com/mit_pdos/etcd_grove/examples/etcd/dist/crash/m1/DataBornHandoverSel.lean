/- Lean-first (no Rocq counterpart).
I-B, I-F, I-S, I-L. **Selected-owner fresh narrow (`2 → 3`) and fresh handover (`DataBornHandoverSel.lean`)**:
* `backendHoBSel`: selected-owner twin of `backendHoB` indexed by the returned `γA`, actual backend `γB`,
  and inode `i0`, holding `BornPh.running none none 0 x false (some ρ)`, `bootClosed g.γb`, `bkHandleHoU`,
  and `selectedWriterB c g.γb x γB ρ γA`.
* `dataBorn_narrow_synced_sel` & `dataBorn_alarm_obs_sel`: selected-owner twins of `DataBornAlarm.{dataBorn_narrow_synced,
  dataBorn_alarm_obs}` using the actual live owner `some ρ` inside `dataBN` to unwrap `pendingKB` via `writer_current`
  while framing `pendingGuard γA γA.ph (1/4)` untouched and running `kbStageB.start_image` + `kbStageB_narrow`
  (0 credits, exact masks, no missing premises).
* `dataBorn.backendHo_narrow_sel`: selected-owner twin of `DataBornFinalize.dataBorn.backendHo_narrow` over
  `FreshShareSel.dataBorn_narrow_sel`, producing `backendHoBSel`.
* `dataBorn_handoverAt_runCode_sel` & `dataBorn_handoverAt_sel`: selected-owner fresh handover turning
  `bornPinD γd γf ∗ isDataStoreOB ∗ backendHoBSel ∗ PreDB` (plus `bornMember` for `selectedActive`) into
  `DS`/`tokD` (`dataStoreR_crashN.spec`, keeping `floorNz γf` separate on fresh startup),
  `selectedRunCode` / `selectedActive` at `(γA, γB, i0, W64 0)`, `∃ g, ⌜gnAtB g γf⌝ ∗ bootClosed g.γb`,
  `walPinPend γf`, unsynced `walBootPin γf w0`, and `dataStoreB`.

Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornBackendSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornAlarm
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornHandover

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD WalAbs)

/-! ### Part 1: Selected-owner handover handle (`backendHoBSel`) -/

section handleHoSel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-F, I-L. **Selected-owner fresh handover backend handle** (`backendHoB` twin indexed by the
returned `γA`, actual backend `γB`, and inode `i0`): holds `BornPh.running none none 0 x false (some ρ)`,
`bootClosed g.γb` (from narrow `2 → 3`), `bkHandleHoU bkl γB`, and `selectedWriterB c g.γb x γB ρ γA`. -/
def backendHoBSel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (γd : GName) (bkl : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (γA : ApplyNames) (γB : backend.BNames) (i0 : Ino)
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB) (x : GName × Ino × Option Nat × GName) (ρ : GName),
    bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗
    dataStoreB c img eqD L g γd γf (WLb γf) ∗
    ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 x false (some ρ)) ∗
    bkHandleHoU bkl γB ∗ bootClosed g.γb ∗
    ⌜x.2.1 = i0⌝ ∗ selectedWriterB c g.γb x γB ρ γA)

end handleHoSel

/-! ### Part 2: Selected-owner alarm-restore narrow (`2 → 3`) at the live owner -/

section narrowSel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-F, I-L. **Synced narrow (`2 → 3`) over `pendingKB` using the actual live owner `some ρ`**:
selected-owner twin of `DataBornAlarm.dataBorn_narrow_synced`. Opens `dataBN` to borrow `srvLive ρ` from
`runPinB`, unwraps `pendingKB` via `writer_current` (framing `pendingGuard γA π qG` untouched), runs
`kbStageB.start_image` and `kbStageB_narrow` under `cmtK_sync_updateW`, and mints `bootClosed g.γb`. -/
theorem dataBorn_narrow_synced_sel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf γc ρ : GName) (g : DataGB) (u : Nat)
    (rp : GName × Ino × Option Nat × GName) (γA : ApplyNames) (π : ApplyPhys) (qG : Qp)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (γB : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Ino) (r : Option Nat)
    (gic gout γt : GName) (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (q : Qp) (tx db : Loc) (nm : DBNames) (D : backend.Data) (γk : KVNames)
    (hfresh : letI : GooseLocalGS GF := atCtxD L;
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; mvcc.api.mvccImage_fresh.law (GF := GF))
    (hpin : kvPin c.γ γk)
    (hmeta : ∃ m, metaIs D m)
    (hrest : ∀ n ∈ mvcc.restBuckets, ¬ auth.authBkts n → D.lookup n = restBootBk.lookup n)
    (hauth : authBucketsAt (auth.bump auth.bootState) D) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.running none none u rp false (some ρ)) -∗
      monoNatLbOwn g.γb 2 -∗
      cmtInvKc γB P W Pk (pendingKB c γc g.γb ρ r γA π qG) (kbStageIC c g.γb)
        (pendingOut ρ γc) gic gout γt Hk Pr -∗
      bOpen γB q -∗ notCrashed (hC := (atCtxD L).goose_crashGS) -∗ ownDBN db γB.db nm D -∗ ownWTx tx nm D D -∗
      srvRLogLb ⟨c.γ, [], W64 0⟩ [] ={⊤}=∗
      ghostVar g.γv (1 : Qp).half (BornPh.running none none u rp false (some ρ)) ∗ bOpen γB q ∗
      notCrashed (hC := (atCtxD L).goose_crashGS) ∗ ownDBN db γB.db nm D ∗ ownWTx tx nm D D ∗ bootClosed g.γb := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hsubCmt : (↑cmtN : CoPset) ⊆ ⊤ \ ↑dataBN := by
    intro x hx
    rw [Iris.Std.LawfulSet.mem_diff]
    exact ⟨CoPset.mem_full, fun h => dataBN_disj_cmtN x ⟨h, hx⟩⟩
  iintro #HDS Hv #Hlb2 #Hci Ho Hnc Hdb Htx #Hi
  iunfold dataStoreB at HDS
  icases HDS with ⟨#Hinv, -, -⟩
  imod inv_acc (show (↑dataBN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨Hb, Hclose⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, >Hrep⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hw, #Hlr, #Hlp, Hpv, Hrow, %n, Hbit, Hpf, %ph, Hv2, Htr, Hbody⟩
  icombine Hv Hv2 gives %hph
  obtain ⟨-, rfl⟩ := hph
  ihave %hge := monoNatLbOwn_valid g.γb _ n 2 $$ Hbit Hlb2
  rcases Nat.lt_or_ge n 3 with hlt | hge3
  · obtain rfl : n = 2 := by omega
    isimp only [bornModeB, BornPh.mode, dataBodyB] at Hbody
    icases Hbody with ⟨%hpr, ⟨%R0, %jd, %jm, %js, %i0', %hd, %hm, %hs, %γt', %γk', %γl, %γh, %γc', %nl, %hf,
      #HpR, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, #Hnl, Hpin, #Hps, Htok, Htk, Hc1, Hc2, Hc3,
      Hlend, Hfr, Hroot, Hpv2⟩, Hsn, Hfl⟩
    isimp only [runFileB] at Hpin
    icases Hpin with ⟨Hlive, HpinR⟩
    imod backend.cmtK_sync_updateW γB P W Pk i0 (pendingKB c γc g.γb ρ r γA π qG) (kbStageIC c g.γb)
        (pendingOut ρ γc) gic gout γt Hk Pr tx db nm D D q
        (⊤ \ ↑dataBN) hsubCmt
        iprop(srvLive ρ ∗ monoNatAuthOwn g.γb (1 : Qp).half 2 ∗ srvRLogLb ⟨c.γ, [], W64 0⟩ [])
        iprop(srvLive ρ ∗ monoNatAuthOwn g.γb (1 : Qp).half 3 ∗ bootClosed g.γb)
        (by
          iintro HK ⟨Hlive, Hbit, #Hi⟩
          iunfold pendingKB at HK
          icases writer_current ρ iprop(pendingGuard γA π qG ∗ kbStageB c γc g.γb r D D)
            $$ [$Hlive $HK] with ⟨Hlive, HG, HK⟩
          imod kbStageB.start_image c γc g.γb r D γk hfresh hpin hmeta hrest hauth $$ Hi HK with ⟨HK, #Himg⟩
          imod kbStageB_narrow c γc g.γb r D D $$ Hbit HK Himg Himg with ⟨Hbit, HK, #Hcl⟩
          imodintro
          isplitl [HG HK]
          · iunfold pendingKB; iright; iframe HG HK
          iframe Hlive Hbit Hcl)
        $$ Hci Ho Hdb Htx Hnc [Hlive Hbit] with ⟨Ho, Hdb, Htx, Hnc, Hlive, Hbit, #Hcl⟩
    · iframe Hlive Hbit Hi
    ihave Hpf3 : preFinB g.γpf g.γb 3 $$ [Hpf]
    · iunfold preFinB at Hpf
      icases Hpf with (Ht | %h2)
      · iunfold preFinB; ileft; iexact Ht
      · exact absurd h2 (by omega)
    imod Hclose $$ [Hw Hpv Hrow Hbit Hpf3 Hv2 Htr Hcd Htd Hcm Hmr Hsc Hdbn Hlive HpinR Htok Htk Hc1 Hc2 Hc3
        Hlend Hfr Hroot Hpv2 Hsn Hfl] with -
    · inext
      ileft
      iunfold dataRepB
      iexists d
      iframe Hw Hlr Hlp Hpv Hrow
      iexists 3
      iframe Hbit Hpf3
      iexists (BornPh.running none none u rp false (some ρ))
      isimp only [bornModeB, BornPh.mode, dataBodyB]
      iframe Hv2 Htr Hsn Hfl
      isplitr; · ipureintro; exact hpr
      iexists R0, jd, jm, js, i0', hd, hm, hs, γt', γk', γl, γh, γc', nl
      iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl Hps Htok Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2
      isplitr
      · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, by decide⟩
      isimp only [runFileB]; iframe Hlive HpinR
    imodintro
    iframe Hv Ho Hnc Hdb Htx Hcl
  · ihave #Hlb : monoNatLbOwn g.γb n $$ [Hbit]
    · iapply monoNatLbOwn_get g.γb (1 : Qp).half n $$ Hbit
    ihave #Hcl : bootClosed g.γb $$ []
    · iunfold bootClosed; iapply monoNatLbOwn_le 3 hge3 $$ Hlb
    imod Hclose $$ [Hw Hpv Hrow Hbit Hpf Hv2 Htr Hbody] with -
    · inext
      ileft
      iunfold dataRepB
      iexists d
      iframe Hw Hlr Hlp Hpv Hrow
      iexists n
      iframe Hbit Hpf
      iexists (BornPh.running none none u rp false (some ρ))
      iframe Hv2 Htr Hbody
    imodintro
    iframe Hv Ho Hnc Hdb Htx Hcl

/-- I-B, I-F, I-L. **Selected-owner alarm-restore commit observation** (`DataBornAlarm.dataBorn_alarm_obs` twin):
runs `dataBorn_narrow_synced_sel` under `alarmSyncObs` at `pendingKB ... (1/4)`, preserving the live running
pin `BornPh.running none none 0 x false (some ρ)` and producing `bootClosed g.γb`. -/
theorem dataBorn_alarm_obs_sel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (g : DataGB)
    (x : GName × Ino × Option Nat × GName) (ρ : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (d : mvcc.KBReal) (cl : Cluster) (γA : ApplyNames) (Ir : IProp GF)
    (gic gout γt : GName) (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (q : Qp) (γk : KVNames) (γa : auth.AuthNames) (stl : Loc) (RD : IProp GF)
    (hfresh : letI : GooseLocalGS GF := atCtxD L;
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; mvcc.api.mvccImage_fresh.law (GF := GF))
    (hpin : kvPin c.γ γk)
    (hci : ciKeys d.P) (hp : ∀ n ∈ mvcc.restBuckets, d.P.RB n = true) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 x false (some ρ)) -∗ monoNatLbOwn g.γb 2 -∗
      cmtInvKc d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR cl γA.ph d.γB d.P Ir))
        (pendingKB c x.2.2.2 g.γb ρ x.2.2.1 γA γA.ph (1 : Qp).half.half) (kbStageIC c g.γb)
        (pendingOut ρ x.2.2.2) gic gout γt Hk Pr -∗
      srvRLogLb ⟨c.γ, [], W64 0⟩ [] -∗
      authApplyResPre (.on γa) stl (auth.bump auth.bootState) d RD -∗
      alarmSyncObs d.γB d.P (mvcc.api.mvccW d.gx)
        (batchLockInv γA (metaTMR cl γA.ph d.γB d.P Ir)) Pr d.be q
        (kitSet (.on γa)) restBootBk
        iprop(authApplyResPre (.on γa) stl (auth.bump auth.bootState) d RD ∗
          ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 x false (some ρ)) ∗ bootClosed g.γb) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #HDS Hv #Hlb2 #Hci #HL Hauth
  iunfold alarmSyncObs
  iintro Hrb
  iunfold batchSyncObs
  iintro %st %t %db %hfin Hph Hg HW HPk HPr Ho Hnc
  imod batchGhostAt_read_boot γa stl d RD st cl γA Ir hci hp $$ Hg HPk Hauth Hrb with
    ⟨Hg, HPk, Hauth, Hrb, %h⟩
  obtain ⟨hm, hr, ha⟩ := h
  iunfold batchPhys at Hph
  icases Hph with ⟨%hk, Htxf, Hpend, Hdel, Hwb, Hhkf, Hhk, Hdb, Hwtx, #Htxdb, Hmu⟩
  have hSC : st.S = st.C := hfin.2
  rw [hSC] at hm hr ha
  isimp only [hSC] at Hwtx
  imod dataBorn_narrow_synced_sel c img eqD L γd γf x.2.2.2 ρ g 0 x γA γA.ph (1 : Qp).half.half WLb
      d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR cl γA.ph d.γB d.P Ir))
      x.2.1 x.2.2.1 gic gout γt Hk Pr q st.tx db st.nm st.C γk hfresh hpin hm hr ha
      $$ HDS Hv Hlb2 Hci Ho Hnc Hdb Hwtx HL with ⟨Hv, Ho, Hnc, Hdb, Hwtx, #Hcl⟩
  imodintro
  iframe Hg HW HPk HPr Ho Hnc Hrb Hauth Hv Hcl
  iunfold batchPhys
  iexists hk
  iframe Htxf Hpend Hdel Hwb Hhkf Hhk Hdb Htxdb Hmu
  rw [hSC]
  iexact Hwtx

/-- I-B, I-L. `batchGhostAt_read_boot` lifted to `freshRtMeta cl none lw` (exact same proof, framing
`dsRt cl none D` and `freshMetaMarker lw D`). -/
theorem batchGhostAt_read_boot_freshRt (secured : Bool) (L : GooseLocalGS GF)
    (γa : auth.AuthNames) (stl : Loc) (d : mvcc.KBReal)
    (RD : IProp GF) (st : BSess) (cl : Cluster) (lw : GName) (γA : ApplyNames) (Ir : IProp GF)
    (hci : ciKeys d.P) (hp : ∀ n ∈ mvcc.restBuckets, d.P.RB n = true) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    batchGhostAt (GF := GF) d.γB d.P st true -∗
    batchLockInv γA (freshRtMeta cl none lw γA.ph d.γB d.P Ir (fun _ => iprop(True))) -∗
    authApplyResPre (.on γa) stl (auth.bump auth.bootState) d RD -∗
    (if secured then iprop(rbOwnIn d.γB (fun n => kitSet (.on γa) n ∧ n ≠ mvcc.leaseName) restBootBk ∗
      rbCell true d.γB mvcc.leaseName restBootBk) else rbOwnIn d.γB (kitSet (.on γa)) restBootBk) ={⊤}=∗
    batchGhostAt d.γB d.P st true ∗
    batchLockInv γA (freshRtMeta cl none lw γA.ph d.γB d.P Ir (fun _ => iprop(True))) ∗
    authApplyResPre (.on γa) stl (auth.bump auth.bootState) d RD ∗ (if secured then iprop(rbOwnIn d.γB (fun n => kitSet (.on γa) n ∧ n ≠ mvcc.leaseName) restBootBk ∗
      rbCell true d.γB mvcc.leaseName restBootBk) else rbOwnIn d.γB (kitSet (.on γa)) restBootBk) ∗
    ⌜(∃ m, metaIs st.S m) ∧ (∀ n ∈ mvcc.restBuckets, ¬ auth.authBkts n → st.S.lookup n = restBootBk.lookup n) ∧
      authBucketsAt (auth.bump auth.bootState) st.S⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hg HPk Hauth Hrb
  iunfold batchGhostAt at Hg
  icases Hg with ⟨Hv, %n, %w, %u, Hrvs, Hwb, Hwc, Hu, Hop, Htrk, Hfk, Hbuf, %hbg⟩
  iunfold trkSide at Htrk
  icases Htrk with ⟨Hhalf, Hreader⟩
  iunfold trkHalf at Hhalf
  icases Hhalf with ⟨Hk, Hside⟩
  ihave ⟨Hside, Hrb, %hr⟩ : iprop(rbSide d.γB d.P (rbData d.P st.S) (tkI d.P st) ∗
      (if secured then iprop(rbOwnIn d.γB (fun n => kitSet (.on γa) n ∧ n ≠ mvcc.leaseName) restBootBk ∗
        rbCell true d.γB mvcc.leaseName restBootBk) else rbOwnIn d.γB (kitSet (.on γa)) restBootBk) ∗
      ⌜∀ n, kitSet (.on γa) n → (rbData d.P st.S).lookup n = restBootBk.lookup n⌝) $$ [Hside Hrb]
  · cases secured
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iapply rbSide_agree_in $$ [$Hside $Hrb]
    simp only [↓reduceIte]
    icases Hrb with ⟨Hrb, Hlease⟩
    icases rbSide_agree_in d.γB d.P _ _ _ $$ [$Hside $Hrb] with ⟨Hside, Hrb, %hr⟩
    icases rbSide_own_split d.γB d.P _ _ $$ Hside with ⟨Hown, Hback⟩
    icases rbCell_rbOwn_agree true d.γB mvcc.leaseName _ _ $$ [$Hlease $Hown] with ⟨Hlease, Hown, %hl⟩
    ihave Hside := Hback $$ Hown
    iframe Hside Hrb Hlease
    ipureintro
    intro n hn
    by_cases he : n = mvcc.leaseName
    · subst n; exact hl.symm
    exact hr n ⟨hn, he⟩
  icases rbSide_own_split d.γB d.P _ _ $$ Hside with ⟨Hown, Hback⟩
  imod authApplyResPre_read_boot γa stl d RD _ $$ Hauth Hown with ⟨Hauth, Hown, %ha⟩
  ihave Hside := Hback $$ Hown
  iunfold batchLockInv at HPk
  icases HPk with ⟨%mm, Hmt, HTM, Htk, Hreg, Hterm⟩
  iunfold freshRtMeta at HTM
  icases HTM with ⟨⟨%D, Hk', %Hm, Hck, #Hrk, #Hds, #Hmk⟩, HIr, Hl, HQ⟩
  iunfold hkOwn at Hk'
  ihave %heq := ghostVar_agree d.γB.hkd _ _ _ _ $$ Hk Hk'
  have hmeta := metaIs_of_hkData hci heq.symm Hm
  have he : ∀ b ∈ mvcc.restBuckets, st.S.lookup b = (rbData d.P st.S).lookup b := by
    intro b hb
    rw [rbData_lookup, hp b hb, ite_eq_left rfl]
  have hdata : authDataOf st.S = authDataOf (rbData d.P st.S) := by
    unfold authDataOf
    rw [he go!"auth" (by decide), he go!"authUsers" (by decide), he go!"authRoles" (by decide)]
  imodintro
  iframe Hauth Hrb
  isplitl [Hv Hrvs Hwb Hwc Hu Hop Hk Hside Hreader Hfk Hbuf]
  · iunfold batchGhostAt
    iframe Hv
    iexists n, w, u
    iframe Hrvs Hwb Hwc Hu Hop Hfk Hbuf
    isplitl
    · iunfold trkSide
      iframe Hreader
      iunfold trkHalf
      iframe Hk Hside
    ipureintro; exact hbg
  isplitl
  · iunfold batchLockInv
    iexists mm
    iframe Hmt Htk Hreg Hterm
    iunfold freshRtMeta
    iframe HIr Hl
    iexists D
    iunfold hkOwn
    iframe Hk' Hck Hrk Hds Hmk
    ipureintro; exact Hm
  ipureintro
  refine ⟨⟨mm, hmeta⟩, fun b hb hna => (he b hb).trans (hr b hna), ?_⟩
  unfold authBucketsAt
  rw [hdata]
  exact ha

/-- I-B, I-F, I-L. `dataBorn_alarm_obs_sel` lifted to `freshRtMeta cl none lw`. -/
theorem dataBorn_alarm_obs_sel_freshRt (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (g : DataGB)
    (x : GName × Ino × Option Nat × GName) (ρ : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (d : mvcc.KBReal) (cl : Cluster) (lw : GName) (γA : ApplyNames) (Ir : IProp GF)
    (gic gout γt : GName) (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (q : Qp) (γk : KVNames) (γa : auth.AuthNames) (stl : Loc) (RD : IProp GF)
    (hfresh : letI : GooseLocalGS GF := atCtxD L;
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; mvcc.api.mvccImage_fresh.law (GF := GF))
    (hpin : kvPin c.γ γk)
    (hci : ciKeys d.P) (hp : ∀ n ∈ mvcc.restBuckets, d.P.RB n = true) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 x false (some ρ)) -∗ monoNatLbOwn g.γb 2 -∗
      cmtInvKc d.γB d.P (mvcc.api.mvccW d.gx)
        (batchLockInv γA (freshRtMeta cl none lw γA.ph d.γB d.P Ir (fun _ => iprop(True))))
        (pendingKB c x.2.2.2 g.γb ρ x.2.2.1 γA γA.ph (1 : Qp).half.half) (kbStageIC c g.γb)
        (pendingOut ρ x.2.2.2) gic gout γt Hk Pr -∗
      srvRLogLb ⟨c.γ, [], W64 0⟩ [] -∗
      authApplyResPre (.on γa) stl (auth.bump auth.bootState) d RD -∗
      alarmSyncObs d.γB d.P (mvcc.api.mvccW d.gx)
        (batchLockInv γA (freshRtMeta cl none lw γA.ph d.γB d.P Ir (fun _ => iprop(True)))) Pr d.be q
        (kitSet (.on γa)) restBootBk
        iprop(authApplyResPre (.on γa) stl (auth.bump auth.bootState) d RD ∗
          ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 x false (some ρ)) ∗ bootClosed g.γb) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #HDS Hv #Hlb2 #Hci #HL Hauth
  iunfold alarmSyncObs
  iintro Hrb
  iunfold batchSyncObs
  iintro %st %t %db %hfin Hph Hg HW HPk HPr Ho Hnc
  have hread := batchGhostAt_read_boot_freshRt false L γa stl d RD st cl lw γA Ir hci hp
  simp only [Bool.false_eq_true, ↓reduceIte] at hread
  imod hread $$ Hg HPk Hauth Hrb with
    ⟨Hg, HPk, Hauth, Hrb, %h⟩
  obtain ⟨hm, hr, ha⟩ := h
  iunfold batchPhys at Hph
  icases Hph with ⟨%hk, Htxf, Hpend, Hdel, Hwb, Hhkf, Hhk, Hdb, Hwtx, #Htxdb, Hmu⟩
  have hSC : st.S = st.C := hfin.2
  rw [hSC] at hm hr ha
  isimp only [hSC] at Hwtx
  imod dataBorn_narrow_synced_sel c img eqD L γd γf x.2.2.2 ρ g 0 x γA γA.ph (1 : Qp).half.half WLb
      d.γB d.P (mvcc.api.mvccW d.gx)
      (batchLockInv γA (freshRtMeta cl none lw γA.ph d.γB d.P Ir (fun _ => iprop(True))))
      x.2.1 x.2.2.1 gic gout γt Hk Pr q st.tx db st.nm st.C γk hfresh hpin hm hr ha
      $$ HDS Hv Hlb2 Hci Ho Hnc Hdb Hwtx HL with ⟨Hv, Ho, Hnc, Hdb, Hwtx, #Hcl⟩
  imodintro
  iframe Hg HW HPk HPr Ho Hnc Hrb Hauth Hv Hcl
  iunfold batchPhys
  iexists hk
  iframe Htxf Hpend Hdel Hwb Hhkf Hhk Hdb Htxdb Hmu
  rw [hSC]
  iexact Hwtx

/-- I-B, I-F, I-L. **Abstract-observation narrow (`2 → 3`) producing `backendHoBSel`**
(selected-owner twin of `DataBornFinalize.dataBorn.backendHo_narrow`, using `FreshShareSel.dataBorn_narrow_sel`). -/
theorem dataBorn.backendHo_narrow_sel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (γd γf : GName) (g : DataGB) (x : GName × Ino × Option Nat × GName) (ρ : GName)
    (bkl : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γA : ApplyNames) (γB : BNames) (q : Qp) (R : IProp GF)
    (hobs : ∀ Dl Dn : backend.Data,
      letI : GooseLocalGS GF := atCtxD L;
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ⊢ kbStageB c x.2.2.2 g.γb x.2.2.1 Dl Dn -∗ R ={((⊤ \ ↑dataBN) \ ↑cmtN)}=∗
        kbStageB c x.2.2.2 g.γb x.2.2.1 Dl Dn ∗ R ∗
        srvImageOn c.γ (metaIdx Dl) Dl ∗ srvImageOn c.γ (metaIdx Dn) Dn)
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ (bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗
        dataStoreB c img eqD L g γd γf (WLb γf) ∗
        ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 x false (some ρ)) ∗
        bkHandleHoU bkl γB ∗ monoNatLbOwn g.γb 2 ∗ selectedWriterB c g.γb x γB ρ γA) -∗
      bOpen γB q -∗ notCrashed (hC := (atCtxD L).goose_crashGS) -∗ R ={⊤}=∗
      backendHoBSel c img eqD L γd bkl Lk Ir cfg γA γB x.2.1 WLb ∗
      bOpen γB q ∗ notCrashed (hC := (atCtxD L).goose_crashGS) ∗ R := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨#Hbd, %hgn, #HDS, Hv, Hbh, #Hlb, #Hsw⟩ Hopen Hnc HR
  ihave #Hsw' := Hsw
  iunfold selectedWriterB at Hsw'
  icases Hsw' with ⟨%P, %W, %Pk, %Pkh, %Pr, %IC, %Hk, %gic, %gout, #Hci⟩
  iunfold dataStoreB at HDS
  ihave #HDS0 : dataStoreB c img eqD L g γd γf (WLb γf) $$ []
  · iunfold dataStoreB; iexact HDS
  icases HDS with ⟨#Hinv, -, -⟩
  have hsubCmt : (↑cmtN : CoPset) ⊆ ⊤ \ ↑dataBN := by
    intro z hz
    rw [Iris.Std.LawfulSet.mem_diff]
    exact ⟨CoPset.mem_full, fun h => dataBN_disj_cmtN z ⟨h, hz⟩⟩
  imod inv_acc (show (↑dataBN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨Hb, Hclose⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, >Hrep⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hw, #Hlr, #Hlp, Hpv, Hrow, %n, Hbit, Hpf, %ph, Hv2, Htr, Hbody⟩
  icombine Hv Hv2 gives %hph
  obtain ⟨-, rfl⟩ := hph
  ihave %hge := monoNatLbOwn_valid g.γb _ n 2 $$ Hbit Hlb
  rcases Nat.lt_or_ge n 3 with hlt | hge3
  · obtain rfl : n = 2 := by omega
    isimp only [bornModeB, BornPh.mode, dataBodyB] at Hbody
    icases Hbody with ⟨%hpr, ⟨%R0, %jd, %jm, %js, %i0', %hd, %hm, %hs, %γt', %γk, %γl, %γh, %γc', %nl, %hf,
      #HpR, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, #Hnl, Hpin, #Hps, Htok, Htk, Hc1, Hc2, Hc3,
      Hlend, Hfr, Hroot, Hpv2⟩, Hsn, Hfl⟩
    isimp only [runFileB] at Hpin
    icases Hpin with ⟨Hlive, HpinR⟩
    imod backend.cmtInvKcH_updKB_open γB P W Pk Pkh Pr x.2.1
        (pendingKB c x.2.2.2 g.γb ρ x.2.2.1 γA γA.ph (1 : Qp).half.half) IC
        (pendingOut ρ x.2.2.2) gic gout x.1 Hk q
        (⊤ \ ↑dataBN) hsubCmt
        iprop(srvLive ρ ∗ monoNatAuthOwn g.γb (1 : Qp).half 2 ∗ R)
        iprop(srvLive ρ ∗ monoNatAuthOwn g.γb (1 : Qp).half 3 ∗ R ∗ bootClosed g.γb)
        (fun Dl Dn => by
          iintro HK ⟨Hlive, Hbit, HR⟩
          iunfold pendingKB at HK
          icases writer_current ρ iprop(pendingGuard γA γA.ph (1 : Qp).half.half ∗ kbStageB c x.2.2.2 g.γb x.2.2.1 Dl Dn)
            $$ [$Hlive $HK] with ⟨Hlive, HG, HK⟩
          imod hobs Dl Dn $$ HK HR with ⟨HK, HR, #Hil, #Hin⟩
          imod kbStageB_narrow c x.2.2.2 g.γb x.2.2.1 Dl Dn $$ Hbit HK Hil Hin with ⟨Hbit, HK, #Hcl⟩
          imodintro
          isplitl [HG HK]
          · iunfold pendingKB; iright; iframe HG HK
          iframe Hlive Hbit HR Hcl)
        $$ Hci Hopen Hnc [Hlive Hbit HR] with ⟨Hopen, Hnc, Hlive, Hbit, HR, #Hcl⟩
    · iframe Hlive Hbit HR
    ihave Hpf3 : preFinB g.γpf g.γb 3 $$ [Hpf]
    · iunfold preFinB at Hpf
      icases Hpf with (Ht | %h2)
      · iunfold preFinB; ileft; iexact Ht
      · exact absurd h2 (by omega)
    imod Hclose $$ [Hw Hpv Hrow Hbit Hpf3 Hv2 Htr Hcd Htd Hcm Hmr Hsc Hdbn Hlive HpinR Htok Htk Hc1 Hc2 Hc3
        Hlend Hfr Hroot Hpv2 Hsn Hfl] with -
    · inext; ileft
      iunfold dataRepB; iexists d
      iframe Hw Hlr Hlp Hpv Hrow
      iexists 3; iframe Hbit Hpf3
      iexists (BornPh.running none none 0 x false (some ρ))
      isimp only [bornModeB, BornPh.mode, dataBodyB]; iframe Hv2 Htr Hsn Hfl
      isplitr; · ipureintro; exact hpr
      iexists R0, jd, jm, js, i0', hd, hm, hs, γt', γk, γl, γh, γc', nl
      iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl Hps Htok Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2
      isplitr; · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, by decide⟩
      isimp only [runFileB]; iframe Hlive HpinR
    imodintro
    iframe Hopen Hnc HR
    iunfold backendHoBSel
    iexists γf, g, x, ρ
    iframe Hbd HDS0 Hv Hbh Hcl Hsw
    ipureintro; exact ⟨hgn, rfl⟩
  · ihave #HlbN : monoNatLbOwn g.γb n $$ [Hbit]
    · iapply monoNatLbOwn_get g.γb (1 : Qp).half n $$ Hbit
    ihave #Hcl : bootClosed g.γb $$ []
    · iunfold bootClosed; iapply monoNatLbOwn_le 3 hge3 $$ HlbN
    imod Hclose $$ [Hw Hpv Hrow Hbit Hpf Hv2 Htr Hbody] with -
    · inext; ileft
      iunfold dataRepB; iexists d
      iframe Hw Hlr Hlp Hpv Hrow
      iexists n; iframe Hbit Hpf
      iexists (BornPh.running none none 0 x false (some ρ))
      iframe Hv2 Htr Hbody
    imodintro
    iframe Hopen Hnc HR
    iunfold backendHoBSel
    iexists γf, g, x, ρ
    iframe Hbd HDS0 Hv Hbh Hcl Hsw
    ipureintro; exact ⟨hgn, rfl⟩

end narrowSel

/-! ### Part 3: Selected-owner fresh handover (`selectedRunCode` / `selectedActive` + `bootClosed`, `floorNz` separate) -/

section handoverSel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-S, I-L. **Selected-owner fresh handover at the pinned floor** (`dataBorn_handoverAt` twin):
consumes `bornPinD γd γf ∗ isDataStoreOB ∗ backendHoBSel … γA γB i0 ∗ PreDB` and returns:
* `DS` (`dataKeepB`) and `tokD` (`dataTokB`) satisfying `dataStoreR_crashN.spec` (with `floorNz γf` separate),
* `selectedRunCode c img eqD L γd γf (walLbN NR L γf) γB i0 (W64 0) γA` at the returned `γA`,
* `∃ g : DataGB, ⌜gnAtB g γf⌝ ∗ bootClosed g.γb` (from narrow),
* `walPinPend γf`, unsynced `walBootPin γf w0`, and `dataStoreB`. -/
theorem dataBorn_handoverAt_runCode_sel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset)
    (hcore : crashCoreF.law (GF := GF))
    (NR : WalAbs → IProp GF) (NR' : GooseLocalGS GF → WalAbs → IProp GF)
    [∀ w, Persistent (NR w)] [∀ w, Timeless (NR w)] [∀ L' w', Persistent (NR' L' w')]
    (γd γf : GName) (bk : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (γA : ApplyNames) (γB : backend.BNames) (i0 : Fs.Ino)
    (SD : GName → Nat → IProp GF)
    (hSD : ∀ γf j, SD γf j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hImg : ∀ L' : GooseLocalGS GF, ⊢ □ (∀ i D, img L i D -∗ img L' i D))
    (hDet : ∀ L' : GooseLocalGS GF, ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝))
    (hNR : ∀ (L' : GooseLocalGS GF) (w w' : WalAbs),
      Skel.Model.walAbsCrashG (walOf w) (walOf w') → ⊢ □ (nrBOf NR L γf -∗ NR w ∗ NR' L' w')) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ bornPinD γd γf -∗ isDataStoreOB c img eqD L γd (walLbN NR L) -∗
      backendHoBSel c img eqD L γd bk Lk Ir cfg γA γB i0 (walLbN NR L) -∗
      PreDB L γd ={E}=∗
      ∃ (DS tokD : IProp GF),
        ⌜Persistent DS ∧
          ∀ (L' : GooseLocalGS GF) (Q : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist),
            (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
            dataStoreR_crashN.spec (skelK (GF := GF) c.γ.cl) γd (SD γf) (walLbF (P := skelP) walOf γf) NR (floorNz γf)
              DS tokD
              iprop((∃ R, dataInU L L' Q R c.dd V') ∗
                idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')))
              (fun w' d' => RestDBwFN c img eqD (NR' L') w' L' d')⌝ ∗
        DS ∗ tokD ∗
        selectedRunCode c img eqD L γd γf (walLbN NR L γf) γB i0 (W64 0) γA ∗
        (∃ g : DataGB, ⌜gnAtB g γf⌝ ∗ bootClosed g.γb) ∗
        (walPinPend γf ∗ runPermitB γf) ∗ ∃ w0 : WalAbs, walBootPin γf w0 ∗ ⌜¬ Perennial.EtcdGrove.Skel.Model.walSyncedPos (walOf w0)⌝ ∗
        ∃ (g : DataGB) (WLb : Nat → IProp GF), dataStoreB c img eqD L g γd γf WLb := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hpin _ Hho Hpre
  iunfold backendHoBSel at Hho
  icases Hho with ⟨%γf1, %g, %x, %ρ, #Hbd, %hgn, #HDS, Hv, Hbh, #Hcl, %hi, #Hsw⟩
  iunfold PreDB at Hpre
  icases Hpre with ⟨%γf0, %g0, #Hbd0, %hgn0, Htok, Hpend, Hwb⟩
  ihave %heqf := bornPinD_agree γd γf1 γf0 $$ Hbd Hbd0
  subst heqf
  ihave %heqp := bornPinD_agree γd γf γf1 $$ Hpin Hbd
  subst heqp
  obtain rfl : g = g0 := gnAtB_agree hgn hgn0
  imodintro
  iexists dataKeepB c img eqD L g γd γf (walLbN NR L γf), dataTokB L g
  isplitr
  · ipureintro
    refine ⟨inferInstance, fun L' Q V' hQ => ?_⟩
    exact dataBorn_crashN_holds Q L L' V' c img eqD hcore g γd γf (SD γf)
      (walLbF (P := skelP) walOf γf) (nrBOf NR L γf) NR (NR' L')
      hQ (hSD γf) (hImg L') (hDet L') (hNR L')
  isplitr
  · iunfold dataKeepB; iframe HDS Hcl
  iframe Htok Hpend
  isplitl [Hv]
  · iunfold selectedRunCode
    iexists ρ, g, 0, x
    iframe HDS Hv Hsw
    ipureintro; exact ⟨hgn, hi, Nat.zero_le _⟩
  isplitr
  · iexists g; iframe Hcl; ipureintro; exact hgn
  icases Hwb with ⟨%w0, #Hb0, %hw0⟩
  iexists w0; iframe Hb0
  isplitr
  · ipureintro; exact hw0.2
  iexists g, _
  iexact HDS

/-- I-B, I-S, I-L. **Selected-owner fresh handover targeting `selectedActive` and `bootClosed`**:
combines `dataBorn_handoverAt_runCode_sel` with `bornMember c L γd` to emit
`selectedActive c img eqD L γd γf (walLbN NR L γf) γB i0 (W64 0) γA` plus
`∃ g, ⌜gnAtB g γf⌝ ∗ bootClosed g.γb` (keeping `floorNz γf` separate on fresh startup). -/
theorem dataBorn_handoverAt_sel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset)
    (hcore : crashCoreF.law (GF := GF))
    (NR : WalAbs → IProp GF) (NR' : GooseLocalGS GF → WalAbs → IProp GF)
    [∀ w, Persistent (NR w)] [∀ w, Timeless (NR w)] [∀ L' w', Persistent (NR' L' w')]
    (γd γf : GName) (bk : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (γA : ApplyNames) (γB : backend.BNames) (i0 : Fs.Ino)
    (SD : GName → Nat → IProp GF)
    (hSD : ∀ γf j, SD γf j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hImg : ∀ L' : GooseLocalGS GF, ⊢ □ (∀ i D, img L i D -∗ img L' i D))
    (hDet : ∀ L' : GooseLocalGS GF, ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝))
    (hNR : ∀ (L' : GooseLocalGS GF) (w w' : WalAbs),
      Skel.Model.walAbsCrashG (walOf w) (walOf w') → ⊢ □ (nrBOf NR L γf -∗ NR w ∗ NR' L' w')) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ bornPinD γd γf -∗ bornMember c L γd -∗ isDataStoreOB c img eqD L γd (walLbN NR L) -∗
      backendHoBSel c img eqD L γd bk Lk Ir cfg γA γB i0 (walLbN NR L) -∗
      PreDB L γd ={E}=∗
      ∃ (DS tokD : IProp GF),
        ⌜Persistent DS ∧
          ∀ (L' : GooseLocalGS GF) (Q : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist),
            (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
            dataStoreR_crashN.spec (skelK (GF := GF) c.γ.cl) γd (SD γf) (walLbF (P := skelP) walOf γf) NR (floorNz γf)
              DS tokD
              iprop((∃ R, dataInU L L' Q R c.dd V') ∗
                idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')))
              (fun w' d' => RestDBwFN c img eqD (NR' L') w' L' d')⌝ ∗
        DS ∗ tokD ∗
        selectedActive c img eqD L γd γf (walLbN NR L γf) γB i0 (W64 0) γA ∗
        (∃ g : DataGB, ⌜gnAtB g γf⌝ ∗ bootClosed g.γb) ∗
        (walPinPend γf ∗ runPermitB γf) ∗ ∃ w0 : WalAbs, walBootPin γf w0 ∗ ⌜¬ Perennial.EtcdGrove.Skel.Model.walSyncedPos (walOf w0)⌝ ∗
        ∃ (g : DataGB) (WLb : Nat → IProp GF), dataStoreB c img eqD L g γd γf WLb := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hpin #Hmem HO Hho Hpre
  imod dataBorn_handoverAt_runCode_sel c img eqD L E hcore NR NR' γd γf bk Lk Ir cfg γA γB i0
      SD hSD hImg hDet hNR $$ Hpin HO Hho Hpre
    with ⟨%DS, %tokD, %hDS, HDS, Htok, Hrc, #Hcl, Hpend, Hwb⟩
  imodintro
  iexists DS, tokD
  isplitr; · ipureintro; exact hDS
  iframe HDS Htok Hcl Hpend Hwb
  iunfold selectedActive
  iframe Hrc Hmem

end handoverSel

end Perennial.EtcdGrove.etcd_dist.Skel
