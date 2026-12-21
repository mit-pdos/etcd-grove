/- Lean-first. I-F, I-S, I-B. Finish the backend open once the database name is durable. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornRemove
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUBackendFx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFirstExistLaws

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)

section check
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Perennial.EtcdGrove.Robust (dataBkPath) in
/-- I-F, I-B. Check the backend name on code's share of the snapshot directory. The
result distinguishes an absent database from a present database with empty contents. -/
theorem bornExistHalf
    (hEx : bootstrapBackend.existHalfIff.law (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (js : Ino) (hs : NamesH)
    (odb : Option backend.Data) (D0 : backend.Data)
    (hname : hs.cur !! go!"db" = none ↔ odb = none)
    (hdata : odb = some D0 ∨ (odb = none ∧ D0 = ∅)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs ∗
      ⌜(b = false → D0 = ∅) ∧ (b = true → odb ≠ none)⌝ }} := by
  iintro %Φ Hp HΦ
  wp_apply (hEx (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs) $$ [Hp] as %b ⟨Hf, %hb⟩
  · iexact Hp
  iapply HΦ
  iframe Hf
  ipureintro
  have h := (hb (config.snapDirOf cfg.DataDir') go!"db" rfl (by unfold NameOk; decide)).trans hname
  constructor
  · intro hf
    rcases hdata with he | ⟨-, he⟩
    · exact absurd (he.symm.trans (h.mp hf)) (by simp)
    · exact he
  · intro ht hn
    exact Bool.noConfusion (ht.symm.trans (h.mpr hn))

open Perennial.EtcdGrove.Robust (dataBkPath) in
/-- I-F, I-B. Restart variant of `bornExistHalf`: when `odb = some D0`, `fileutil.Exist`
always returns `true` (`XE b := ⌜b = true⌝`). -/
theorem bornExistHalf_trueR
    (hEx : bootstrapBackend.existHalfIff.law (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (js : Ino) (hs : NamesH)
    (D0 : backend.Data)
    (hname : hs.cur !! go!"db" = none ↔ (some D0 : Option backend.Data) = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs ∗
      ⌜(b = false → D0 = ∅) ∧ (b = true → (some D0 : Option backend.Data) ≠ none)⌝ ∗ ⌜b = true⌝ }} := by
  iintro %Φ Hp HΦ
  wp_apply (hEx (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs) $$ [Hp] as %b ⟨Hf, %hb⟩
  · iexact Hp
  iapply HΦ
  iframe Hf
  have h := (hb (config.snapDirOf cfg.DataDir') go!"db" rfl (by unfold NameOk; decide)).trans hname
  have hbt : b = true := by
    cases b with
    | false => exact absurd (h.mp rfl) (by simp)
    | true => rfl
  isplitr
  · ipureintro
    refine ⟨fun hf => absurd (hf.symm.trans hbt) (by decide), fun _ => by simp⟩
  · ipureintro; exact hbt

end check

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

private theorem sync_handles_mask : (↑dataHNB : CoPset) ⊆ (⊤ : CoPset) \ ↑dataBN := by
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => dataBN_dataHNB q ⟨hn, hq⟩⟩

private theorem sync_dir_mask : (↑snapDirN : CoPset) ⊆ (⊤ : CoPset) \ ↑dataBN := by
  have h : (↑dataBN : CoPset) ## ↑snapDirN := by
    unfold dataBN snapDirN; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h q ⟨hn, hq⟩⟩

/-- I-S. The receipt about a held snapshot refers to the physical image in the directory. -/
private theorem sync_saved (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (d : DA)
    (eqD : backend.Data → backend.Data → Prop) (M : GMap w64 backend.Data) (E : GMap w64 Unit)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (hmap : ∀ (j : Nat) (D' : backend.Data), d.snaps !! j = some D' →
      ∃ (k : w64) (V : backend.Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some V ∧ eqD V D') :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ ([∗map] k ↦ V ∈ M, imgPinB (GF := GF) g k V) -∗ □ (∀ k, ⌜E !! k ≠ none⌝ → snapSaved c.γsd k) -∗
      [∗map] j ↦ D' ∈ d.snaps, ∃ (k : w64) (V : backend.Data),
        ⌜uint.nat k = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗ snapSaved c.γsd k ∗ imgPinB (GF := GF) g k V := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hp #Hs
  iapply (BigSepM.bigSepM_forall (Φ := fun (j : Nat) (D' : backend.Data) =>
    iprop(∃ (k : w64) (V : backend.Data),
      ⌜uint.nat k = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗ snapSaved c.γsd k ∗ imgPinB (GF := GF) g k V))).2
  iintro %j %D' %hj
  obtain ⟨k, V, hk, he, hm, hv⟩ := hmap j D' hj
  iexists k, V
  isplitr; · ipureintro; exact ⟨hk, fun D0 h => htrans _ _ _ h hv⟩
  isplitr; · iapply Hs $$ %k %he
  iapply (BigSepM.bigSepM_lookup (Φ := fun (k : w64) (V : backend.Data) =>
    imgPinB (GF := GF) g k V) hm) $$ Hp

/-- I-S, I-B. One registry access reads the directory's image pins and registers both crash handles. -/
private theorem sync_register [FsNoErrAll] (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (L : GooseLocalGS GF) (g : DataGB) (γf : GName) (WLb : Nat → IProp GF) (R : Roots)
    (M : GMap w64 backend.Data) (E : GMap w64 Unit) (r : GName × Ino × Option Nat × GName) (γB : BNames) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataHandB c img L γf WLb g -∗ Robust.dataPin g.γR R -∗ ([∗map] k ↦ V ∈ M, imgPinB (GF := GF) g k V) -∗
      runHBAt c L γf g.γb r γB -∗ £ 1 -∗
      snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True)) (rmLiveB γf WLb) M E
        ={⊤ \ ↑dataBN}=∗
      tmpCell (atCtxD L) (config.snapDirOf c.dd) ∗
      Robust.dataPinK g.γK (runOpenKeyB r) ∗ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
      ∃ γk γl γh : GName, Robust.dataPinK g.γS (γk, γl, γh) ∗ token γk := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hhand #HpR #Hpins #Hrun Hlc Hraw
  iunfold dataHandB at Hhand
  icases Hhand with ⟨#Hrest, #Hinv⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, -, -, %R0, %M0, #HpR0, #HpM0, #Hsh, #Himgs⟩
  ihave %eR := dataPin_agreeB g.γR R R0 $$ HpR HpR0
  subst eR
  imod inv_acc sync_handles_mask $$ Hinv with ⟨Hrb, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hrb with Hrb
  iunfold dataHBB at Hrb
  icases Hrb with ⟨HrI, HrO, HrK, HrS⟩
  icases imgPinsB_read img L g M $$ [HrI Hpins] with ⟨Hrd, #Himg⟩
  · iunfold imgRdB
    iframe HrI Hpins
    iintro !>
    iexists M0
    iframe HpM0 Himgs
  iunfold imgRdB at Hrd
  icases Hrd with ⟨HrI, -⟩
  ihave Hraw := (snapCrash.snapDirRawM_imgSplit R (config.snapDirOf c.dd) c.γsd (img L) (rmLiveB γf WLb) M E).2
    $$ [Hraw]
  · iframe Hraw Himg
  ihave Hraw := snapCrash.snapDirRawM_monoRm R (config.snapDirOf c.dd) c.γsd (img L) (rmLiveB γf WLb)
    (rmTB γf WLb) M E $$ [] Hraw
  · iintro !> %k Hrm; iunfold rmTB; ileft; iexact Hrm
  ihave Hraw := (snapCrash.snapDirRaw_iff_M R (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb)).2 $$ [Hraw]
  · iexists M, E; iexact Hraw
  imod snapCrash.snapDirRaw_alloc (atCtxD L) R (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) _
    $$ Hraw Hos Hsh with ⟨Hkeep, Hpre⟩
  iunfold snapDirKeepR at Hkeep
  icases Hkeep with ⟨%γk, %γl, %γh, #Hsi, Htk, #Hacc⟩
  imod Robust.dataReg_add g.γS (dirHB c img L γf WLb) (γk, γl, γh) $$ [HrS] with ⟨HrS, #Hps⟩
  · iframe HrS; iunfold dirHB; iframe Hsi Hacc
  imod Robust.dataReg_add g.γK (runSlotB c L γf g.γb) (runOpenKeyB r) $$ [HrK] with ⟨HrK, #Hpk⟩
  · iframe HrK
    isimp only [runSlotB, runOpenKeyB, runHB]
    iexists γB
    iunfold runHBAt at Hrun
    iexact Hrun
  imod Hclose $$ [HrI HrO HrK HrS] with -
  · inext; iunfold dataHBB; iframe HrI HrO HrK HrS
  imod snapDirPre_open _ _ _ _ _ _ sync_dir_mask
    (by unfold snapTmpN dataBN snapDirN; exact ndot_sub_diff2 _ _ _ (by decide) (by decide))
    (by unfold Fs.osShN dataBN snapDirN; exact ndot_sub_diff2 _ _ _ (by decide) (by decide)) $$ Hpre
    with ⟨#Hdir, Htmp⟩
  imodintro
  iframe Htmp Hpk Hdir
  iexists γk, γl, γh
  iframe Hps Htk

/-- I-F. An existing name cannot be lost. A created name needs the caller's committed bound. -/
private theorem sync_durable (L : GooseLocalGS GF) (js i : Ino) (hs : NamesH) (nl n : Nat)
    (odb : Option backend.Data) (hp : dbPendB js hs nl (some i) (n = 0 ∧ odb = none)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ commitLbOr L nl -∗ (nameCrash (hG := ⟨G, atCtxD L⟩) hs js go!"db" (durNamed i) ∨ ⌜odb ≠ none⌝) -∗
      ∃ m, ⌜CrashLeaves hs js go!"db" (durNamed i) m⌝ ∗ commitLbOr L m := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hl (#Hdur | %hne)
  · iunfold nameCrash at Hdur
    icases Hdur with ⟨%m, #Hlb, %hc⟩
    iexists m
    isplitr; · ipureintro; exact hc
    iunfold commitLbOr; iright; iexact Hlb
  iexists nl
  iframe Hl
  ipureintro
  intro K hK
  rcases hp K (fun y e E hm hy => hK (y, e, E) hm hy) with h | h
  · exact h
  · exact absurd h.1.2 hne

set_option maxHeartbeats 1800000 in
/-- I-F, I-S, I-B. The completed open and the code view name the same directory, token and cap.
The store retains its half of the database name through the transition. -/
theorem bornROpen_run (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (js i : Ino) (γo γc : GName) (p : Option Nat)
    (odb : Option backend.Data) (D : backend.Data) (γB : BNames) (hs : NamesH)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C) (hi : hs.cur !! go!"db" = some (.file i))
    (hpre : bkPreImageU D) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb) -∗
      ghostVar g.γpv (1 : Qp).half (p, some D) -∗ runHBAt c L γf g.γb (γo, i, p, γc) γB -∗ £ 1 -∗
      osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs -∗
      (nameCrash (hG := ⟨G, atCtxD L⟩) hs js go!"db" (durNamed i) ∨ ⌜odb ≠ none⌝) -∗ |NC={⊤}=>
      tmpCell (atCtxD L) (config.snapDirOf c.dd) ∗
      (osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
       monoNatLbOwn γf (uint.nat (metaIdx D)) ∗ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
       Robust.dataPinK g.γK (runOpenKeyB (γo, i, p, γc)) ∗ ghostVar g.γv (1 : Qp).half (BornPh.run (uint.nat (metaIdx D)) (γo, i, p, γc))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hs Hv Hpv #Hrun Hlc Hcode Hdur Hnc
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, %hstore, #Hhand, -⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := hstore.2.1
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  ihave Hacc := inv_nc_acc (P := dataRepB c eqD L g γd γf WLb)
    (Q := token g.γt) (E := ⊤) (N := dataBN) (by simp) $$ Hinv
  imod Hacc $$ Hnc with ⟨Hnc, >Hi, Hclose⟩
  iunfold dataRepB at Hi
  icases Hi with ⟨%d, Hd, Hl1, Hl2, Hpv', Hrec, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  icases ghostVar_agree g.γpv _ _ _ _ $$ Hpv Hpv' with %hpv
  obtain ⟨rfl, hD⟩ := Prod.mk.inj hpv
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst] at Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨%hpr, %R, %jd, %jm, %js0, %i0, %hd, %hm, %hs0, %D0, %M, %E, %γo0, %γc0, %nl,
    %hf, #HpR, #Hpins, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Htm, Hsc, Hdbn, #Hnl, -, Htok, Hc1, Hc2, Hc3,
    #Hfl, -, Hraw, Hfr, Hroot⟩
  obtain ⟨hR, hown, hpend, hdb, hi0, hmap, ejs, eo, ec, -, hn1⟩ := hf
  subst js0; subst γo0; subst γc0
  ihave %eh := osNames_agree (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) hs0 hs $$ Hdbn Hcode
  subst hs0
  rw [hi] at hi0
  cases hi0
  -- (I-S; codex-1 #92 7681996502, WAL lead 82) the `ropen` arm's receipt is on the cap; a pre-image has index 0, so
  -- the running row's floor receipt is the floor's lower bound at 0
  have hD0 : uint.nat (metaIdx D) = 0 := by rw [bkPreImageU_metaIdx hpre]; rfl
  imod monoNatLbOwn_0 (GF := GF) γf with #H0
  ihave #Hfloor : monoNatLbOwn γf (uint.nat (metaIdx D)) $$ []
  · rw [hD0]; iexact H0
  ihave #Hfl' : □ (∀ D0 : backend.Data, ⌜d.db = some D0⌝ → monoNatLbOwn γf (uint.nat (metaIdx D0))) $$ []
  · iintro !> %D1 %h1
    rw [hD.symm] at h1; cases h1; iexact Hfloor
  icases sync_durable L js i hs nl n odb hpend $$ Hnl Hdur with ⟨%m, %hdur, #Hlb⟩
  icases snapCrash.snapDirRawM_savedE R (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True))
    (rmLiveB γf WLb) M E $$ Hraw with ⟨Hraw, #Hsaved⟩
  ihave #Hsn := sync_saved c L g d eqD M E htrans hmap $$ Hpins Hsaved
  imod sync_register (G := G) c img L g γf WLb R M E (γo, i, d.prov, γc) γB
    $$ Hhand HpR Hpins Hrun Hlc Hraw with ⟨Htmp, #Hpk, #Hdir, %γk, %γl, %γh, #Hps, Htk⟩
  have eD : D0 = D := Option.some.inj (hdb.symm.trans hD.symm)
  subst D0
  icases (osNames_halvesB L jm (.except [go!"snap"]) hm).1 $$ Hcm with ⟨Hcm, Hcm'⟩
  imod ghostVar_update_halves (BornPh.run (uint.nat (metaIdx D)) (γo, i, d.prov, γc)) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imod Hclose $$ [Hd Hl1 Hl2 Hpv Hpv' Hrec Hn Hpf Hv' Htr Hcd Htd Hcm Hcm' Htm Hsc Hdbn Htok Htk Hc1 Hc2 Hc3 Hfr Hroot] with -
  · inext
    iunfold dataRepB
    iexists d
    iframe Hd Hl1 Hl2 Hpv' Hrec
    iexists n
    iframe Hn Hpf
    iexists (BornPh.run (uint.nat (metaIdx D)) (γo, i, d.prov, γc))
    iframe Hv'
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst]
    iframe Htr
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
    iframe Hsn Hfl'
    isplitr; · ipureintro; exact ⟨hpr.1, hpr.2, (fun _ h => by cases h), by simp [hpr.2]⟩
    iexists R, jd, jm, js, i, hd, hm, hs, γo, γk, γl, γh, γc, m
    isimp only [runMemberRest, hpr.2, runDbB, runLendB, lendBB]
    isimp only [runFileB, runTokenB, runOpenedB]
    ihave Hpin : runPinB g γo i d.prov γc $$ []
    · iunfold runPinB; ileft; iexact Hpk
    iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hcm' Htm Hsc Hdbn Hlb Hpin Hps Htok Htk Hc1 Hc2 Hc3 Hroot
    isplitr; · ipureintro; exact ⟨hR, hown, hdur, hi, trivial, fun h => hn1 h hpre⟩
    iframe Hfr
    iexists (d.prov, some D); iexact Hpv
  imodintro
  iframe Htmp Hnc Hcode Hfloor Hdir Hpk
  iexact Hv

/-- I-F. Normalize the two return paths without discarding the code's path share. -/
private theorem sync_name [FsNoErrAll] (sd : GoString) (L : GooseLocalGS GF) (js i : Ino) (odb : Option backend.Data) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    iprop(onFs (nameAtFQJD (child sd go!"db") srvRowShare i js) ∨
      (⌜odb ≠ none⌝ ∗ onFs (nameAtFQJ (child sd go!"db") srvRowShare i js))) ⊢
    iprop(∃ hs : NamesH, ⌜hs.cur !! go!"db" = some (.file i)⌝ ∗
      osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
      (nameCrash (hG := ⟨G, atCtxD L⟩) hs js go!"db" (durNamed i) ∨ ⌜odb ≠ none⌝) ∗
      (osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs -∗
        onFs (nameAtFQJ (child sd go!"db") srvRowShare i js))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  simp only [onFs_eq, nameAtFQJD, nameAtFQJ, srvRowShare]
  iintro (⟨%R, %d, %b, %dq, %qc, %hs, %hp, #Ho, #Hsh, Hp, Hc, Hn, #Hd⟩ |
    ⟨%hne, %R, %d, %b, %dq, %qc, %hs, %hp, #Ho, #Hsh, Hp, Hc, Hn⟩)
  all_goals
    have hb : b = go!"db" := by
      have h := congrArg baseOf hp.1.symm
      rwa [Fs.baseOf_child' _ _ hp.2.1, Fs.baseOf_child' _ _ (by unfold NameOk; decide)] at h
    subst b
    iexists hs
    isplitr; · ipureintro; exact hp.2.2.1
    iframe Hn
    isplitr
    · first | (ileft; iexact Hd) | (iright; ipureintro; exact hne)
    iintro Hn
    iexists R, d, go!"db", dq, qc, hs
    iframe Ho Hsh Hp Hc Hn
    ipureintro; exact hp

/-- I-B, I-F, I-S. The create path supplies a directory sync. The existing file path
can keep the earlier durable name. Return the caller's share for the backend path. -/
theorem bornROpen_runName_ticket (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (js i : Ino) (γo γc : GName) (p : Option Nat)
    (odb : Option backend.Data) (D : backend.Data) (γB : BNames) (sd : GoString)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C) (hpre : bkPreImageU D) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb) -∗
      ghostVar g.γpv (1 : Qp).half (p, some D) -∗ runHBAt c L γf g.γb (γo, i, p, γc) γB -∗ £ 1 -∗
      (onFs (nameAtFQJD (child sd go!"db") srvRowShare i js) ∨
        (⌜odb ≠ none⌝ ∗ onFs (nameAtFQJ (child sd go!"db") srvRowShare i js))) -∗ |NC={⊤}=>
      tmpCell (atCtxD L) (config.snapDirOf c.dd) ∗
      (onFs (nameAtFQJ (child sd go!"db") srvRowShare i js) ∗
       monoNatLbOwn γf (uint.nat (metaIdx D)) ∗ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
       Robust.dataPinK g.γK (runOpenKeyB (γo, i, p, γc)) ∗ ghostVar g.γv (1 : Qp).half (BornPh.run (uint.nat (metaIdx D)) (γo, i, p, γc))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hs Hv Hpv #Hrun Hlc Hname Hnc
  ihave #Hs' := Hs
  iunfold dataStoreB at Hs'
  icases Hs' with ⟨-, %hstore, -⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := hstore.2.1
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  icases sync_name sd L js i odb $$ Hname with ⟨%hs, %hi, Hn, Hdur, Hback⟩
  imod bornROpen_run c img eqD L g γd γf WLb js i γo γc p odb D γB hs htrans hi hpre
    $$ Hs Hv Hpv Hrun Hlc Hn Hdur Hnc with ⟨Hnc, Htmp, Hn, Hrest⟩
  imodintro
  iframe Htmp Hnc Hrest
  iapply Hback $$ Hn

/-- Projection for callers without a defragmentation cell. -/
theorem bornROpen_runName (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (js i : Ino) (γo γc : GName) (p : Option Nat)
    (odb : Option backend.Data) (D : backend.Data) (γB : BNames) (sd : GoString)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C) (hpre : bkPreImageU D) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb) -∗
      ghostVar g.γpv (1 : Qp).half (p, some D) -∗ runHBAt c L γf g.γb (γo, i, p, γc) γB -∗ £ 1 -∗
      (onFs (nameAtFQJD (child sd go!"db") srvRowShare i js) ∨
        (⌜odb ≠ none⌝ ∗ onFs (nameAtFQJ (child sd go!"db") srvRowShare i js))) -∗ |NC={⊤}=>
      (onFs (nameAtFQJ (child sd go!"db") srvRowShare i js) ∗
       monoNatLbOwn γf (uint.nat (metaIdx D)) ∗ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
       Robust.dataPinK g.γK (runOpenKeyB (γo, i, p, γc)) ∗ ghostVar g.γv (1 : Qp).half (BornPh.run (uint.nat (metaIdx D)) (γo, i, p, γc))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hs Hv Hpv Hrun Hlc Hname Hnc
  imod bornROpen_runName_ticket c img eqD L g γd γf WLb js i γo γc p odb D γB sd htrans hpre
    $$ Hs Hv Hpv Hrun Hlc Hname Hnc with ⟨Hnc, -, Hrest⟩
  imodintro
  iframe Hnc Hrest

set_option maxHeartbeats 1800000 in
/-- I-F, I-S, I-B. (agy-1's restart variant of `bornROpen_run`, robust-int r21 `6e0ae835a35`, at codex-1's
correction #92 7682113143, WAL lead 88) `bootClosed g.γb` (`3 ≤ n`) rules out `n = 1` without `bkPreImageU D`, and the
`ropen` row's receipt past the boot (the open's raise, `bornOpen_floor`) is the running row's floor receipt. -/
theorem bornROpen_run_closed (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (js i : Ino) (γo γc : GName) (p : Option Nat)
    (odb : Option backend.Data) (D : backend.Data) (γB : BNames) (hs : NamesH)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C) (hi : hs.cur !! go!"db" = some (.file i)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ bootClosed g.γb -∗ ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb) -∗
      ghostVar g.γpv (1 : Qp).half (p, some D) -∗ runHBAt c L γf g.γb (γo, i, p, γc) γB -∗ £ 1 -∗
      osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs -∗
      (nameCrash (hG := ⟨G, atCtxD L⟩) hs js go!"db" (durNamed i) ∨ ⌜odb ≠ none⌝) -∗ |NC={⊤}=>
      tmpCell (atCtxD L) (config.snapDirOf c.dd) ∗
      (osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
       monoNatLbOwn γf (uint.nat (metaIdx D)) ∗ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
       Robust.dataPinK g.γK (runOpenKeyB (γo, i, p, γc)) ∗ ghostVar g.γv (1 : Qp).half (BornPh.run (uint.nat (metaIdx D)) (γo, i, p, γc))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hs #Hcl Hv Hpv #Hrun Hlc Hcode Hdur Hnc
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, %hstore, #Hhand, -⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := hstore.2.1
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  ihave Hacc := inv_nc_acc (P := dataRepB c eqD L g γd γf WLb)
    (Q := token g.γt) (E := ⊤) (N := dataBN) (by simp) $$ Hinv
  imod Hacc $$ Hnc with ⟨Hnc, >Hi, Hclose⟩
  iunfold dataRepB at Hi
  icases Hi with ⟨%d, Hd, Hl1, Hl2, Hpv', Hrec, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  icases ghostVar_agree g.γpv _ _ _ _ $$ Hpv Hpv' with %hpv
  obtain ⟨rfl, hD⟩ := Prod.mk.inj hpv
  iunfold bootClosed at Hcl
  ihave %h3 := monoNatLbOwn_valid g.γb (1 : Qp).half n 3 $$ Hn Hcl
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst] at Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨%hpr, %R, %jd, %jm, %js0, %i0, %hd, %hm, %hs0, %D0, %M, %E, %γo0, %γc0, %nl,
    %hf, #HpR, #Hpins, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Htm, Hsc, Hdbn, #Hnl, -, Htok, Hc1, Hc2, Hc3,
    -, #Hfl3, Hraw, Hfr, Hroot⟩
  obtain ⟨hR, hown, hpend, hdb, hi0, hmap, ejs, eo, ec, -, hn1⟩ := hf
  subst js0; subst γo0; subst γc0
  ihave %eh := osNames_agree (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) hs0 hs $$ Hdbn Hcode
  subst hs0
  rw [hi] at hi0
  cases hi0
  -- (I-S; codex-1 #92 7682113143, WAL lead 88) past the boot the `ropen` row holds the raised floor's receipt
  ihave #Hfl' : □ (∀ D0 : backend.Data, ⌜d.db = some D0⌝ → monoNatLbOwn γf (uint.nat (metaIdx D0))) $$ []
  · iintro !> %D1 %h1
    ihave H := Hfl3 $$ %h3.2 %D1 %h1
    iexact H
  ihave #Hfloor := Hfl' $$ %D %hD.symm
  icases sync_durable L js i hs nl n odb hpend $$ Hnl Hdur with ⟨%m, %hdur, #Hlb⟩
  icases snapCrash.snapDirRawM_savedE R (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True))
    (rmLiveB γf WLb) M E $$ Hraw with ⟨Hraw, #Hsaved⟩
  ihave #Hsn := sync_saved c L g d eqD M E htrans hmap $$ Hpins Hsaved
  imod sync_register (G := G) c img L g γf WLb R M E (γo, i, d.prov, γc) γB
    $$ Hhand HpR Hpins Hrun Hlc Hraw with ⟨Htmp, #Hpk, #Hdir, %γk, %γl, %γh, #Hps, Htk⟩
  have eD : D0 = D := Option.some.inj (hdb.symm.trans hD.symm)
  subst D0
  icases (osNames_halvesB L jm (.except [go!"snap"]) hm).1 $$ Hcm with ⟨Hcm, Hcm'⟩
  imod ghostVar_update_halves (BornPh.run (uint.nat (metaIdx D)) (γo, i, d.prov, γc)) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imod Hclose $$ [Hd Hl1 Hl2 Hpv Hpv' Hrec Hn Hpf Hv' Htr Hcd Htd Hcm Hcm' Htm Hsc Hdbn Htok Htk Hc1 Hc2 Hc3 Hfr Hroot] with -
  · inext
    iunfold dataRepB
    iexists d
    iframe Hd Hl1 Hl2 Hpv' Hrec
    iexists n
    iframe Hn Hpf
    iexists (BornPh.run (uint.nat (metaIdx D)) (γo, i, d.prov, γc))
    iframe Hv'
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst]
    iframe Htr
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
    iframe Hsn Hfl'
    isplitr; · ipureintro; exact ⟨hpr.1, hpr.2, (fun _ h => by cases h), by simp [hpr.2]⟩
    iexists R, jd, jm, js, i, hd, hm, hs, γo, γk, γl, γh, γc, m
    isimp only [runMemberRest, hpr.2, runDbB, runLendB, lendBB]
    isimp only [runFileB, runTokenB, runOpenedB]
    ihave Hpin : runPinB g γo i d.prov γc $$ []
    · iunfold runPinB; ileft; iexact Hpk
    iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hcm' Htm Hsc Hdbn Hlb Hpin Hps Htok Htk Hc1 Hc2 Hc3 Hroot
    isplitr; · ipureintro; exact ⟨hR, hown, hdur, hi, trivial, fun h => by have := h3.2; omega⟩
    iframe Hfr
    iexists (d.prov, some D); iexact Hpv
  imodintro
  iframe Htmp Hnc Hcode Hfloor Hdir Hpk
  iexact Hv

/-- I-B, I-F, I-S. (agy-1's restart variant of `bornROpen_runName`, robust-int r21, WAL lead 88) using
`bootClosed g.γb`. -/
theorem bornROpen_runName_closed_ticket (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (js i : Ino) (γo γc : GName) (p : Option Nat)
    (odb : Option backend.Data) (D : backend.Data) (γB : BNames) (sd : GoString)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ bootClosed g.γb -∗ ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb) -∗
      ghostVar g.γpv (1 : Qp).half (p, some D) -∗ runHBAt c L γf g.γb (γo, i, p, γc) γB -∗ £ 1 -∗
      (onFs (nameAtFQJD (child sd go!"db") srvRowShare i js) ∨
        (⌜odb ≠ none⌝ ∗ onFs (nameAtFQJ (child sd go!"db") srvRowShare i js))) -∗ |NC={⊤}=>
      tmpCell (atCtxD L) (config.snapDirOf c.dd) ∗
      (onFs (nameAtFQJ (child sd go!"db") srvRowShare i js) ∗
       monoNatLbOwn γf (uint.nat (metaIdx D)) ∗ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
       Robust.dataPinK g.γK (runOpenKeyB (γo, i, p, γc)) ∗ ghostVar g.γv (1 : Qp).half (BornPh.run (uint.nat (metaIdx D)) (γo, i, p, γc))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hs #Hcl Hv Hpv #Hrun Hlc Hname Hnc
  ihave #Hs' := Hs
  iunfold dataStoreB at Hs'
  icases Hs' with ⟨-, %hstore, -⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := hstore.2.1
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  icases sync_name sd L js i odb $$ Hname with ⟨%hs, %hi, Hn, Hdur, Hback⟩
  imod bornROpen_run_closed c img eqD L g γd γf WLb js i γo γc p odb D γB hs htrans hi
    $$ Hs Hcl Hv Hpv Hrun Hlc Hn Hdur Hnc with ⟨Hnc, Htmp, Hn, Hrest⟩
  imodintro
  iframe Htmp Hnc Hrest
  iapply Hback $$ Hn

/-- Projection for callers without a defragmentation cell. -/
theorem bornROpen_runName_closed (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (js i : Ino) (γo γc : GName) (p : Option Nat)
    (odb : Option backend.Data) (D : backend.Data) (γB : BNames) (sd : GoString)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ bootClosed g.γb -∗ ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb) -∗
      ghostVar g.γpv (1 : Qp).half (p, some D) -∗ runHBAt c L γf g.γb (γo, i, p, γc) γB -∗ £ 1 -∗
      (onFs (nameAtFQJD (child sd go!"db") srvRowShare i js) ∨
        (⌜odb ≠ none⌝ ∗ onFs (nameAtFQJ (child sd go!"db") srvRowShare i js))) -∗ |NC={⊤}=>
      (onFs (nameAtFQJ (child sd go!"db") srvRowShare i js) ∗
       monoNatLbOwn γf (uint.nat (metaIdx D)) ∗ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
       Robust.dataPinK g.γK (runOpenKeyB (γo, i, p, γc)) ∗ ghostVar g.γv (1 : Qp).half (BornPh.run (uint.nat (metaIdx D)) (γo, i, p, γc))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hs Hcl Hv Hpv Hrun Hlc Hname Hnc
  imod bornROpen_runName_closed_ticket c img eqD L g γd γf WLb js i γo γc p odb D γB sd htrans
    $$ Hs Hcl Hv Hpv Hrun Hlc Hname Hnc with ⟨Hnc, -, Hrest⟩
  imodintro
  iframe Hnc Hrest

end Perennial.EtcdGrove.etcd_dist.Skel
