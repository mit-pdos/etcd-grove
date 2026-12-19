/- Lean-first (no Rocq counterpart).

**Milestone 1, row D7: the data part of `FreshSpecs.alloc`** (`skel/FacadeFresh.lean`; etcd-grove-d4 hSC, 2026-12-11).
From the data directory at rest (`RestDU`: `dataIdleFresh` at the machine's roots, the data root's rights `dataRootU`,
the request-id prefix's invariant), the boot-stage data store (`DataU.lean`) allocated at `first`, at a name `γd` that
carries the generation's names (`gnAt`, `dataAbsU_alloc_at`: the names first, then `γd`), with the abstract state's
client half, the store, its persistent part, and the pre-handover token (`PreDU`).

The port of `Robust.dataBootF` (arms 1-2 of `dataIdleFresh`: no `member/snap`; the whole call permission) and
`Robust.dataBootF_snapLeft` (arm 3: a crashed first start's `member/snap`, the spine; the snapshot directory's invariant
allocated from the raw directory, `snapDirRaw_alloc`), without the overlay (no lifecycle, floor, take tokens, payload
pair, `DataCl`, birth marks). The mismatched cases (the whole permission beside arm 3, the spine beside arms 1-2) are
refuted (`osCallPerm_one_excl`, `dataSpine_excl`).

Premises: `↑Fs.osShN ⊆ E` (the spine's refutation opens the shared mode; finding sent to the lead: `alloc`'s `∀ E` is
too strong, its one use is at `⊤ \ ↑memberRobustN`), the file system's configuration (`theFs GF = some _`, for the
snapshot directory's allocation, as `dataIdleFresh_crash3`), and the member's data names' well-formedness.

Defs tier: a ghost-only lemma (no Go spec). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataBootF

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (DataPh DataView DataO dataDirs dataDbFirst dataSnapsB dataView dataPin dataPinNone
  dataReg pinSlot dataRowC dataN dataHN atCtxD)

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- A probe name's leftover: its shape, and its file whole (`WalFs.tmpEnt`). -/
theorem touchLeft_tmp [hG : HeapGS HasLC.hasLC GF] (h : NamesH) :
    touchLeft (GF := GF) h ⊢ ⌜touchP (fun b => h.cur !! b)⌝ ∗ WalFs.tmpEnt (h.cur !! go!".touch") := by
  unfold touchLeft
  iintro (%h0 | ⟨%i, %hi, Hf⟩)
  · rw [h0]
    simp only [WalFs.tmpEnt]
    isplitr; · ipureintro; exact .inl h0
    iempintro
  · rw [hi]
    simp only [WalFs.tmpEnt]
    isplitr; · ipureintro; exact .inr ⟨i, hi⟩
    iexact Hf

/-- A probe leftover's shape, kept. -/
theorem touchLeft_pure [hG : HeapGS HasLC.hasLC GF] (h : NamesH) :
    touchLeft (GF := GF) h ⊢ ⌜touchP (fun b => h.cur !! b)⌝ ∗ touchLeft h := by
  unfold touchLeft
  iintro (%h0 | ⟨%i, %hi, Hf⟩)
  · isplitr; · ipureintro; exact .inl h0
    ileft; ipureintro; exact h0
  · isplitr; · ipureintro; exact .inr ⟨i, hi⟩
    iright; iexists i; iframe Hf; ipureintro; exact hi

/-- **The data store allocated at `first`** (row D7's core, at the program's local context `atCtxD L`): see the file
header. The output's last part is `PreDU`'s content. -/
theorem dataAllocU_core (c : DataNU) (img : w64 → backend.Data → IProp GF) (L : GooseLocalGS GF) (d : DA) (E : CoPset)
    (hE : ↑osShN ⊆ E) (hfs : ∃ cx, theFs GF = some cx)
    (hc : c.dd ≠ c.rw ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096) (hdf : Fs.DirFits c.dd) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ RestDUi c img L d ={E}=∗ ∃ γd : GName, dataAbsU γd (1 : Qp).half d ∗ isDataStoreU c img γd ∗
        dataInvU c img γd ∗ ∃ g : DataGU, ⌜gnAt g γd⌝ ∗ token g.γpre ∗ preFinG g.γpf := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  have hne : Fs.FsNoErr := by
    obtain ⟨Sio, hi, hp, h1, h2⟩ := nec.ok
    exact ⟨Sio, hi, h1, h2, hp⟩
  obtain ⟨hrw, hclean, hlen⟩ := hc
  iintro HR
  iunfold RestDUi at HR
  icases HR with ⟨%hd, ⟨%R, Hidle, Hroot⟩, #Hpfx⟩
  obtain ⟨hpend, hsnaps, hren, hprov, hdbB⟩ := hd
  have hok : dataAbsOkU d := by
    refine ⟨fun D hD => ?_, hsnaps, hren, hprov⟩
    rcases hD with hD | hD
    · exact hdbB D hD
    · rw [hpend] at hD; cases hD
  iunfold dataRootU at Hroot
  icases Hroot with ⟨#Hos, #Hab, #Hsi, %jd0, Hp0, Hcs⟩
  iunfold dataIdleU at Hidle
  simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd]
  icases Hidle with ⟨%jd, %h, %blank, %hj, %hn, Ht, Hidle⟩
  obtain ⟨hjd, hsd⟩ := hj
  have hjd' : (c.dd, jd) ∈ R := hjd
  -- the root's path is the idle's
  imod osPathS_root (L := atCtxD L) R c.dd jd DFrac.discard hjd' hE $$ Hsi with Hpd
  ihave %hj0 := osPathS_agree (L := atCtxD L) R c.dd _ _ jd0 jd $$ Hp0 Hpd
  subst hj0
  -- common names
  imod dghostVar_alloc (GF := GF) (none : Option Ino) with ⟨%γk, Hk⟩
  icases dghostVar_split γk (none : Option Ino) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) $$ [Hk]
    with ⟨Hk1, Hk2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hk
  imod dghostVar_alloc (GF := GF) (none : Option GName) with ⟨%γps, Hps⟩
  -- `Finalize`'s one-shot, pending (D3-16; I-F: `Finalize` has not run)
  imod dghostVar_alloc (GF := GF) false with ⟨%γpf, Hpf⟩
  imod Robust.dataReg_alloc (GF := GF) (recHandleU (GF := GF) γpf) with ⟨%γpr, Hpr⟩
  imod Robust.dataReg_alloc (GF := GF) (bkHandleU (GF := GF) γpf) with ⟨%γpk, Hpk⟩
  imod token_alloc (GF := GF) with ⟨%γpre, Hpre⟩
  imod token_alloc (GF := GF) with ⟨%γct, Hct⟩
  imod token_alloc (GF := GF) with ⟨%γcq, Hcq⟩
  imod ghostVar_alloc (GF := GF) ((false, none) : Bool × Option (GName × GName)) with ⟨%γfin, Hfin⟩
  imod saved_pred_alloc (GF := GF) (fun p : backend.Data × backend.Data => ICp (GF := GF) γpf p.1 p.2) DFrac.discard
    DFrac.valid_discard with ⟨%γgic, #Hgic⟩
  imod saved_pred_alloc (GF := GF) (Outp (GF := GF) γpf) DFrac.discard DFrac.valid_discard with ⟨%γgout, #Hgout⟩
  -- the snapshot removal counter at 0, half in the body and half in code (I-S)
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γrm, Hrm, -⟩
  icases ((monoNatAuthOwn_fractional (GF := GF) γrm 0).fractional (1 : Qp).half (1 : Qp).half).1 $$ [Hrm]
    with ⟨Hrm1, Hrm2⟩
  · rw [Qp.half_add_half]; iexact Hrm
  -- `removeBackendDurably`'s window flag at `false`, half in the body and half in code (D3-9)
  imod ghostVar_alloc (GF := GF) false with ⟨%γwin, Hwin⟩
  icases ghostVar_split_half γwin (1 : Qp) false $$ Hwin with ⟨Hwin1, Hwin2⟩
  icases Hcs with (Hcp | ⟨%js0, #Hsp0⟩)
  · -- the whole call permission: arms 1-2 (arm 3 holds a share of it)
    ihave Hrows : iprop(∃ (cd : DirCl) (ms : DataSub), ⌜Robust.dataLeftHA jd0 cd ms 0 false ∧
        Robust.dataMsTie jd0 cd ms ∧ Robust.DataSub.snapMade ms = false ∧ d.db.getD ∅ = ∅⌝ ∗
        cd.own jd0 (1 : Qp).half ∗ Robust.dataSubRowA false (1 : Qp).half (1 : Qp).half ms ∗
        dataRowC ((jd0, cd, ms, ∅) : Ino × DirCl × DataSub × backend.Data) ∗
        osCallPerm (L := atCtxD L) (callKey R c.dd) 1 ∗ ghostMapAuth c.γsd 1 (∅ : GMap w64 Unit) ∗
        WalFs.tmpEnt (cd.val jd0 (fun _ => True) go!".touch") ∗ dataMTouchU ms) $$ [Hidle Hcp Ht]
    · icases touchLeft_tmp h $$ Ht with ⟨%ht, Htt⟩
      have et : (DirCl.whole h).val jd0 (fun _ => True) go!".touch" = h.cur !! go!".touch" := by
        simp only [DirCl.val]; exact hsd _ _
      icases Hidle with (⟨Hd, %hm0, Ha⟩ | ⟨%jm, %hm, %hjm, Hmi⟩)
      · obtain ⟨hm0, rfl, hdb0⟩ := hm0
        icases osNames_halves jd0 _ h $$ Hd with ⟨Hd1, Hd2⟩
        iexists DirCl.whole h, none
        isplitr
        · ipureintro
          refine ⟨fun K _ => ?_, (fun _ _ _ hx => nomatch hx), rfl, hdb0⟩
          have e1 : (DirCl.whole h).val jd0 K = fun b => h.cur !! b := funext (hsd K)
          unfold Robust.dataLeftPA; rw [e1]
          exact ⟨fun b hb => hn b hb, ht, .inl ⟨hm0, rfl⟩⟩
        isplitl [Hd1]
        · iapply (DirCl.own_whole jd0 _ h).2; iexact Hd1
        isplitr
        · simp only [Robust.dataSubRowA]; ipureintro; trivial
        isplitl [Hd2]
        · simp only [dataRowC]
          isplitl [Hd2]
          · iapply (DirCl.own_whole jd0 _ h).2; iexact Hd2
          · ipureintro; trivial
        iframe Hcp Ha
        isplitl [Htt]; · rw [et]; iexact Htt
        iunfold dataMTouchU; iempintro
      · obtain ⟨hjm1, hjm2⟩ := hjm
        iunfold dataMemberIdleU at Hmi
        simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd]
        icases Hmi with ⟨%hnm, Htm, Hmi⟩
        icases touchLeft_tmp hm $$ Htm with ⟨%htm, Httm⟩
        icases Hmi with (⟨Hd, Hm, %hs0, Ha⟩ | ⟨%js, %hs, %hjs, -, -, Hcall, -, -, -⟩)
        · obtain ⟨hs0, rfl, hdb0⟩ := hs0
          icases osNames_halves jd0 _ h $$ Hd with ⟨Hd1, Hd2⟩
          icases osNames_halves jm _ hm $$ Hm with ⟨Hm1, Hm2⟩
          iexists DirCl.whole h, some (jm, DirCl.whole hm, none)
          isplitr
          · ipureintro
            refine ⟨fun K _ => ?_, ?_, rfl, hdb0⟩
            · have e1 : (DirCl.whole h).val jd0 K = fun b => h.cur !! b := funext (hsd K)
              have e2 : (DirCl.whole hm).val jm K = fun b => hm.cur !! b := funext (hjm2 K)
              unfold Robust.dataLeftPA; rw [e1]
              refine ⟨fun b hb => hn b hb, ht, .inr ⟨jm, .whole hm, none, rfl, hjm1, ?_⟩⟩
              rw [e2]
              exact ⟨fun b hb => hnm b hb, htm, .inl ⟨hs0, rfl⟩⟩
            · intro jm' cm' ss' he
              simp only [Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl, rfl⟩ := he
              refine ⟨?_, (fun js hs he' => nomatch he')⟩
              simp only [DirCl.val]
              exact (hsd _ _).trans hjm1
          isplitl [Hd1]
          · iapply (DirCl.own_whole jd0 _ h).2; iexact Hd1
          isplitl [Hm1]
          · simp only [Robust.dataSubRowA]
            iapply (DirCl.own_whole jm _ hm).2; iexact Hm1
          isplitl [Hd2 Hm2]
          · simp only [dataRowC]
            isplitl [Hd2]
            · iapply (DirCl.own_whole jd0 _ h).2; iexact Hd2
            · iapply (DirCl.own_whole jm _ hm).2; iexact Hm2
          iframe Hcp Ha
          have etm : (DirCl.whole hm).val jm (fun _ => True) go!".touch" = hm.cur !! go!".touch" := by
            simp only [DirCl.val]; exact hjm2 _ _
          isplitl [Htt]; · rw [et]; iexact Htt
          simp only [dataMTouchU]
          rw [etm]; iexact Httm
        · -- `member/snap` left by a crash: its call share is at the data directory's key
          iunfold Robust.dataSnapCall at Hcall
          simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd]
          icases Hcall with ⟨%hcall, -, %qc, Hq⟩
          obtain ⟨hR, -, hsdo⟩ := hcall
          have hk : callKey R (config.snapDirOf c.dd) = callKey R c.dd := by
            rw [hsdo]; exact callKey_joinPath hR hjd' _
          iexfalso
          iapply Robust.osCallPerm_one_excl (atCtxD L) (callKey R c.dd) qc
          iframe Hcp
          rw [← hk]; iexact Hq
    icases Hrows with ⟨%cd, %ms, %hrows, Hcd, Hsub, Hrc, Hcp, Hauth, Ht1, Ht2⟩
    obtain ⟨hlh, hmt, hsm, hdb0⟩ := hrows
    imod osPathS_root (L := atCtxD L) R c.dd jd0 (DFrac.own 1) hjd' hE $$ Hsi with Hpath
    imod osCommitLb_zero (L := atCtxD L) with Hlb
    imod osCommitLb_zero (L := atCtxD L) with #Hlb0
    imod ghostVar_alloc (GF := GF) ((DataPh.first, jd0, jd0) : DataView) with ⟨%γv, Hv⟩
    icases ghostVar_split_half γv (1 : Qp) ((DataPh.first, jd0, jd0) : DataView) $$ Hv with ⟨Hv1, Hv2⟩
    imod ghostVar_alloc (GF := GF) ((jd0, cd, ms, ∅) : Ino × DirCl × DataSub × backend.Data) with ⟨%γdr, Hdr⟩
    icases ghostVar_split_half γdr (1 : Qp) ((jd0, cd, ms, ∅) : Ino × DirCl × DataSub × backend.Data) $$ Hdr
      with ⟨Hdr1, Hdr2⟩
    icases dghostVar_split γps (none : Option GName) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) $$ [Hps]
      with ⟨Hps1, Hps2⟩
    · rw [DFrac.op_own, Qp.half_add_half]; iexact Hps
    let g : DataGU := ⟨0, γpre, γk, γv, γdr, γps, γpr, γpk, γgic, γgout, γct, γfin, γrm, γwin, γpf, γcq, R⟩
    imod inv_alloc dataHN E (dataHBU c img g) $$ [Hps2 Hpr Hpk] with #Hreg
    · inext
      iunfold dataHBU
      isplitl [Hps2]
      · iunfold pinSlot; ileft; iunfold dataPinNone; iexact Hps2
      isplitl [Hpr]
      · iexact Hpr
      · iexact Hpk
    imod dataAbsU_alloc_at (GF := GF) g d with ⟨%γd, %hg, Hda⟩
    iunfold dataAbsU at Hda
    icases ghostVar_split_half γd (1 : Qp) d $$ Hda with ⟨Hda1, Hda2⟩
    imod inv_alloc dataN E iprop(dataRepU c img g γd ∨ (crashed (hC := (atCtxD L).goose_crashGS) ∗ token g.γpre))
      $$ [Hda1 Hcd Hsub Hlb Hdr1 Hk1 Hv1 Hps1 Hauth Hrm1 Hwin1] with #Hst
    · inext
      ileft
      iunfold dataRepU
      iexists d
      isplitl [Hda1]; · iunfold dataAbsU; iexact Hda1
      iunfold dataRestU
      isplitr; · ipureintro; exact hok
      iframe Hrm1
      iexists .first
      simp only [dataBodyU]
      ileft
      iexists false, jd0, cd, ms, 0, ∅, d.toAbs, false
      isplitr
      · ipureintro
        refine ⟨.inl rfl, .inl ⟨hdb0, .inl hpend⟩, fun _ _ _ => .inl hdb0, fun _ h => by rw [hsm] at h; cases h⟩
      isplitl [Hcd Hsub Hlb Hdr1]
      · iapply (dataDirsFU_false (c.toN R) g.toG false jd0 cd ms 0 ∅).2
        iunfold dataDirs
        isplitr; · ipureintro; exact ⟨hjd', hrw, hclean, hlen, hlh⟩
        iframe Hcd Hsub Hlb
        isplitl [Hdr1]; · iexact Hdr1
        ipureintro; exact hmt
      isplitl [Hk1 Hv1]
      · rw [dataDbFirstFU_false]
        iapply Robust.dataDbFirst_noSnap (c.toN R) g.toG false ms 0 hsm
        isplitl [Hk1]; · iexact Hk1
        iexists jd0, jd0; iunfold dataView; iexact Hv1
      isplitl [Hps1]
      · unfold dataSnapsWU
        rw [hsm]
        simp only [dataSnapsB, Bool.false_eq_true, ↓reduceIte]
        iunfold dataPinNone; iexact Hps1
      isplitl [Hauth]
      · unfold dataSnapAuthWU dataSnapAuthU
        rw [hsm]
        simp only [Bool.false_eq_true, ↓reduceIte]
        iexact Hauth
      iunfold dataWinU; iexists false; iframe Hwin1; ipureintro; intro _; rfl
    ihave #HInv : dataStoreInvU c img g γd $$ []
    · iunfold dataStoreInvU
      isplitr; · iexact Hst
      isplitr
      · iunfold dataHU
        iframe Hos Hab Hsi Hreg Hgic Hgout
        ipureintro; exact hfs
      iframe Hpfx
      ipureintro; exact ⟨hne, hdf⟩
    imodintro
    iexists γd
    isplitl [Hda2]; · iunfold dataAbsU; iexact Hda2
    isplitl [Hv2 Hpath Hcp Hk2 Hdr2 Hrc Hfin Hct Hcq Ht1 Ht2 Hrm2 Hwin2]
    · iunfold isDataStoreU
      iexists g
      isplitr; · ipureintro; exact hg
      isplitr; · iexact HInv
      iunfold dataCodePreU
      iframe Hfin Hct Hcq Hrm2 Hwin2
      ileft
      iexists ((jd0, cd, ms, ∅) : Ino × DirCl × DataSub × backend.Data)
      isplitr; · ipureintro; exact hsm
      iunfold dataCodeFxU
      iexists jd0, jd0, jd0
      isplitl [Hv2]; · iunfold dataView; iexact Hv2
      iframe Hpath
      isplitl [Hcp]; · iapply (dataCallCU_noSnap g c ms hsm).2; iexact Hcp
      isplitl [Hk2]; · iexact Hk2
      isplitr; · ipureintro; exact ⟨rfl, hmt⟩
      isplitr
      · iexists 0
        isplitr; · iexact Hlb0
        ipureintro
        refine dataJsTouchOrRmBelow_of _ 0 (dataJsTouchOnly_of_nil _ (fun jm cm js hs he => ?_))
        simp only at he
        subst he
        simp [Robust.DataSub.snapMade] at hsm
      isplitl [Hdr2]; · iexact Hdr2
      isplitl [Hrc]; · iapply (dataRowCU_noSnap ((jd0, cd, ms, ∅) : Ino × DirCl × DataSub × backend.Data) hsm).2; iexact Hrc
      iframe Ht1 Ht2
      isplitr; · iapply dataDbClaimCU_noSnap ms hsm
      iapply dataSnapInvCU_noSnap c img g ms hsm
    isplitr
    · iunfold dataInvU
      iexists g
      isplitr; · ipureintro; exact hg
      iexact HInv
    iexists g
    isplitr; · ipureintro; exact hg
    iframe Hpre
    iunfold preFinG; iexact Hpf
  · -- the spine: arm 3 (arms 1-2 hold the data directory's whole claim, which the spine's claim on `member` refutes)
    ihave Hidle : iprop(|={E}=> ∃ (js : Ino) (hs : NamesH), ⌜namesSettled js hs⌝ ∗
        (∃ (jm : Ino) (hd hm : NamesH), ⌜namesSettled jd0 hd ∧ namesSettled jm hm ∧ dataLeftNamesU jd0 jm hd hm⌝ ∗
          osSpineDur jd0 [go!"member"] jm ∗ osSpineDur jm [go!"snap"] js ∗
          osNames (L := atCtxD L) jd0 (.except [go!"member"]) (DFrac.own 1) hd ∗ touchLeft hd ∗
          osNames (L := atCtxD L) jm (.except [go!"snap"]) (DFrac.own 1) hm ∗ touchLeft hm) ∗
        osSpineDur jd0 [go!"member", go!"snap"] js ∗ Robust.dataSnapCall L (c.toN R) ∗
        osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own 1) hs ∗ dataSnapDbIdleHU hs blank d.db ∗
        snapCrash.snapDirRaw R (config.snapDirOf c.dd) c.γsd img (fun _ : w64 => iprop(False))) $$ [Hidle]
    · icases Hidle with (⟨Hd, -, -⟩ | ⟨%jm, %hm, -, Hmi⟩)
      · imod Robust.dataSpine_excl L R jd0 js0 h E hE $$ Hsi Hsp0 Hd with %hf; exact hf.elim
      iunfold dataMemberIdleU at Hmi
      simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd]
      icases Hmi with ⟨-, -, (⟨Hd, -, -, -⟩ | ⟨%js, %hs, %hjs, Hcls, #Hsp, Hcall, Hdbn, Hdbi, Hna⟩)⟩
      · imod Robust.dataSpine_excl L R jd0 js0 h E hE $$ Hsi Hsp0 Hd with %hf; exact hf.elim
      imodintro
      iexists js, hs
      isplitr; · ipureintro; exact hjs.2
      iframe Hsp Hcall Hdbn Hdbi Hna Hcls
    imod Hidle with ⟨%js, %hs, %hss, ⟨%jm, %hd, %hm, ⟨%hsdd, %hsmm, %hln⟩, #Hsdm, #Hsm, Hcd, Htd, Hcm, Htm⟩, #Hsp, Hcall, Hdbn,
      Hdbi, Hna⟩
    icases osNames_halves js _ hs $$ Hdbn with ⟨Hdbn, Hdbn2⟩
    icases osNames_halves jd0 _ hd $$ Hcd with ⟨Hcd, Hcd2⟩
    icases osNames_halves jm _ hm $$ Hcm with ⟨Hcm, Hcm2⟩
    icases touchLeft_pure hd $$ Htd with ⟨%htd, Htd⟩
    icases touchLeft_pure hm $$ Htm with ⟨%htm, Htm⟩
    have htad : touchAllU jd0 hd := fun K => by
      have e : hd.valAfter jd0 K = fun b => hd.cur !! b := funext (hsdd K)
      rw [e]; exact htd
    have htam : touchAllU jm hm := fun K => by
      have e : hm.valAfter jm K = fun b => hm.cur !! b := funext (hsmm K)
      rw [e]; exact htm
    imod osCommitLb_zero (L := atCtxD L) with #Hlb
    iunfold Robust.dataSnapCall at Hcall
    simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd]
    icases Hcall with ⟨%hcall, #Hoi, %qc, Hq⟩
    obtain ⟨hR, -, hsdo⟩ := hcall
    have hk : callKey R (config.snapDirOf c.dd) = callKey R c.dd := by
      rw [hsdo]; exact callKey_joinPath hR hjd' _
    imod ghostVar_alloc (GF := GF) ((DataPh.run false, jd0, jd0) : DataView) with ⟨%γv, Hv⟩
    icases ghostVar_split_half γv (1 : Qp) ((DataPh.run false, jd0, jd0) : DataView) $$ Hv with ⟨Hv1, Hv2⟩
    imod ghostVar_alloc (GF := GF) (spineRowU js hs jm hm jd0 hd (d.db.getD ∅)) with ⟨%γdr, Hdr⟩
    icases ghostVar_split_half γdr (1 : Qp) (spineRowU js hs jm hm jd0 hd (d.db.getD ∅)) $$ Hdr with ⟨Hdr1, Hdr2⟩
    let g : DataGU := ⟨0, γpre, γk, γv, γdr, γps, γpr, γpk, γgic, γgout, γct, γfin, γrm, γwin, γpf, γcq, R⟩
    -- the snapshot directory's invariant, from the idle's raw directory at the removal facts `snapRmM g.γrm`, and the
    -- pin set at its token
    ihave Hna := snapCrash.snapDirRaw_mono R (config.snapDirOf c.dd) c.γsd img img (fun _ => iprop(False))
      (snapRmM g.γrm) $$ [] [] Hna
    · iintro !> %i %D H; iexact H
    · iintro !> %i H; iexfalso; iexact H
    imod snapCrash.snapDirRaw_alloc (nec := nec) (atCtxD L) R (config.snapDirOf c.dd) c.γsd img (snapRmM g.γrm) E
      $$ Hna Hoi Hsi with ⟨Hkeep, Hspre⟩
    -- (row 6b-2) crash mode builds the defragmentation cell closed: the prefix's capability dropped
    ihave Hspre := snapDirPre_emp _ _ _ _ _ $$ Hspre
    iunfold snapDirKeepR at Hkeep
    icases Hkeep with ⟨%γk0, %γl, %γh, #Hsinv, Htk0, #Hacc⟩
    imod dghostVar_update (some γk0) γps (none : Option GName) $$ Hps with Hps
    imod dghostVar_persist γps 1 (some γk0) $$ Hps with #Hpin
    imod inv_alloc dataHN E (dataHBU c img g) $$ [Hpr Hpk] with #Hreg
    · inext
      iunfold dataHBU
      isplitr
      · iunfold pinSlot; iright; iexists γk0
        isplitr; · iunfold dataPin; iexact Hpin
        iunfold snapHandleU; iexists γl, γh; iframe Hsinv Hacc
      isplitl [Hpr]
      · iexact Hpr
      · iexact Hpk
    imod dataAbsU_alloc_at (GF := GF) g d with ⟨%γd, %hg, Hda⟩
    iunfold dataAbsU at Hda
    icases ghostVar_split_half γd (1 : Qp) d $$ Hda with ⟨Hda1, Hda2⟩
    imod inv_alloc dataN E iprop(dataRepU c img g γd ∨ (crashed (hC := (atCtxD L).goose_crashGS) ∗ token g.γpre))
      $$ [Hda1 Hdbn Hdbi Htk0 Hdr1 Hk1 Hv1 Hcd Hcm Hrm1 Hwin1] with #Hst
    · inext
      ileft
      iunfold dataRepU
      iexists d
      isplitl [Hda1]; · iunfold dataAbsU; iexact Hda1
      iunfold dataRestU
      isplitr; · ipureintro; exact hok
      iframe Hrm1
      iexists .first
      simp only [dataBodyU]
      iright
      iunfold dataFirstLeftU
      iexists blank, jd0, js, hs, d.toAbs, 0, hs, d.db.getD ∅
      isplitr
      · ipureintro; exact ⟨.inl rfl, hjd', hrw, hclean, hlen, settledBelowU_of js hs 0 hss⟩
      isplitr; · iexact Hlb
      isplitl [Hwin1]; · ileft; iframe Hwin1; ipureintro; exact ⟨rfl, hpend, rfl⟩
      isplitr; · iexact Hsp
      iframe Hdbn Hdbi
      isplitl [Hk1]; · iexact Hk1
      isplitl [Hv1]; · iexists jd0, jd0; iunfold dataView; iexact Hv1
      isplitl [Htk0]
      · simp only [dataSnapsB, ↓reduceIte]
        iexists γk0
        iframe Htk0
        iunfold dataPin; iexact Hpin
      iexists jm, hd, hm
      isplitr; · ipureintro; exact ⟨htad, htam, hln⟩
      iframe Hsdm Hsm Hcd Hcm Hdr1
    ihave #HInv : dataStoreInvU c img g γd $$ []
    · iunfold dataStoreInvU
      isplitr; · iexact Hst
      isplitr
      · iunfold dataHU
        iframe Hos Hab Hsi Hreg Hgic Hgout
        ipureintro; exact hfs
      iframe Hpfx
      ipureintro; exact ⟨hne, hdf⟩
    imodintro
    iexists γd
    isplitl [Hda2]; · iunfold dataAbsU; iexact Hda2
    isplitl [Hv2 Hp0 Hq Hk2 Hfin Hct Hcq Hcd2 Hcm2 Htd Htm Hdbn2 Hdr2 Hspre Hrm2 Hwin2]
    · iunfold isDataStoreU
      iexists g
      isplitr; · ipureintro; exact hg
      isplitr; · iexact HInv
      iunfold dataCodePreU
      iframe Hfin Hct Hcq Hrm2 Hwin2
      iright
      iunfold dataCodeFSU; iunfold dataCodeFSUT
      iexists jd0, jd0, jd0
      isplitl [Hv2]; · iunfold dataView; iexact Hv2
      iframe Hp0
      isplitl [Hcd2 Hcm2 Htd Htm Hdbn2 Hdr2 Hspre]
      · iexists jm, js, hd, hm, hs, d.db.getD ∅
        iframe Hsp Hsdm Hcd2 Hcm2 Hdbn2 Hdr2
        isplitr
        · iexists 0
          iframe Hlb
          ipureintro; exact settledBelowU_of js hs 0 hss
        iunfold dataFSTouchU
        iframe Hspre Htd Htm
      isplitl [Hq]; · iexists qc; rw [← hk]; iexact Hq
      iframe Hk2
      iexists γk0
      isplitr; · iunfold dataPin; iexact Hpin
      iunfold snapHandleU; iexists γl, γh; iframe Hsinv Hacc
    isplitr
    · iunfold dataInvU
      iexists g
      isplitr; · ipureintro; exact hg
      iexact HInv
    iexists g
    isplitr; · ipureintro; exact hg
    iframe Hpre
    iunfold preFinG; iexact Hpf

/-- **Row D7: the data part of `FreshSpecs.alloc`** (`skel/FacadeFresh.lean`'s `alloc` field, its data conjuncts): the
data directory at rest gives, at a name `γd`, the abstract state's client half, the store (`FDU`'s `isDataStoreU`), its
persistent part (`dataInvU`), the pre-handover token (`PreDU`) and (D3-16, I-F) `Finalize`'s pending one-shot
(`preFinU`: `Finalize`, `bootstrap.go:126`, has not run). Premises: see the file header. -/
theorem dataAllocU (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (p : BackendPU GF) (lim : w64)
    (L : GooseLocalGS GF) (d : DA) (E : CoPset)
    (hE : ↑osShN ⊆ E) (hfs : ∃ cx, theFs GF = some cx)
    (hc : c.dd ≠ c.rw ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096) (hdf : Fs.DirFits c.dd) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ RestDU c img L d ={E}=∗ ∃ γd : GName, dataAbsU γd (1 : Qp).half d ∗ (FDU c img p lim L).isDataStoreU γd ∗
        (FDU c img p lim L).dataInvU γd ∗ PreDU L γd ∗ (FDU c img p lim L).preFinU γd := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  iintro HR
  iunfold RestDU at HR
  imod dataAllocU_core c (img L) L d E hE hfs hc hdf $$ HR with ⟨%γd, Hda, Hs, Hi, %g, %hg, Hpre, Hpf⟩
  imodintro
  iexists γd
  simp only [FDU]
  iframe Hs Hi
  isplitl [Hda]; · iunfold dataAbsU; iunfold dataAbsU at Hda; iexact Hda
  isplitl [Hpre]
  · iunfold PreDU
    iexists g
    iframe Hpre
    ipureintro; exact hg
  iunfold preFinU
  iexists g
  iframe Hpf
  ipureintro; exact hg

end alloc

end Skel
end etcd_dist
end EtcdGrove
end Perennial
