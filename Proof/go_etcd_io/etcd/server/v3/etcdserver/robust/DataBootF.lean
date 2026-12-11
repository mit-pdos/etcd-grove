/- Lean-first (no Rocq counterpart).

**The data store's allocation at a first start** (`dataBootF`, issue #92 item 4, `I_comp_boot_fresh`; H7-d11's
"`dataBootF` allocates it"): from the data directory at rest for a fresh member (`dataIdle … false`), the crash's carry
(`dataCarry … false`), the member's half of the lifecycle and the snapshot directory's map authority (`compX.unborn`'s
left arm), the store `isDataStore` at `.first` and code's side `dataCodeF`.

What it takes as hypotheses, not from `compDiskF` (so that the comp boot's assembly is the only place a ruling on
#92 7575710053's gaps changes):
- the lifecycle's tie at the member's stage, `freshTie cl.C d b` (gap 2: the carry gives a `b'` with the tie, which the
  member moves the lifecycle to only behind the `.none` guard);
- the snapshot directory's map authority at `c.γd`, whole and empty (gap 1: `compDiskF` has no `snapLoc = some c.γd`),
  handed back (D26 (b) D4, #92 7609291060, 2026-12-11: with `d.snaps` gone it refutes nothing here; D6 revisits it);
- the whole call permission of the data directory's key (`compLeft_split`'s first arm, `dataCodeF`'s), which refutes
  `dataIdleFresh`'s third arm (`member/snap` left by a crash: its `dataSnapCall` holds a share of the same key). That
  arm, `compLeft_split`'s spine arm, is `dataBootF_snapLeft` (#92 "gap 4": the store at `.first`'s ordinary body at a
  made row (R1′, #92 7615873257), code's side `dataCodeF`'s spine arm `dataCodeFS`; proving-2 #92 7577585910); `dataBootF_rows` takes
  either.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataBirth
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataFirstOpenNew

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

section helpers
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- `touchLeft`'s name shape, at the claim's current entries (the resource dropped). -/
theorem touchLeft_touchP' (h : NamesH) : touchLeft (GF := GF) h ⊢ ⌜touchP (fun b => h.cur !! b)⌝ := by
  unfold touchLeft
  iintro (%h0 | ⟨%i, %hi, -⟩)
  · ipureintro; exact .inl h0
  · ipureintro; exact .inr ⟨i, hi⟩

/-- (P19) `touchLeft` kept: the probe name's leftover, whole (`dataCodeFxE`'s), and its shape. -/
theorem touchLeft_tmpEnt (h : NamesH) :
    touchLeft (GF := GF) h ⊢ WalFs.tmpEnt (h.cur !! go!".touch") ∗ ⌜touchP (fun b => h.cur !! b)⌝ := by
  unfold touchLeft
  iintro (%h0 | ⟨%i, %hi, Hf⟩)
  · rw [h0]
    isplit
    · simp only [WalFs.tmpEnt]; iempintro
    · ipureintro; exact .inl h0
  · rw [hi]
    isplitl [Hf]
    · simp only [WalFs.tmpEnt]; iexact Hf
    · ipureintro; exact .inr ⟨i, hi⟩

/-- A whole claim is two halves (T2's ½ split at `dataBootF_snapLeft`). -/
theorem osNames_halvesD (L : GooseLocalGS GF) (j : Ino) (N : NameSet) (h : NamesH) :
    osNames (L := L) j N (DFrac.own 1) h ⊣⊢
      osNames (L := L) j N (DFrac.own (1 : Qp).half) h ∗ osNames (L := L) j N (DFrac.own (1 : Qp).half) h := by
  have e := osNames_frac (L := L) j N (1 : Qp).half (1 : Qp).half h
  rw [Qp.half_add_half] at e
  exact e

/-- The `db` row of a first start before `member/snap` is made: no file, the data `∅`. -/
theorem dataDbFirst_noSnap (c : DataN) (g : DataG) (blank : Bool) (ms : DataSub) (n : Nat)
    (h : DataSub.snapMade ms = false) :
    dghostVar (GF := GF) g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗
      (∃ J i0 : Ino, dataView g (.first, J, i0)) ⊢ dataDbFirst c g blank ms n ∅ := by
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
  · simp only [dataDbFirst]
    iintro ⟨Hk, Hv⟩; iframe Hk Hv
  · simp only [dataDbFirst]
    iintro ⟨Hk, Hv⟩; iframe Hk Hv
  · simp [DataSub.snapMade] at h

end helpers

section bootF
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- A root's whole call permission excludes any other share of its key. -/
theorem osCallPerm_one_excl (L : GooseLocalGS GF) (r : GoString) (q : Qp) :
    osCallPerm (L := L) r 1 ∗ osCallPerm (L := L) r q ⊢ False := by
  iintro H
  ihave H := (osCallPerm_split (L := L) r 1 q).2 $$ H
  ihave %hv := osCallPerm_valid (L := L) r (1 + q) $$ H
  exfalso
  have hq := q.2
  rw [Qp.le_iff] at hv
  simp only [Qp.val_add, Qp.val_one] at hv
  grind

/-- **The data store allocated at `first`** (`dataBootF`; see the file header): from the idle directory and the carry
of a fresh member (`dataIdleFresh`'s first two arms: no `member`, or `member` without `snap`; the third is refuted by
the whole call permission), the store at `.first` with the generation's names (`g.γbn`/`g.γpn`/`g.γwt` the WAL store's)
and code's side (`dataCodeF`), the member's lifecycle half and the snapshot map's authority back, and the first open's
token (`dataMdG`'s `g.γfo`; #92 D28 (2): its certificate's saved predicates are the open's inputs, `DataFO`), and the idle's
`d.pend = none` (`memBootFK.law`'s premise). -/
theorem dataBootF (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (d : DataAbs) (b : DbFresh) (E : CoPset)
    (γbn γpn γwt : GName) (hE : ↑osShN ⊆ E)
    (hrw : c.dd ≠ c.rw) (hclean : cleanAbsPath c.dd) (hlen : c.dd.length < 4096)
    -- (gap 2, #92 7575710053) the lifecycle's tie at the member's stage
    (htie : freshTie cl.C d b) :
    ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
      iprop(dataIdle L c cl false d -∗ dataCarry L c cl false d -∗ dataFresh c.γf (1 : Qp).half b -∗
        osSharedInv (L := atCtxD L) c.R -∗ osCallPerm (L := atCtxD L) (callKey c.R c.dd) 1 -∗
        osInv (L := atCtxD L) -∗ osAboveInv (L := atCtxD L) -∗ token γwt ={E}=∗
      ∃ (γt : GName) (g : DataG), ⌜g.γbn = γbn ∧ g.γpn = γpn ∧ g.γwt = γwt⌝ ∗
        isDataStore c cl g γt ∗ token γt ∗ dataCodeF c cl g d ∗ dataFresh c.γf (1 : Qp).half b ∗
        (ghostMapAuth c.γd 1 (∅ : GMap w64 Unit) ∨ ∃ γk : GName, dataPin g.γps γk) ∗ ⌜d.pend = none⌝)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hidle Hcarry Hfm #Hsi Hcp #Hosi #Hab Hwt
  iunfold dataIdle at Hidle
  icases Hidle with ⟨%hpend, Hidle⟩
  isimp only [Bool.false_eq_true, ↓reduceIte] at Hidle
  iunfold dataIdleFresh at Hidle
  icases Hidle with ⟨%jd, %h, %blank, %hj, %hn, Ht, Hidle⟩
  obtain ⟨hjd, hsd⟩ := hj
  icases touchLeft_tmpEnt h $$ Ht with ⟨Ht, %ht⟩
  -- the carry: the lifecycle's half (at the member's stage), the payload left, the floor at `0`, the images
  iunfold dataCarry at Hcarry
  isimp only [Bool.false_eq_true, ↓reduceIte] at Hcarry
  icases Hcarry with ⟨⟨⟨%b0, Hf0, %_hb0⟩, HKL⟩, %x, Hx, %hx⟩
  have hx0 : x = 0 := hx.2.2 (by trivial)
  subst hx0
  iunfold dataFresh at Hf0 Hfm
  icombine Hf0 Hfm gives %hbb
  obtain ⟨-, hbb⟩ := hbb
  injection hbb with hbb
  subst b0
  -- the rows: the data directory's (and `member`'s) claims in halves, the shape at the bound `0`; `member/snap`
  -- refuted by the whole call permission
  ihave Hrows : iprop(∃ (cd : DirCl) (ms : DataSub), ⌜dataLeftHA jd cd ms 0 false ∧ dataMsTie jd cd ms ∧
      DataSub.snapMade ms = false ∧ d.db.getD ∅ = ∅⌝ ∗ cd.own jd (1 : Qp).half ∗
      dataSubRowA false (1 : Qp).half (1 : Qp).half ms ∗ dataRowC ((jd, cd, ms, ∅) : Ino × DirCl × DataSub × backend.Data) ∗
      osCallPerm (L := atCtxD L) (callKey c.R c.dd) 1 ∗ ghostMapAuth c.γd 1 (∅ : GMap w64 Unit) ∗
      WalFs.tmpEnt (cd.val jd (fun _ => True) go!".touch") ∗
      WalFs.tmpEnt (dataSubTouch ms)) $$ [Hidle Hcp Ht]
  · icases Hidle with (⟨Hd, %hm0, Ha⟩ | ⟨%jm, %hm, %hjm, Hmi⟩)
    · -- no `member`
      obtain ⟨hm0, rfl, hdb0⟩ := hm0
      icases osNames_halves jd _ h $$ Hd with ⟨Hd1, Hd2⟩
      iexists DirCl.whole h, none
      isplitr
      · ipureintro
        refine ⟨fun K _ => ?_, (fun _ _ _ hx => nomatch hx), rfl, hdb0⟩
        have e1 : (DirCl.whole h).val jd K = fun b => h.cur !! b := funext (hsd K)
        unfold dataLeftPA; rw [e1]
        exact ⟨fun b hb => hn b hb, ht, .inl ⟨hm0, rfl⟩⟩
      isplitl [Hd1]
      · iapply (DirCl.own_whole jd _ h).2; iexact Hd1
      isplitr
      · simp only [dataSubRowA]; ipureintro; trivial
      isplitl [Hd2]
      · simp only [dataRowC]
        isplitl [Hd2]
        · iapply (DirCl.own_whole jd _ h).2; iexact Hd2
        · ipureintro; trivial
      isplitl [Hcp]; · iexact Hcp
      isplitl [Ha]; · iexact Ha
      isplitl [Ht]
      · rw [show (DirCl.whole h).val jd (fun _ => True) go!".touch" = h.cur !! go!".touch" from hsd (fun _ => True) go!".touch"]
        iexact Ht
      · simp only [dataSubTouch, WalFs.tmpEnt]; iempintro
    · obtain ⟨hjm1, hjm2⟩ := hjm
      iunfold dataMemberIdle at Hmi
      icases Hmi with ⟨%hnm, Htm, Hmi⟩
      icases touchLeft_tmpEnt hm $$ Htm with ⟨Htm, %htm⟩
      icases Hmi with (⟨Hd, Hm, %hs0, Ha⟩ | ⟨%js, %hs, %hjs, -, -, -, -, Hcall, -, -, -⟩)
      · -- `member` without `snap`
        obtain ⟨hs0, rfl, hdb0⟩ := hs0
        icases osNames_halves jd _ h $$ Hd with ⟨Hd1, Hd2⟩
        icases osNames_halves jm _ hm $$ Hm with ⟨Hm1, Hm2⟩
        iexists DirCl.whole h, some (jm, DirCl.whole hm, none)
        isplitr
        · ipureintro
          refine ⟨fun K _ => ?_, ?_, rfl, hdb0⟩
          · have e1 : (DirCl.whole h).val jd K = fun b => h.cur !! b := funext (hsd K)
            have e2 : (DirCl.whole hm).val jm K = fun b => hm.cur !! b := funext (hjm2 K)
            unfold dataLeftPA; rw [e1]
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
        · iapply (DirCl.own_whole jd _ h).2; iexact Hd1
        isplitl [Hm1]
        · simp only [dataSubRowA]
          iapply (DirCl.own_whole jm _ hm).2; iexact Hm1
        isplitl [Hd2 Hm2]
        · simp only [dataRowC]
          isplitl [Hd2]
          · iapply (DirCl.own_whole jd _ h).2; iexact Hd2
          · iapply (DirCl.own_whole jm _ hm).2; iexact Hm2
        isplitl [Hcp]; · iexact Hcp
        isplitl [Ha]; · iexact Ha
        isplitl [Ht]
        · rw [show (DirCl.whole h).val jd (fun _ => True) go!".touch" = h.cur !! go!".touch" from hsd (fun _ => True) go!".touch"]
          iexact Ht
        · simp only [dataSubTouch]
          rw [show (DirCl.whole hm).val jm (fun _ => True) go!".touch" = hm.cur !! go!".touch" from hjm2 (fun _ => True) go!".touch"]
          iexact Htm
      · -- `member/snap` left by a crash: its call share is at the data directory's key (gap 4)
        iunfold dataSnapCall at Hcall
        icases Hcall with ⟨%hcall, -, %qc, Hq⟩
        obtain ⟨hR, -, hsdo⟩ := hcall
        have hk : callKey c.R (config.snapDirOf c.dd) = callKey c.R c.dd := by
          rw [hsdo]; exact callKey_joinPath hR hjd _
        iexfalso
        iapply osCallPerm_one_excl (atCtxD L) (callKey c.R c.dd) qc
        iframe Hcp
        rw [← hk]; iexact Hq
  icases Hrows with ⟨%cd, %ms, %hrows, Hcd, Hsub, Hrc, Hcp, Hauth, HtD, HtM⟩
  obtain ⟨hlh, hmt, hsm, hdb0⟩ := hrows
  -- fresh names
  imod osPathS_root (L := atCtxD L) c.R c.dd jd (DFrac.own 1) hjd hE $$ Hsi with Hpath
  imod osCommitLb_zero (L := atCtxD L) with Hlb
  imod ghostVar_alloc (GF := GF) (((∅ : backend.Data), (∅ : backend.Data)) : backend.Data × backend.Data)
    with ⟨%γdb, Hdb⟩
  imod ghostVar_alloc (GF := GF) ((0, (∅ : backend.Data)) : Nat × backend.Data) with ⟨%γdt, Hdt⟩
  imod dghostVar_alloc (GF := GF) (none : Option Ino) with ⟨%γk, Hk⟩
  -- (liveinst T3) the first open's retirement one-shot, live
  imod dghostVar_alloc (GF := GF) false with ⟨%γrt, Hrt⟩
  icases dghostVar_split γk (none : Option Ino) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) $$ [Hk]
    with ⟨Hk1, Hk2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hk
  imod dghostVar_alloc (GF := GF) (none : Option GName) with ⟨%γps, Hps⟩
  icases dghostVar_split γps (none : Option GName) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) $$ [Hps]
    with ⟨Hps1, Hps2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hps
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Ino × backend.Data × GName × DataO) with ⟨%γpr, Hpr⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := GName × Ino × DataO) with ⟨%γpk, Hpk⟩
  imod token_alloc (GF := GF) with ⟨%γt, Htt⟩
  imod ghostVar_alloc (GF := GF) d with ⟨%γa, Ha⟩
  icases ghostVar_split_half γa (1 : Qp) d $$ Ha with ⟨Ha1, Ha2⟩
  imod ghostVar_alloc (GF := GF) ((DataPh.first, jd, jd) : DataView) with ⟨%γv, Hv⟩
  icases ghostVar_split_half γv (1 : Qp) ((DataPh.first, jd, jd) : DataView) $$ Hv with ⟨Hv1, Hv2⟩
  imod ghostVar_alloc (GF := GF) ((jd, cd, ms, ∅) : Ino × DirCl × DataSub × backend.Data) with ⟨%γdr, Hdr⟩
  icases ghostVar_split_half γdr (1 : Qp) ((jd, cd, ms, ∅) : Ino × DirCl × DataSub × backend.Data) $$ Hdr
    with ⟨Hdr1, Hdr2⟩
  -- (H7-birth, (β′)) the first generation's take token, whole at `(none, 0, none)`
  imod dataTakeFirst_alloc (GF := GF) with ⟨%γtk, Htk1, Htk2⟩
  -- (H7-dataB) the first open's token (#92 D28 (2): its saved predicates are allocated at the open, `DataFO`)
  imod token_alloc (GF := GF) with ⟨%γfo, Hfo⟩
  -- (liveinst T1, D-T1.4′) the live-take marks' registry, empty, its authority in the pre-birth floor
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Unit) with ⟨%γlt, Hlt⟩
  -- (#92 D28 (1) C5, C6 (b2)) the unkeyed mark, unshot with the first start's unkeyed payload (`dataKBLeftU`)
  imod dghostVar_alloc (GF := GF) false with ⟨%γuk, Huk⟩
  -- (P15 (b) (C), E 7617400540) the generation's current open, whole in the body before the birth (`dataCoW`)
  imod ghostVar_alloc (GF := GF) (⟨γdb, γdt, γrt⟩ : DataO) with ⟨%γco, Hco⟩
  let g : DataG := ⟨γps, γpr, γpk, γk, γdb, γa, γv, γdr, γbn, γpn, γwt, γtk, γfo, γdt, γrt, γlt, γuk, γco⟩
  -- the handles' registry: the snapshot directory's pin unset, the registries empty
  imod inv_alloc dataHN E (dataHB c cl g) $$ [Hps2 Hpr Hpk] with #Hreg
  · inext
    iunfold dataHB
    isplitl [Hps2]
    · iunfold pinSlot; ileft; iunfold dataPinNone; iexact Hps2
    isplitl [Hpr]
    · iunfold dataReg; iexists 0, ∅; iframe Hpr
      isplitr; · ipureintro; intro k _; rfl
      iapply BigSepM.bigSepM_empty.2; iempintro
    · iunfold dataReg; iexists 0, ∅; iframe Hpk
      isplitr; · ipureintro; intro k _; rfl
      iapply BigSepM.bigSepM_empty.2; iempintro
  -- the store, at `first`
  imod inv_alloc dataN E iprop(dataRep c cl g ∨ (crashed (hC := (atCtxD L).goose_crashGS) ∗ token γt))
    $$ [Ha1 Hf0 HKL Hwt Huk Hx Htk1 Htk2 Hlt Hcd Hsub Hlb Hdr1 Hk1 Hv1 Hps1 Hdb Hdt Hrt Hco] with #Hst
  · inext
    ileft
    iunfold dataRep
    iexists d
    isplitl [Ha1]; · iexact Ha1
    iexists .first
    simp only [dataBodyAt]
    iexists false, jd, cd, ms, 0, ∅, b, false
    isplitr
    · ipureintro
      exact ⟨.inl ⟨hdb0, .inl hpend⟩, fun _ _ _ => .inl hdb0, fun _ h => by rw [hsm] at h; cases h⟩
    isplitl [Hf0]; · iunfold dataFresh; iexact Hf0
    isplitl [HKL Hwt Huk]
    · iunfold dataFirstLife; ileft
      isplitr; · ipureintro; exact htie
      -- (#92 D28 (1) C6 (b2)) the payload unkeyed, the generation's mark unshot (the first start's re-key shoots it)
      isplitl [HKL Huk]
      · iapply dataKBLeftU_un _ g; iframe HKL Huk
      iexact Hwt
    isplitl [Hx Htk1 Htk2 Hlt]
    · iexists 0
      isplitl [Hx Htk1 Htk2 Hlt]
      · iframe Hx
        isplitl [Htk1]
        · iunfold dataTakeFree; iexact Htk1
        isplitl [Htk2]
        · iunfold dataTakeFree; iexact Htk2
        iapply dataLiveReg_empty; iexact Hlt
      ipureintro; exact ⟨rfl, fun _ _ => Nat.zero_le _⟩
    isplitl [Hcd Hsub Hlb Hdr1]
    · iapply (dataDirsF_false c g false jd cd ms 0 ∅).2
      iunfold dataDirs
      isplitr; · ipureintro; exact ⟨hjd, hrw, hclean, hlen, hlh⟩
      ihave Hcd := dataRowOwn_of_own ms jd cd $$ Hcd
      iframe Hcd Hsub Hlb Hdr1
      ipureintro; exact hmt
    isplitl [Hk1 Hv1]
    · iapply dataDbFirstF_of_false; iapply dataDbFirst_noSnap c g false ms 0 hsm
      iframe Hk1
      iexists jd, jd; iunfold dataView; iexact Hv1
    isplitl [Hps1]
    · rw [hsm]
      simp only [dataSnapsW, dataSnapsB, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      iunfold dataPinNone; iexact Hps1
    iexists ((∅ : backend.Data), (∅ : backend.Data))
    iframe Hdb
    iexists ((0, (∅ : backend.Data)) : Nat × backend.Data)
    iframe Hdt
    isplitl [Hrt]; · iunfold dataLive; iexact Hrt
    iunfold dataCoW; iexists _; iexact Hco
  ihave Hauth : iprop(ghostMapAuth c.γd 1 (∅ : GMap w64 Unit) ∨ ∃ γk : GName, dataPin g.γps γk) $$ [Hauth]
  · ileft; iexact Hauth
  imodintro
  iexists γt, g
  iframe Htt Hauth
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  isplitr
  · iunfold isDataStore
    isplitr; · iexact Hst
    iunfold dataH
    isplitr; · iexact Hsi
    iexact Hreg
  isplitl [Ha2 Hv2 Hpath Hcp Hk2 Hdr2 Hrc Hfo HtD HtM]
  · iapply dataCodeF_one c cl g d ((jd, cd, ms, ∅) : Ino × DirCl × DataSub × backend.Data)
    isplitr [Hfo HtD HtM]
    rotate_left
    · iunfold dataCodeFxE
      dsimp only
      iframe Hosi Hab Hfo HtD HtM
    iunfold dataCodeFx
    iframe Ha2
    iexists jd, jd, jd
    isplitl [Hv2]; · iunfold dataView; iexact Hv2
    iframe Hpath Hcp Hk2
    isplitr
    · ipureintro
      refine ⟨dataJsTouchOnly_of_nil _ (fun jm cm js hs he => ?_), rfl, hsm⟩
      simp only at he
      subst he
      simp [DataSub.snapMade] at hsm
    iframe Hdr2 Hrc
  isplitl [Hfm]
  · iunfold dataFresh; iexact Hfm
  ipureintro; exact hpend

-- TODO: `dataNames_disj` is `WalFs.osNames_disj` (`storage/wal/CreatePre.lean`, outside this cone; `osNames_same_name`
-- is in it but takes a `WalGS`): it belongs beside `NamesCoh` in `GooseLang/Ext/Fs` (as `osNames_overlap`'s TODO says).
/-- (#92 gap 4) **Two claims held on different keys of a directory share no name** (`NamesCoh.disj`). -/
theorem dataNames_disj (L : GooseLocalGS GF) {E : CoPset} (R : Roots) (j : Ino) (N N' : NameSet) (dq dq' : DFrac)
    (h h' : NamesH) (b : GoString) (hNN : N ≠ N') (hb : N.Mem b) (hb' : N'.Mem b) (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv (L := atCtxD L) R -∗ osNames (L := atCtxD L) j N dq h -∗ osNames (L := atCtxD L) j N' dq' h' ={E}=∗
      False := by
  have hN : N ≠ .only [] := by rintro rfl; simp [NameSet.Mem] at hb
  have hN' : N' ≠ .only [] := by rintro rfl; simp [NameSet.Mem] at hb'
  unfold osSharedInv
  iintro #Hsi H H'
  imod inv_acc hE $$ Hsi with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  icases Hi with ⟨%Vs, %Γn, Hs, HAn, %hcoh, Halen, HAlog⟩
  rw [osNames_of_ne (L := atCtxD L) dq h hN, osNames_of_ne (L := atCtxD L) dq' h' hN']
  icases gAuth_lookup _ _ _ _ _ _ $$ HAn H with %h1
  icases gAuth_lookup _ _ _ _ _ _ $$ HAn H' with %h2
  exact absurd hb' (hcoh.2.disj j N N' h h' b h1 h2 hNN hb)

/-- (#92 gap 4) **A durable spine `member/snap` from the data directory refutes its whole claim**: the spine's claim on
`member` (`.only [member]`, discarded) and the whole claim (`.except []`) share `member` (`dataNames_disj`).
(`dataIdleFresh`'s first two arms at `dataBootF_snapLeft`.) -/
theorem dataSpine_excl (L : GooseLocalGS GF) (R : Roots) (jd js : Ino) (h : NamesH) (E : CoPset) (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv (L := atCtxD L) R -∗ osSpineDur (hG := ⟨G, atCtxD L⟩) jd [go!"member", go!"snap"] js -∗
      osNames (L := atCtxD L) jd (.except []) (DFrac.own 1) h ={E}=∗ False := by
  iintro #Hsi Hsp Hd
  simp only [osSpineDur]
  icases Hsp with ⟨%h', %J, Hn, -⟩
  iapply dataNames_disj L R jd (.only [go!"member"]) (.except []) _ _ h' h go!"member" (by simp) (by simp [NameSet.Mem])
    (by simp [NameSet.Mem]) hE $$ Hsi Hn Hd

/-- **`dataBootF`'s outcome** (named for its entry points `dataBootF_snapLeft` and `dataBootF_rows`). (D6/S1, d26b
2026-12-11) The member invariant's not-born snapshot map (`compX.unborn`'s second part) comes from the store: the map's
authority, which the idle's rows hold (the pin unset), or the pin's receipt (arm 3, the pin set at the boot); until then
the authority went in from `compX.unborn` and came back. -/
def dataBootFOut (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (d : DataAbs) (b : DbFresh) (γbn γpn γwt : GName) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γt : GName) (g : DataG), ⌜g.γbn = γbn ∧ g.γpn = γpn ∧ g.γwt = γwt⌝ ∗
    isDataStore c cl g γt ∗ token γt ∗ dataCodeF c cl g d ∗ dataFresh c.γf (1 : Qp).half b ∗
    (ghostMapAuth c.γd 1 (∅ : GMap w64 Unit) ∨ ∃ γk : GName, dataPin g.γps γk) ∗ ⌜d.pend = none⌝)

/-- (#92 item 4, gap 4; R1′, #92 7615873257) **The data store at `first` with `member/snap` left by a crash**
(`dataIdleFresh`'s third arm; `compLeft_split`'s spine disjunct: the data directory's durable spine to `member/snap` in
place of its whole call permission). The idle's first two arms hold the data directory's whole claim, which the spine's
claim on `member` refutes (`dataSpine_excl`). At the third, the store is allocated at `.first`'s ordinary body at the
made row `(jd, .split member h1 hd, some (jm, .split snap h2 hm, some (js, hs)), Dd)` (R1′): out of the window, the commit
bound `0`, the pin set (arm 3, D6 d26b: the snapshot directory's invariant allocated from the idle's raw directory,
`snapDirRaw_alloc`, the pin set at its token, the receipt out for `compX.unborn`), `Dd` the abstract `db` and the `db` row
from the idle's file (`dataSnapDbIdle`: none, `init`'s leftover, or a settled file). The made row's claims: the body's
half of `.except [member]`/`.except [snap]` with the idle's quarters of `.only [member]`/`.only [snap]` (at the spine's
records, `osNames_agree`; `dataRowOwn`'s `DirCl.ownX`), half of the claim on `db`; code's side is `dataCodeF`'s spine arm
(`dataCodeFS`: the path, the spine, a share of the call permission, the prefix's handle `snapDirPre`, the row state's
other half with the other half of the claim on `db`, the snapshot directory's path and a share of its call permission).
Every claim is settled (the idle's), so every crash reads the names as they are now: `dataMkDur`, `dataMsTie`,
`dataLeftHA` and `dataGoneTie` from the spines and the idle's facts, and `dbDurOk` from the empty history of `db`'s
claim (#92 7616905037). Classification: a spec/proof gap, not an etcd bug (#92 7575986650: `TouchDirAll` accepts the
existing directory, `bootstrap.go:63-69/:243`; the Go test `TestBootFreshMetaOnlyBackend`,
`examples/premisefix/bootfresh_meta`, boots from it; what the directory can hold before the birth:
`nonissues/etcd-snapdir-prebirth-leftovers.md`). -/
theorem dataBootF_snapLeft (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (d : DataAbs) (b : DbFresh) (E : CoPset)
    (γbn γpn γwt : GName) (hE : ↑osShN ⊆ E) (nec : FsNoErrAll)
    (hrw : c.dd ≠ c.rw) (hclean : cleanAbsPath c.dd) (hlen : c.dd.length < 4096) (htie : freshTie cl.C d b) :
    ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
      iprop(dataIdle L c cl false d -∗ dataCarry L c cl false d -∗ dataFresh c.γf (1 : Qp).half b -∗
        osSharedInv (L := atCtxD L) c.R -∗
        (∃ jd js : Ino, osPathS (L := atCtxD L) c.R c.dd (DFrac.own 1) jd ∗ osSpineDur jd [go!"member", go!"snap"] js) -∗
        osAboveInv (L := atCtxD L) -∗ token γwt ={E}=∗ dataBootFOut L c cl d b γbn γpn γwt)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hidle Hcarry Hfm #Hsi Hsp0 #Hab Hwt
  icases Hsp0 with ⟨%jd0, %js0, Hp0, #Hsp0⟩
  iunfold dataIdle at Hidle
  icases Hidle with ⟨%hpend, Hidle⟩
  isimp only [Bool.false_eq_true, ↓reduceIte] at Hidle
  iunfold dataIdleFresh at Hidle
  icases Hidle with ⟨%jd, %h, %blank, %hj, %hn, -, Hidle⟩
  obtain ⟨hjd, -⟩ := hj
  -- the spine's root is the idle's
  imod Fs.osPathS_root (L := atCtxD L) c.R c.dd jd DFrac.discard hjd hE $$ Hsi with Hpd
  ihave %hj0 := osPathS_agree (L := atCtxD L) c.R c.dd _ _ jd0 jd $$ Hp0 Hpd
  subst hj0
  -- the idle's arms 1-2 hold the data directory's whole claim, which the spine's claim on `member` refutes
  ihave Hidle : iprop(|={E}=> ∃ (js : Ino) (hs : NamesH), ⌜namesSettled js hs ∧ hs.ents = []⌝ ∗
      osSpineDur jd0 [go!"member", go!"snap"] js ∗ dataSnapCall L c ∗
      osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own 1) hs ∗ dataSnapDbIdle L hs blank d.db ∗
      snapCrash.snapDirRaw c.R (config.snapDirOf c.dd) c.γd cl.imgC (fun _ : w64 => iprop(False)) ∗
      ∃ (jm : Ino) (hd hm : NamesH), ⌜namesSettled jd0 hd ∧ namesSettled jm hm ∧
          namesIn hd [go!".touch", go!"member"] ∧ namesIn hm [go!".touch", go!"snap"]⌝ ∗
        osSpineDur jd0 [go!"member"] jm ∗
        osNames (L := atCtxD L) jd0 (.except [go!"member"]) (DFrac.own 1) hd ∗ touchLeft hd ∗
        osNames (L := atCtxD L) jm (.except [go!"snap"]) (DFrac.own 1) hm ∗ touchLeft hm ∗
        ∃ h1 h2 : NamesH, ⌜namesSettled jd0 h1 ∧ namesSettled jm h2⌝ ∗
          osNames (L := atCtxD L) jd0 (.only [go!"member"]) (DFrac.own ((1 : Qp).half).half) h1 ∗
          osNames (L := atCtxD L) jm (.only [go!"snap"]) (DFrac.own ((1 : Qp).half).half) h2) $$ [Hidle]
  · icases Hidle with (⟨Hd, -, -⟩ | ⟨%jm, %hm, -, Hmi⟩)
    · imod dataSpine_excl L c.R jd0 js0 h E hE $$ Hsi Hsp0 Hd with %hf; exact hf.elim
    iunfold dataMemberIdle at Hmi
    icases Hmi with ⟨-, -, (⟨Hd, -, -, -⟩ | ⟨%js, %hs, %hjs, ⟨%hd', %hm', %hnm, Hcd, Htd, Hcm, Htm⟩,
      ⟨%h1, %h2, %hq, Hq1, Hq2⟩, #Hsp, #Hspm, Hcall, Hdbn, Hdbi, Hna⟩)⟩
    · imod dataSpine_excl L c.R jd0 js0 h E hE $$ Hsi Hsp0 Hd with %hf; exact hf.elim
    imodintro
    iexists js, hs
    isplitr; · ipureintro; exact hjs.2
    iframe Hsp Hcall Hdbn Hdbi Hna
    iexists jm, hd', hm'
    iframe Hspm Hcd Htd Hcm Htm
    isplitr; · ipureintro; exact hnm
    iexists h1, h2
    iframe Hq1 Hq2
    ipureintro; exact hq
  imod Hidle with ⟨%js, %hs, %hss, #Hsp, Hcall, Hdbn, Hdbi, Hna, %jm, %hd, %hm, %hnm, #Hspm, Hcd, Htd, Hcm, Htm,
    %h1, %h2, %hq, Hq1, Hq2⟩
  obtain ⟨hssj, hents⟩ := hss
  obtain ⟨hsd, hsm, hid, him⟩ := hnm
  obtain ⟨hs1, hs2⟩ := hq
  -- the spines' records: the quarter claims on `member` and `snap` are theirs
  simp only [osSpineDur]
  icases Hsp with ⟨%hA, %JA, #HA, %hAc, #HnA, %hB, %JB, #HB, %hBc, -, %hJB⟩
  icases Hspm with ⟨%hC, %JC, #HC, %hCc, -, %hJC⟩
  subst hJB hJC
  ihave %eAC := Fs.osNames_agree (L := atCtxD L) jd0 (.only [go!"member"]) _ _ hA hC $$ HA HC
  subst eAC
  have eJ : JA = JC := by rw [hAc] at hCc; cases hCc; rfl
  subst eJ
  icases Fs.osNames_agree (L := atCtxD L) jd0 (.only [go!"member"]) _ _ h1 hA $$ Hq1 HA with %e1
  icases Fs.osNames_agree (L := atCtxD L) JA (.only [go!"snap"]) _ _ h2 hB $$ Hq2 HB with %e2
  subst e1 e2
  -- the made row's pure facts: every claim settled
  have hv1 : ∀ K, (DirCl.split go!"member" h1 hd).val jd0 K go!"member" = some (.dir JA) := by
    intro K; simp only [DirCl.val, ↓reduceIte]; rw [hs1 K]; exact hAc
  have hv1' : ∀ K b, b ≠ go!"member" → (DirCl.split go!"member" h1 hd).val jd0 K b = hd.cur !! b := by
    intro K b hb; simp only [DirCl.val, hb, ↓reduceIte]; exact hsd K b
  have hv2 : ∀ K, (DirCl.split go!"snap" h2 hm).val JA K go!"snap" = some (.dir JB) := by
    intro K; simp only [DirCl.val, ↓reduceIte]; rw [hs2 K]; exact hBc
  have hv2' : ∀ K b, b ≠ go!"snap" → (DirCl.split go!"snap" h2 hm).val JA K b = hm.cur !! b := by
    intro K b hb; simp only [DirCl.val, hb, ↓reduceIte]; exact hsm K b
  -- (T2) the claims beside the spine: half to the body (with the probe names' shapes), half to code
  icases touchLeft_tmpEnt hd $$ Htd with ⟨Htd, %htd⟩
  icases touchLeft_tmpEnt hm $$ Htm with ⟨Htm, %htm⟩
  icases (osNames_halvesD (atCtxD L) jd0 (.except [go!"member"]) hd).1 $$ Hcd with ⟨Hcd1, Hcd2⟩
  icases (osNames_halvesD (atCtxD L) JA (.except [go!"snap"]) hm).1 $$ Hcm with ⟨Hcm1, Hcm2⟩
  icases (osNames_halvesD (atCtxD L) JB (.only [go!"db"]) hs).1 $$ Hdbn with ⟨Hdb1, Hdb2⟩
  -- the `db` row from the idle's file
  ihave Hkf : iprop(|={E}=> ⌜hs.cur !! go!"db" = none → d.db.getD ∅ = ∅⌝ ∗
      ⌜hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i)⌝ ∗
      dbKeepFS (G := G) (L := atCtxD L) JB hs 0 blank (d.db.getD ∅)) $$ [Hdbi]
  · iunfold dataSnapDbIdle at Hdbi
    icases Hdbi with (%hA0 | ⟨%i, %hi, Hf⟩)
    · obtain ⟨hn0, ho⟩ := hA0
      rw [ho]
      imod dbKeepFS_fresh (L := atCtxD L) JB hs 0 blank (fun K => by rw [hssj K]; exact hn0) with Hk
      imodintro
      iframe Hk
      ipureintro; exact ⟨fun _ => rfl, .inl hn0⟩
    have htieI : ∀ x : CSt, dbTie JB hs 0 (some (i, x)) := by
      intro x K _ i' hv
      rw [hssj K, hi] at hv
      cases hv; rfl
    have hfacts : (hs.cur !! go!"db" = none → d.db.getD ∅ = ∅) ∧
        (hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i)) :=
      ⟨fun h0 => (by rw [hi] at h0; cases h0), Or.inr ⟨i, hi⟩⟩
    imod ghostVar_alloc (GF := GF) (none : CState) with ⟨%γs, Hv⟩
    icases (ghostVar_split_half γs (1 : Qp) (none : CState)).1 $$ Hv with ⟨Hv1, Hv2⟩
    icases Hf with (⟨%ho, Hf⟩ | Hf)
    · rw [ho]
      imod dbKeepFS_ofInitC (atCtxD L) JB hs 0 blank γs none i htieI $$ Hv1 Hv2 Hf with Hk
      imodintro
      iframe Hk
      ipureintro; exact ⟨fun _ => rfl, hfacts.2⟩
    iunfold dataDbLeftAt at Hf
    icases Hf with (⟨Hf, %hD⟩ | ⟨%hb, Hf⟩)
    · imod dbKeepFS_ofFileC (atCtxD L) JB hs 0 blank (d.db.getD ∅) γs none i htieI
        (by rcases hD with h | h; exact .inl h; exact .inr (.inl h)) $$ Hv1 Hv2 Hf with Hk
      imodintro
      iframe Hk
      ipureintro; exact hfacts
    · imod dbKeepFS_ofFileC (atCtxD L) JB hs 0 blank (d.db.getD ∅) γs none i htieI (.inr (.inr hb))
        $$ Hv1 Hv2 Hf with Hk
      imodintro
      iframe Hk
      ipureintro; exact hfacts
  imod Hkf with ⟨%hdb0, %hdbc, Hkf⟩
  -- code's share of the call permission (`dataSnapCall`'s, at the data directory's key), halved: the data directory's
  -- and the snapshot directory's
  iunfold dataSnapCall at Hcall
  icases Hcall with ⟨%hcall, #Hoi, %qc, Hq⟩
  obtain ⟨hR, -, hsdo⟩ := hcall
  have hk : callKey c.R (config.snapDirOf c.dd) = callKey c.R c.dd := by
    rw [hsdo]; exact callKey_joinPath hR hjd _
  icases (Fs.osCallPerm_halves (L := atCtxD L) (callKey c.R (config.snapDirOf c.dd)) qc).1 $$ Hq with ⟨Hq, HqS⟩
  -- the snapshot directory's durable path, from the spine
  imod Fs.osPathS_root (L := atCtxD L) c.R c.dd jd0 DFrac.discard hjd hE $$ Hsi with #Hpd2
  ihave #HpM := Fs.osPathS_child (L := atCtxD L) c.R c.dd go!"member" DFrac.discard jd0 JA h1
    (by unfold NameOk; decide) hAc $$ Hpd2 HA
  ihave #HpS := Fs.osPathS_child (L := atCtxD L) c.R (child c.dd go!"member") go!"snap" DFrac.discard JA JB h2
    (by unfold NameOk; decide) hBc $$ HpM HB
  have hsc : config.snapDirOf c.dd = child (child c.dd go!"member") go!"snap" :=
    config.snapDirOf_cleanAbs (bootSnap.cleanAbs_of_cleanAbsPath hclean)
  -- the carry: the lifecycle's half (at the member's stage), the payload left, the floor at `0`, the images
  iunfold dataCarry at Hcarry
  isimp only [Bool.false_eq_true, ↓reduceIte] at Hcarry
  icases Hcarry with ⟨⟨⟨%b0, Hf0, %_hb0⟩, HKL⟩, %x, Hx, %hx⟩
  have hx0 : x = 0 := hx.2.2 (by trivial)
  subst hx0
  iunfold dataFresh at Hf0 Hfm
  icombine Hf0 Hfm gives %hbb
  obtain ⟨-, hbb⟩ := hbb
  injection hbb with hbb
  subst b0
  imod osCommitLb_zero (L := atCtxD L) with #Hlb
  -- fresh names
  imod ghostVar_alloc (GF := GF) (((∅ : backend.Data), (∅ : backend.Data)) : backend.Data × backend.Data)
    with ⟨%γdb, Hdb⟩
  imod ghostVar_alloc (GF := GF) ((0, (∅ : backend.Data)) : Nat × backend.Data) with ⟨%γdt, Hdt⟩
  imod dghostVar_alloc (GF := GF) (none : Option Ino) with ⟨%γk, Hk⟩
  -- (liveinst T3) the first open's retirement one-shot, live
  imod dghostVar_alloc (GF := GF) false with ⟨%γrt, Hrt⟩
  icases dghostVar_split γk (none : Option Ino) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) $$ [Hk]
    with ⟨Hk1, Hk2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hk
  imod dghostVar_alloc (GF := GF) (none : Option GName) with ⟨%γps, Hps⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Ino × backend.Data × GName × DataO) with ⟨%γpr, Hpr⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := GName × Ino × DataO) with ⟨%γpk, Hpk⟩
  imod token_alloc (GF := GF) with ⟨%γt, Htt⟩
  imod ghostVar_alloc (GF := GF) d with ⟨%γa, Ha⟩
  icases ghostVar_split_half γa (1 : Qp) d $$ Ha with ⟨Ha1, Ha2⟩
  imod ghostVar_alloc (GF := GF) ((DataPh.first, jd0, jd0) : DataView) with ⟨%γv, Hv⟩
  icases ghostVar_split_half γv (1 : Qp) ((DataPh.first, jd0, jd0) : DataView) $$ Hv with ⟨Hv1, Hv2⟩
  -- (#92 R1′) the row state at the made row, half to the body, half to code
  imod ghostVar_alloc (GF := GF) ((jd0, DirCl.split go!"member" h1 hd, (some (JA, DirCl.split go!"snap" h2 hm,
    some (JB, hs))  : DataSub), d.db.getD ∅) : Ino × DirCl × DataSub × backend.Data) with ⟨%γdr, Hdr⟩
  icases ghostVar_split_half γdr (1 : Qp) _ $$ Hdr with ⟨Hdr1, Hdr2⟩
  imod dataTakeFirst_alloc (GF := GF) with ⟨%γtk, Htk1, Htk2⟩
  imod token_alloc (GF := GF) with ⟨%γfo, Hfo⟩
  -- (liveinst T1, D-T1.4′) the live-take marks' registry, empty, its authority in the pre-birth floor
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Unit) with ⟨%γlt, Hlt⟩
  -- (#92 D28 (1) C5, C6 (b2)) the unkeyed mark, unshot with the first start's unkeyed payload (`dataKBLeftU`)
  imod dghostVar_alloc (GF := GF) false with ⟨%γuk, Huk⟩
  -- (P15 (b) (C), E 7617400540) the generation's current open, whole in the body before the birth (`dataCoW`)
  imod ghostVar_alloc (GF := GF) (⟨γdb, γdt, γrt⟩ : DataO) with ⟨%γco, Hco⟩
  let g : DataG := ⟨γps, γpr, γpk, γk, γdb, γa, γv, γdr, γbn, γpn, γwt, γtk, γfo, γdt, γrt, γlt, γuk, γco⟩
  -- (arm 3, D6 d26b 2026-12-11) the snapshot directory's invariant, allocated from the idle's raw directory (its
  -- certified leftovers and the map's authority inside), and the pin set at its token
  ihave Hraw := snapCrash.snapDirRaw_mono c.R (config.snapDirOf c.dd) c.γd cl.imgC (dataImgG c cl g)
    (fun _ : w64 => iprop(False)) (dataRmG c g) $$ [] [] Hna
  · iintro !> %i %D0 H; iunfold dataImgG; iexact H
  · iintro !> %i H; iexfalso; iexact H
  imod snapCrash.snapDirRaw_alloc (nec := nec) (atCtxD L) c.R (config.snapDirOf c.dd) c.γd (dataImgG c cl g)
    (dataRmG c g) E $$ Hraw Hoi Hsi with ⟨Hkeep, Hpre⟩
  iunfold snapDirKeep at Hkeep
  icases Hkeep with ⟨%γk0, %γl, %γh, #Hinv, Htk0⟩
  imod dghostVar_update (some γk0) γps (none : Option GName) $$ Hps with Hps
  imod dghostVar_persist γps 1 (some γk0) $$ Hps with #Hpin
  imod inv_alloc dataHN E (dataHB c cl g) $$ [Hpr Hpk] with #Hreg
  · inext
    iunfold dataHB
    isplitr
    · iunfold pinSlot; iright; iexists γk0
      isplitr; · iunfold dataPin; iexact Hpin
      iunfold snapHandle; iexists γl, γh; iexact Hinv
    isplitl [Hpr]
    · iunfold dataReg; iexists 0, ∅; iframe Hpr
      isplitr; · ipureintro; intro k _; rfl
      iapply BigSepM.bigSepM_empty.2; iempintro
    · iunfold dataReg; iexists 0, ∅; iframe Hpk
      isplitr; · ipureintro; intro k _; rfl
      iapply BigSepM.bigSepM_empty.2; iempintro
  -- the store, at `first`, at the made row
  imod inv_alloc dataN E iprop(dataRep c cl g ∨ (crashed (hC := (atCtxD L).goose_crashGS) ∗ token γt))
    $$ [Ha1 Hf0 HKL Hwt Huk Hx Htk1 Htk2 Hlt Hkf Htk0 Hdr1 Hk1 Hv1 Hdb Hdt Hrt Hco Hcd1 Hcm1 Hq1 Hq2 Hdb1] with #Hst
  · inext
    ileft
    iunfold dataRep
    iexists d
    isplitl [Ha1]; · iexact Ha1
    iexists .first
    simp only [dataBodyAt]
    iexists blank, jd0, DirCl.split go!"member" h1 hd, some (JA, DirCl.split go!"snap" h2 hm, some (JB, hs)), 0,
      d.db.getD ∅, b, false
    isplitr
    · ipureintro
      refine ⟨.inl ⟨rfl, .inl hpend⟩, ?_, fun _ _ => ?_⟩
      · intro K _ hg
        simp only [dataDbGoneK] at hg
        rcases hg with hg | hg | hg
        · exact absurd (hv1 K) hg
        · exact absurd (hv2 K) hg
        · rw [hssj K] at hg; exact .inl (hdb0 hg)
      · intro K _ jm' cm' js' hs' he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        exact ⟨hv1 K, hv2 K⟩
    isplitl [Hf0]; · iunfold dataFresh; iexact Hf0
    isplitl [HKL Hwt Huk]
    · iunfold dataFirstLife; ileft
      isplitr; · ipureintro; exact htie
      -- (#92 D28 (1) C6 (b2)) the payload unkeyed, the generation's mark unshot (the first start's re-key shoots it)
      isplitl [HKL Huk]
      · iapply dataKBLeftU_un _ g; iframe HKL Huk
      iexact Hwt
    isplitl [Hx Htk1 Htk2 Hlt]
    · iexists 0
      isplitl [Hx Htk1 Htk2 Hlt]
      · iframe Hx
        isplitl [Htk1]
        · iunfold dataTakeFree; iexact Htk1
        isplitl [Htk2]
        · iunfold dataTakeFree; iexact Htk2
        iapply dataLiveReg_empty; iexact Hlt
      ipureintro; exact ⟨rfl, fun _ _ => Nat.zero_le _⟩
    isplitl [Hcd1 Hcm1 Hq1 Hq2 Hdb1 Hdr1]
    · iunfold dataDirsF
      isplitr
      · ipureintro
        refine ⟨hjd, hrw, hclean, hlen, fun K _ => ?_, fun h => by cases h⟩
        refine ⟨?_, ?_, .inr ⟨JA, DirCl.split go!"snap" h2 hm, some (JB, hs), rfl, hv1 K, ?_, ?_,
          .inr ⟨JB, hs, rfl, hv2 K, ?_⟩⟩⟩
        · intro b' hb
          by_cases e : b' = go!"member"
          · subst e; simp
          · rw [hv1' K b' e] at hb; exact hid b' hb
        · have h' := htd
          unfold touchP at h' ⊢
          rw [hv1' K _ (by decide)]; exact h'
        · intro b' hb
          by_cases e : b' = go!"snap"
          · subst e; simp
          · rw [hv2' K b' e] at hb; exact him b' hb
        · have h' := htm
          unfold touchP at h' ⊢
          rw [hv2' K _ (by decide)]; exact h'
        · rw [hssj K]; exact hdbc
      isplitl [Hq1 Hcd1]
      · unfold dataRowOwn
        simp only [DataSub.snapMade, ↓reduceIte]
        iexists ((1 : Qp).half).half
        unfold DirCl.ownX
        isplitl [Hq1]; · iexact Hq1
        iexact Hcd1
      isplitl [Hq2 Hcm1 Hdb1]
      · simp only [dataSubRowF, dataSubRowA, Bool.false_eq_true, ↓reduceIte]
        iframe Hdb1
        iexists ((1 : Qp).half).half
        unfold DirCl.ownX
        isplitl [Hq2]; · iexact Hq2
        iexact Hcm1
      iframe Hlb Hdr1
      ipureintro
      intro jm' cm' ss' he
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      refine ⟨hv1 _, fun js' hs' he' => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      exact hv2 _
    isplitl [Hkf Hk1 Hv1]
    · simp only [dataDbFirstF, dataDbFirst]
      isplitr
      · ipureintro; left; intro xe hxe; rw [hents] at hxe; cases hxe
      iframe Hkf Hk1
      iexists jd0, jd0; iunfold dataView; iexact Hv1
    isplitl [Htk0]
    · simp only [dataSnapsW, dataSnapsB, Bool.false_eq_true, DataSub.snapMade, ↓reduceIte]
      iexists γk0
      iframe Htk0
      iunfold dataPin; iexact Hpin
    iexists ((∅ : backend.Data), (∅ : backend.Data))
    iframe Hdb
    iexists ((0, (∅ : backend.Data)) : Nat × backend.Data)
    iframe Hdt
    isplitl [Hrt]; · iunfold dataLive; iexact Hrt
    iunfold dataCoW; iexists _; iexact Hco
  ihave Hauth : iprop(ghostMapAuth c.γd 1 (∅ : GMap w64 Unit) ∨ ∃ γk : GName, dataPin g.γps γk) $$ []
  · iright; iexists γk0; iunfold dataPin; iexact Hpin
  imodintro
  iunfold dataBootFOut
  iexists γt, g
  iframe Htt Hauth
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  isplitr
  · iunfold isDataStore
    isplitr; · iexact Hst
    iunfold dataH
    isplitr; · iexact Hsi
    iexact Hreg
  isplitl [Ha2 Hv2 Hp0 Hq HqS Hk2 Hpre Hfo Hcd2 Hcm2 Htd Htm Hdr2 Hdb2]
  · iunfold dataCodeF
    iright
    iunfold dataCodeFS
    iframe Ha2
    iexists jd0, jd0, jd0
    isplitl [Hv2]; · iunfold dataView; iexact Hv2
    iframe Hp0 Hk2 Hpre Hoi Hab Hfo
    isplitr; · iexists js0; simp only [osSpineDur]; iexact Hsp0
    isplitl [Hq]; · iexists qc.half; rw [← hk]; iexact Hq
    isplitl [Hdr2 Hdb2 HqS]
    · iexists _
      iframe Hdr2
      iexists JA, DirCl.split go!"snap" h2 hm, JB, hs
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      iframe Hdb2
      isplitr
      · iexists 0; iframe Hlb; ipureintro
        simp [NamesH.next, hents]
      isplitr; · rw [hsc]; iexact HpS
      iexists qc.half; iexact HqS
    iexists JA, hd, hm
    isplitr; · ipureintro; exact ⟨hid, him⟩
    isplitr
    · rw [osSpineDur_cons]; iexists h1, JA; iframe HA HnA
      isplitr; · ipureintro; exact hAc
      rw [osSpineDur_nil]; ipureintro; rfl
    iframe Hcd2 Htd Hcm2 Htm
  isplitl [Hfm]
  · iunfold dataFresh; iexact Hfm
  ipureintro; exact hpend

/-- **The data store at `first` from the boot's data rows** (`compLeft_split`'s: the data directory's path claim, and its
whole call permission (`dataBootF`) or, at a crash-made disk whose `member/snap` exists, the durable spine
(`dataBootF_snapLeft`)). -/
theorem dataBootF_rows (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (d : DataAbs) (b : DbFresh) (E : CoPset)
    (γbn γpn γwt : GName) (hE : ↑osShN ⊆ E) (nec : FsNoErrAll)
    (hrw : c.dd ≠ c.rw) (hclean : cleanAbsPath c.dd) (hlen : c.dd.length < 4096) (htie : freshTie cl.C d b) :
    ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
      iprop(dataIdle L c cl false d -∗ dataCarry L c cl false d -∗ dataFresh c.γf (1 : Qp).half b -∗
        osSharedInv (L := atCtxD L) c.R -∗
        (∃ jd : Ino, osPathS (L := atCtxD L) c.R c.dd (DFrac.own 1) jd ∗
          (osCallPerm (L := atCtxD L) (callKey c.R c.dd) 1 ∨ ∃ js : Ino, osSpineDur jd [go!"member", go!"snap"] js)) -∗
        osInv (L := atCtxD L) -∗ osAboveInv (L := atCtxD L) -∗ token γwt ={E}=∗ dataBootFOut L c cl d b γbn γpn γwt)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hidle Hcar Hf #Hsi Hr #Hosi #Hab Hwt
  icases Hr with ⟨%jd, Hp, (Hcp | ⟨%js, Hsp⟩)⟩
  · iunfold dataBootFOut
    iapply (dataBootF L c cl d b E γbn γpn γwt hE hrw hclean hlen htie) $$ Hidle Hcar Hf Hsi Hcp Hosi Hab Hwt
  · iapply (dataBootF_snapLeft L c cl d b E γbn γpn γwt hE nec hrw hclean hlen htie) $$ Hidle Hcar Hf Hsi [Hp Hsp] Hab Hwt
    iexists jd, js
    iframe Hp Hsp

end bootF

end Robust
end EtcdGrove
end Perennial
