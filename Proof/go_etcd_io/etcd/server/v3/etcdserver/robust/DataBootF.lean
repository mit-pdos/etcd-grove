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
  which refutes received images (`d.snaps = ∅`) and is handed back;
- the whole call permission of the data directory's key (`compLeft_split`'s first arm, `dataCodeF`'s), which refutes
  `dataIdleFresh`'s third arm (`member/snap` left by a crash: its `dataSnapCall` holds a share of the same key). That
  arm, `compLeft_split`'s spine arm, is `dataBootF_snapLeft`, an open case (`sorry`) until snap-lend R2 (#92, "gap 4",
  ruled (ii) in 7576014048); `dataBootF_rows` takes either.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataBirth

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

/-- **No received image against the empty map authority** (`compX.unborn`'s left arm): the carry's images are each
saved at `c.γd` (`dataSnapsC`), so with the authority whole at `∅` there are none; the authority is kept. -/
theorem dataSnapsC_empty (c : DataN) (d : DataAbs) :
    ghostMapAuth (GF := GF) c.γd 1 (∅ : GMap w64 Unit) ∗ dataSnapsC c d ⊢
      ghostMapAuth c.γd 1 (∅ : GMap w64 Unit) ∗ ⌜d.snaps = ∅⌝ ∗
        ∃ S : GMap w64 backend.Data, ghostMapAuth c.γs 1 S := by
  unfold dataSnapsC
  by_cases h : d.snaps = ∅
  · iintro ⟨Ha, (⟨%S, HS, -, -⟩ | ⟨-, HS⟩)⟩
    · iframe Ha; isplitr; · ipureintro; exact h
      iexists S; iexact HS
    · iframe Ha; isplitr; · ipureintro; exact h
      iexists ∅; iexact HS
  · have hk : ∃ k, d.snaps !! k ≠ none := by
      rw [GMap.mapEmpty] at h
      exact Classical.not_forall.1 h
    obtain ⟨k, hk⟩ := hk
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hk
    iintro ⟨Ha, (⟨%S, -, -, Hm⟩ | ⟨%he, -⟩)⟩
    · ihave Hk := (BigSepM.bigSepM_lookup (Φ := fun (i : w64) (_D : backend.Data) => snapSaved (GF := GF) c.γd i)
        hv) $$ Hm
      iunfold snapSaved at Hk
      ihave %hl := ghost_map_lookup $$ Ha Hk
      exfalso
      simp at hl
    · iexfalso; ipureintro; exact h he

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
token and saved predicates (`dataMdG`'s `g.γfo`, `g.γfic`, `g.γfout`, at the client's `cl.IC`/`cl.Out`), and the idle's
`d.pend = none` (`memBootFK.law`'s premise). -/
theorem dataBootF (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (d : DataAbs) (b : DbFresh) (E : CoPset)
    (γbn γpn γwt : GName) (hE : ↑osShN ⊆ E)
    (hrw : c.dd ≠ c.rw) (hclean : cleanAbsPath c.dd) (hlen : c.dd.length < 4096)
    -- (gap 2, #92 7575710053) the lifecycle's tie at the member's stage
    (htie : freshTie cl.C d b) :
    ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
      iprop(dataIdle L c cl false d -∗ dataCarry L c cl false d -∗ dataFresh c.γf (1 : Qp).half b -∗
        -- (gap 1, #92 7575710053) the snapshot map's authority, `compX.unborn`'s left arm
        ghostMapAuth c.γd 1 (∅ : GMap w64 Unit) -∗
        osSharedInv (L := atCtxD L) c.R -∗ osCallPerm (L := atCtxD L) (callKey c.R c.dd) 1 -∗ token γwt ={E}=∗
      ∃ (γt : GName) (g : DataG), ⌜g.γbn = γbn ∧ g.γpn = γpn ∧ g.γwt = γwt⌝ ∗
        isDataStore c cl g γt ∗ token γt ∗ dataCodeF c g d ∗ dataFresh c.γf (1 : Qp).half b ∗
        ghostMapAuth c.γd 1 (∅ : GMap w64 Unit) ∗ token g.γfo ∗
        savedPredOwn g.γfic DFrac.discard (fun p : backend.Data × backend.Data => cl.IC p.1 p.2) ∗
        savedPredOwn g.γfout DFrac.discard cl.Out ∗ ⌜d.pend = none⌝)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hidle Hcarry Hfm Hauth #Hsi Hcp Hwt
  iunfold dataIdle at Hidle
  icases Hidle with ⟨%hpend, Hidle⟩
  isimp only [Bool.false_eq_true, ↓reduceIte] at Hidle
  iunfold dataIdleFresh at Hidle
  icases Hidle with ⟨%jd, %h, %blank, %hj, %hn, Ht, Hidle⟩
  obtain ⟨hjd, hsd⟩ := hj
  ihave %ht := touchLeft_touchP' h $$ Ht
  -- the carry: the lifecycle's half (at the member's stage), the payload left, the floor at `0`, the images
  iunfold dataCarry at Hcarry
  isimp only [Bool.false_eq_true, ↓reduceIte] at Hcarry
  icases Hcarry with ⟨⟨⟨%b0, Hf0, %_hb0⟩, HKL⟩, ⟨%x, Hx, %hx⟩, HsC⟩
  have hx0 : x = 0 := hx.2.2 (by trivial)
  subst hx0
  iunfold dataFresh at Hf0 Hfm
  icombine Hf0 Hfm gives %hbb
  obtain ⟨-, hbb⟩ := hbb
  injection hbb with hbb
  subst b0
  icases dataSnapsC_empty c d $$ [Hauth HsC] with ⟨Hauth, %hsn, HS⟩
  · iframe Hauth HsC
  -- the rows: the data directory's (and `member`'s) claims in halves, the shape at the bound `0`; `member/snap`
  -- refuted by the whole call permission
  ihave Hrows : iprop(∃ (cd : DirCl) (ms : DataSub), ⌜dataLeftHA jd cd ms 0 false ∧ dataMsTie jd cd ms ∧
      DataSub.snapMade ms = false ∧ d.db.getD ∅ = ∅⌝ ∗ cd.own jd (1 : Qp).half ∗
      dataSubRowA false (1 : Qp).half (1 : Qp).half ms ∗ dataRowC ((jd, cd, ms, ∅) : Ino × DirCl × DataSub × backend.Data) ∗
      osCallPerm (L := atCtxD L) (callKey c.R c.dd) 1) $$ [Hidle Hcp]
  · icases Hidle with (⟨Hd, %hm0⟩ | ⟨%jm, %hm, %hjm, Hmi⟩)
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
      iexact Hcp
    · obtain ⟨hjm1, hjm2⟩ := hjm
      iunfold dataMemberIdle at Hmi
      icases Hmi with ⟨%hnm, Htm, Hmi⟩
      ihave %htm := touchLeft_touchP' hm $$ Htm
      icases Hmi with (⟨Hd, Hm, %hs0⟩ | ⟨%js, %hs, %hjs, -, -, Hcall, -, -, -⟩)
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
        iexact Hcp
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
  icases Hrows with ⟨%cd, %ms, %hrows, Hcd, Hsub, Hrc, Hcp⟩
  obtain ⟨hlh, hmt, hsm, hdb0⟩ := hrows
  -- fresh names
  imod osPathS_root (L := atCtxD L) c.R c.dd jd (DFrac.own 1) hjd hE $$ Hsi with Hpath
  imod osCommitLb_zero (L := atCtxD L) with Hlb
  imod ghostVar_alloc (GF := GF) (((∅ : backend.Data), (∅ : backend.Data)) : backend.Data × backend.Data)
    with ⟨%γdb, Hdb⟩
  imod ghostVar_alloc (GF := GF) ((0, (∅ : backend.Data)) : Nat × backend.Data) with ⟨%γdt, Hdt⟩
  imod dghostVar_alloc (GF := GF) (none : Option Ino) with ⟨%γk, Hk⟩
  icases dghostVar_split γk (none : Option Ino) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) $$ [Hk]
    with ⟨Hk1, Hk2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hk
  imod dghostVar_alloc (GF := GF) (none : Option GName) with ⟨%γps, Hps⟩
  icases dghostVar_split γps (none : Option GName) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) $$ [Hps]
    with ⟨Hps1, Hps2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hps
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Ino × backend.Data × GName) with ⟨%γpr, Hpr⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := GName × Ino) with ⟨%γpk, Hpk⟩
  imod token_alloc (GF := GF) with ⟨%γt, Htt⟩
  imod ghostVar_alloc (GF := GF) d with ⟨%γa, Ha⟩
  icases ghostVar_split_half γa (1 : Qp) d $$ Ha with ⟨Ha1, Ha2⟩
  imod ghostVar_alloc (GF := GF) ((DataPh.first, jd, jd) : DataView) with ⟨%γv, Hv⟩
  icases ghostVar_split_half γv (1 : Qp) ((DataPh.first, jd, jd) : DataView) $$ Hv with ⟨Hv1, Hv2⟩
  imod ghostVar_alloc (GF := GF) ((jd, cd, ms, ∅) : Ino × DirCl × DataSub × backend.Data) with ⟨%γdr, Hdr⟩
  icases ghostVar_split_half γdr (1 : Qp) ((jd, cd, ms, ∅) : Ino × DirCl × DataSub × backend.Data) $$ Hdr
    with ⟨Hdr1, Hdr2⟩
  -- (H7-birth, (β′)) the first generation's take token, whole at `(none, 0)`
  imod dataTakeFirst_alloc (GF := GF) with ⟨%γtk, Htk1, Htk2⟩
  -- (H7-dataB) the first open's token and saved predicates
  imod token_alloc (GF := GF) with ⟨%γfo, Hfo⟩
  imod saved_pred_alloc (GF := GF) (fun p : backend.Data × backend.Data => cl.IC p.1 p.2) DFrac.discard
    DFrac.valid_discard with ⟨%γfic, #Hfic⟩
  imod saved_pred_alloc (GF := GF) cl.Out DFrac.discard DFrac.valid_discard with ⟨%γfout, #Hfout⟩
  let g : DataG := ⟨γps, γpr, γpk, γk, γdb, γa, γv, γdr, γbn, γpn, γwt, γtk, γfo, γfic, γfout, γdt⟩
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
    $$ [Ha1 Hf0 HKL Hwt Hx Htk1 Htk2 Hcd Hsub Hlb Hdr1 Hk1 Hv1 Hps1 HS Hdb Hdt] with #Hst
  · inext
    ileft
    iunfold dataRep
    iexists d
    isplitl [Ha1]; · iexact Ha1
    iexists .first
    simp only [dataBodyAt]
    iexists false, jd, cd, ms, 0, ∅, b
    isplitr
    · ipureintro
      exact ⟨.inl ⟨hdb0, .inl hpend⟩, fun _ _ _ => .inl hdb0, hsn⟩
    isplitl [Hf0]; · iunfold dataFresh; iexact Hf0
    isplitl [HKL Hwt]
    · iunfold dataFirstLife; ileft
      iframe HKL
      isplitr; · ipureintro; exact htie
      iexact Hwt
    isplitl [Hx Htk1 Htk2]
    · iexists 0
      isplitl [Hx Htk1 Htk2]
      · iframe Hx
        isplitl [Htk1]
        · iunfold dataTakeFree; iexact Htk1
        · iunfold dataTakeFree; iexact Htk2
      ipureintro; exact ⟨rfl, fun _ _ => Nat.zero_le _⟩
    isplitl [Hcd Hsub Hlb Hdr1]
    · iunfold dataDirs
      isplitr; · ipureintro; exact ⟨hjd, hrw, hclean, hlen, hlh⟩
      iframe Hcd Hsub Hlb Hdr1
      ipureintro; exact hmt
    isplitl [Hk1 Hv1]
    · iapply dataDbFirst_noSnap c g false ms 0 hsm
      iframe Hk1
      iexists jd, jd; iunfold dataView; iexact Hv1
    isplitl [Hps1 HS]
    · rw [hsm]
      simp only [dataSnapsB, Bool.false_eq_true, ↓reduceIte]
      isplitr; · ipureintro; exact hsn
      isplitl [Hps1]
      · iunfold dataPinNone; iexact Hps1
      iexact HS
    iexists ((∅ : backend.Data), (∅ : backend.Data))
    iframe Hdb
    iexists ((0, (∅ : backend.Data)) : Nat × backend.Data)
    iexact Hdt
  imodintro
  iexists γt, g
  iframe Htt Hauth Hfo Hfic Hfout
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  isplitr
  · iunfold isDataStore
    isplitr; · iexact Hst
    iunfold dataH
    isplitr; · iexact Hsi
    iexact Hreg
  isplitl [Ha2 Hv2 Hpath Hcp Hk2 Hdr2 Hrc]
  · iunfold dataCodeF
    iframe Ha2
    iexists jd, jd, jd
    isplitl [Hv2]; · iunfold dataView; iexact Hv2
    iframe Hpath Hcp Hk2
    iexists ((jd, cd, ms, ∅) : Ino × DirCl × DataSub × backend.Data)
    isplitr
    · ipureintro
      refine ⟨dataJsTouchOnly_of_nil _ (fun jm cm js hs he => ?_), rfl⟩
      simp only at he
      subst he
      simp [DataSub.snapMade] at hsm
    iframe Hdr2 Hrc
  isplitl [Hfm]
  · iunfold dataFresh; iexact Hfm
  ipureintro; exact hpend

/-- **`dataBootF`'s outcome** (named for its entry points `dataBootF_snapLeft` and `dataBootF_rows`). -/
def dataBootFOut (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (d : DataAbs) (b : DbFresh) (γbn γpn γwt : GName) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γt : GName) (g : DataG), ⌜g.γbn = γbn ∧ g.γpn = γpn ∧ g.γwt = γwt⌝ ∗
    isDataStore c cl g γt ∗ token γt ∗ dataCodeF c g d ∗ dataFresh c.γf (1 : Qp).half b ∗
    ghostMapAuth c.γd 1 (∅ : GMap w64 Unit) ∗ token g.γfo ∗
    savedPredOwn g.γfic DFrac.discard (fun p : backend.Data × backend.Data => cl.IC p.1 p.2) ∗
    savedPredOwn g.γfout DFrac.discard cl.Out ∗ ⌜d.pend = none⌝)

/-- (#92 item 4, gap 4: **OPEN**, `sorry`; SCAFFOLD's row) **The data store at `first` with `member/snap` left by a crash**
(`dataIdleFresh`'s third arm; `compLeft_split`'s spine disjunct: the data directory's durable spine to `member/snap` in
place of its whole call permission). The idle's `dataSnapCall` holds a share of the data directory's call key and the
snapshot directory's raw rows (`snapDirRawNA`); `dataCodeF` takes the key's permission whole, so the store cannot be
allocated with the snapshot directory's invariant carved (`dataSnapsB … true`). Ruled (ii) (proving-2, #92 7576014048):
snap-lend R2 (`dataDirs`' made-but-uncarved flag `w`: at `w = true` the body is `dataSnapsB … false` with `member/snap`
made and its rows raw, and code's permission is reassembled from `dataSnapCall` and the raw rows' share, the ledger's
(α)), with `dataBody_crash_first`'s kept-`member/snap` arm over a new `snapDirRawNA` crash lemma. Classification: a
spec/proof gap, not an etcd bug (#92 7575986650: `TouchDirAll` accepts the existing directory, `bootstrap.go:63-69/:243`;
the Go test `TestBootFreshMetaOnlyBackend` boots from it). -/
theorem dataBootF_snapLeft (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (d : DataAbs) (b : DbFresh) (E : CoPset)
    (γbn γpn γwt : GName) (hE : ↑osShN ⊆ E)
    (hrw : c.dd ≠ c.rw) (hclean : cleanAbsPath c.dd) (hlen : c.dd.length < 4096) (htie : freshTie cl.C d b) :
    ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
      iprop(dataIdle L c cl false d -∗ dataCarry L c cl false d -∗ dataFresh c.γf (1 : Qp).half b -∗
        ghostMapAuth c.γd 1 (∅ : GMap w64 Unit) -∗ osSharedInv (L := atCtxD L) c.R -∗
        (∃ jd js : Ino, osPathS (L := atCtxD L) c.R c.dd (DFrac.own 1) jd ∗ osSpineDur jd [go!"member", go!"snap"] js) -∗
        token γwt ={E}=∗ dataBootFOut L c cl d b γbn γpn γwt)) := by
  sorry

/-- **The data store at `first` from the boot's data rows** (`compLeft_split`'s: the data directory's path claim, and its
whole call permission (`dataBootF`) or, at a crash-made disk whose `member/snap` exists, the durable spine
(`dataBootF_snapLeft`, open)). -/
theorem dataBootF_rows (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (d : DataAbs) (b : DbFresh) (E : CoPset)
    (γbn γpn γwt : GName) (hE : ↑osShN ⊆ E)
    (hrw : c.dd ≠ c.rw) (hclean : cleanAbsPath c.dd) (hlen : c.dd.length < 4096) (htie : freshTie cl.C d b) :
    ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
      iprop(dataIdle L c cl false d -∗ dataCarry L c cl false d -∗ dataFresh c.γf (1 : Qp).half b -∗
        ghostMapAuth c.γd 1 (∅ : GMap w64 Unit) -∗ osSharedInv (L := atCtxD L) c.R -∗
        (∃ jd : Ino, osPathS (L := atCtxD L) c.R c.dd (DFrac.own 1) jd ∗
          (osCallPerm (L := atCtxD L) (callKey c.R c.dd) 1 ∨ ∃ js : Ino, osSpineDur jd [go!"member", go!"snap"] js)) -∗
        token γwt ={E}=∗ dataBootFOut L c cl d b γbn γpn γwt)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hidle Hcar Hf Ha #Hsi Hr Hwt
  icases Hr with ⟨%jd, Hp, (Hcp | ⟨%js, Hsp⟩)⟩
  · iunfold dataBootFOut
    iapply (dataBootF L c cl d b E γbn γpn γwt hE hrw hclean hlen htie) $$ Hidle Hcar Hf Ha Hsi Hcp Hwt
  · iapply (dataBootF_snapLeft L c cl d b E γbn γpn γwt hE hrw hclean hlen htie) $$ Hidle Hcar Hf Ha Hsi [Hp Hsp] Hwt
    iexists jd, js
    iframe Hp Hsp

end bootF

end Robust
end EtcdGrove
end Perennial
