/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M5 first-start item; branch `robust-birth/2026-12-09`, not for landing).** The data store's
birth at a first start, `moved → run true` (ledger "#92 H7-birth: the first generation's take token in the pre-birth
arms"; SCAFFOLD's M5/first-start row "the first generation's take token").

The data side does nothing in Go at the birth: it is a ghost step of the member's birth, at the first synced non-blank
`Save` (raftNode.start's first `r.storage.Save`, the WAL's `sync`, where `walFresh_birth` fires; F12's birth point,
#92 7562627096). That step (unwritten) opens `memberInvR`'s not-born arm at `.pending md`, whose `phaseOk` gives the
member's `dataFresh` half at `.stage D` with `dbLive D`, and closes it at the born arm with `walSaved md ∗ dataBorn`;
`dataStore_birth` is its data part. Before it the backend is open since `NewServer`'s bootstrap (`.moved`).

The first generation's take token `γtk` ((β′)): the pre-birth arms hold it whole at `(none, 0, none)` (`dataTakeFree g
0`, both halves; the `.first` allocator allocates it, `dataTakeFirst_alloc`), with the empty live-take registry
(`dataLiveReg g 0 none`, liveinst T1); the birth puts one half and the registry in the born floor `dataFloorT c cl g 0`
(`dataFloorA_T`, `x = x0 = 0`) and hands the other to code: a first start takes no revival snapshot, but the half is
code's ceiling for a live take (liveinst T1, D-T1.4′).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

section birth
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **The first generation's take token** (the `.first` allocator's piece, `I_comp_boot_fresh`): a fresh `γtk` at
`(none, 0, none)` in two halves, i.e. `dataTakeFree g 0 ∗ dataTakeFree g 0` at any `g` with `g.γtk = γtk`. -/
theorem dataTakeFirst_alloc :
    ⊢ |==> ∃ γtk : GName,
      dghostVar (GF := GF) γtk (DFrac.own (1 : Qp).half) ((none, 0, none) : DataTk) ∗
      dghostVar γtk (DFrac.own (1 : Qp).half) ((none, 0, none) : DataTk) := by
  imod dghostVar_alloc (GF := GF) ((none, 0, none) : DataTk) with ⟨%γtk, Ht⟩
  imodintro
  iexists γtk
  iapply dghostVar_split γtk ((none, 0, none) : DataTk) (DFrac.own (1 : Qp).half)
    (DFrac.own (1 : Qp).half)
  rw [DFrac.op_own, Qp.half_add_half]
  iexact Ht

/-- **The birth at the body** (`moved` → `run true`): with the member's half of the lifecycle at a stage `D` with
`dbLive D` (`phaseOk`'s pending arm), the two halves of `c.γf` agree, the tie gives `dbLive` of both data, and they are
discarded at `none` (`dataBorn`); the floor `0` with one half of the take token is the born floor (`dataFloorA_T`); the
backend's keep, open, is `dataBkRun … true`; the first start's directory rows and the file's one-shot are dropped. The
body's view is lent and taken back at `(.run true, J, i0)`. Out: `dataBorn`, code's half of the take token (its live
take's ceiling), and
the commit invariant's pin (for the client's `dataRunC`). -/
theorem dataBody_moved_run (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) (J i0 : Ino) (bm : DbFresh)
    (hbm : ∃ D, bm = .stage D ∧ dbLive D) :
    dataBodyAt c cl g d .moved ∗ dataFresh c.γf (1 : Qp).half bm ⊢
      ∃ v0 : DataView, dataView g v0 ∗ (⌜v0 = (DataPh.moved, J, i0)⌝ -∗ dataView g (DataPh.run true, J, i0) ==∗
        dataBodyAt c cl g d (DataPh.run true, J, i0).1 ∗
          iprop(dataBorn c.γf ∗ dataTakeFree g 0 ∗ (∃ γo : GName, dataPinK g.γpk (γo, i0, g.o)) ∗
            dataCurOwn g g.o)) := by
  simp only [dataBodyAt]
  iintro ⟨⟨%blank, %jd, %cd, %ms, %n, %Dd, %J', %i1, %Dl, %Dc, %b, %x, %htie, Hfr, ⟨Hfl, Ht1, Ht2, Hreg⟩, Hdirs, Hsp,
    Hdn, Hbo, -, Hγ, Hsn, Hlv⟩, Hfm⟩
  obtain ⟨hdbt, hfrt, hx1, hx2, hx0⟩ := htie
  subst hx0
  iunfold dataDirs at Hdirs
  icases Hdirs with ⟨%hdirs, -⟩
  iunfold dataDbNameV at Hdn
  icases Hdn with ⟨Hdn, Hv⟩
  iexists (DataPh.moved, J', i1)
  iframe Hv
  iintro %he Hv
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, rfl⟩ := he
  -- the lifecycle: the member's half agrees with the body's, at a live stage
  iunfold dataFresh at Hfr Hfm
  icases dghostVar_agree c.γf _ _ _ _ $$ Hfr Hfm with %hbe
  simp only [Option.some.injEq] at hbe
  subst hbe
  obtain ⟨D, rfl, hD⟩ := hbm
  simp only [freshTie] at hfrt
  have hout := dataDbTie_out hdbt
  have hlDl : dbLive Dl := hfrt.2.2.2 hD Dl hout.1
  have hlDc : dbLive Dc := hfrt.2.2.2 hD Dc hout.2
  -- the birth: the lifecycle's one-shot discarded at `none`
  imod dghostVar_update_halves (none : Option DbFresh) c.γf _ _ $$ Hfr Hfm with ⟨H1, -⟩
  imod dghostVar_persist $$ H1 with #Hborn
  -- the born floor at `0`, with the body's half of the take token
  icases dataFloorA_T c cl g 0 0 noRec (Nat.le_refl 0) $$ [Hfl Ht1 Hreg] with Hfl
  · iframe Hfl Ht1; iexact Hreg
  -- the backend's keep, open: its pin for the client
  iunfold dataBkOpen at Hbo
  icases Hbo with ⟨%γo, #Hpin, Ht, Hlc⟩
  -- (P15 (b) (C)) the body's whole `γco` at the first open, split: code's half `dataCurOwn g g.o`
  icases Hlv with ⟨Hlv, Hco⟩
  imod dataCoW_give g g.o $$ Hco with ⟨Hc1, Hc2⟩
  ihave Hc1 : iprop(dataCoRun g true g.o) $$ [Hc1]
  · iunfold dataCoRun; iframe Hc1; ileft; ipureintro; rfl
  imodintro
  isplitl [Hfl Hsp Hdn Hv Ht Hlc Hγ Hsn Hlv Hc1]
  · iexists jd, J', i1, Dl, Dc, 0, g.o
    isplitr; · ipureintro; exact ⟨hdbt, hdirs.1, fun _ => hx1, fun _ => hx2, hlDl, hlDc⟩
    isplitr; · iunfold dataBorn; iexact Hborn
    iframe Hfl Hsp Hγ Hsn Hlv Hc1
    isplitl [Hdn Hv]
    · iunfold dataDbNameV; iframe Hdn Hv
    simp only [dataBkRun, ↓reduceIte]
    iunfold dataBkOpen
    iexists γo
    iframe Hpin Ht Hlc
  isplitr; · iunfold dataBorn; iexact Hborn
  iframe Ht2 Hc2
  iexists γo
  iexact Hpin

/-- **`dataStore_viewStep` with an update in the body step, at a mask `E ⊇ dataN`** (the birth's discard of the
lifecycle needs the body's half, inside the store). -/
theorem dataStore_viewStepU (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (v v' : DataView)
    (A B : IProp GF) (E : CoPset) (hE : ↑dataN ⊆ E)
    (hstep : dataBodyAt c cl g d v.1 ∗ A ⊢
      ∃ v0 : DataView, dataView g v0 ∗ (⌜v0 = v⌝ -∗ dataView g v' ==∗ dataBodyAt c cl g d v'.1 ∗ B)) :
    ⊢ isDataStore c cl g γt -∗ dataView g v -∗ ghostVar g.γa (1 : Qp).half d -∗ A -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ={E}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataView g v' ∗ ghostVar g.γa (1 : Qp).half d ∗ B := by
  iintro #Hs Hv Ha HA Hnc
  iunfold isDataStore at Hs
  icases Hs with ⟨#Hinv, -⟩
  imod inv_acc (E := E) hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRep at Hrep
  icases Hrep with ⟨%d', Hw, %ph, Hb⟩
  icases ghostVar_agree g.γa _ _ _ _ $$ Ha Hw with %hd
  subst hd
  icases dataBody_view c cl g d ph $$ Hb with ⟨%bv, %hph, Hbv, Hbk⟩
  icases dataView_agree g v bv $$ Hv Hbv with %hv
  subst hv
  ihave Hb := Hbk $$ Hbv
  subst hph
  icases hstep $$ [Hb HA] with ⟨%v0, Hv0, Hk⟩
  · iframe Hb HA
  icases dataView_agree g v v0 $$ Hv Hv0 with %h0
  imod dataView_update g v v0 v' $$ Hv Hv0 with ⟨Hv, Hv'⟩
  imod Hk $$ %h0.symm Hv' with ⟨Hb, HB⟩
  imod Hclose $$ [Hw Hb] with -
  · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists v'.1; iexact Hb
  imodintro
  iframe Hnc Hv Ha HB

/-- **The data store's birth at a first start** (`moved` → `run true`, the data part of the member's birth at the first
synced non-blank `Save`): the client's view at `moved`, its half of the abstract state and the member's half of the
lifecycle at a live stage (`phaseOk (.pending md) bm`'s) give `dataBorn` (for the member invariant's born arm), the
client's run-side form (`dataRunC`, as a restart's after its open), and code's half of the first generation's take
token (its live take's ceiling, liveinst T1). -/
theorem dataStore_birth (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Ino)
    (bm : DbFresh) (hbm : ∃ D, bm = .stage D ∧ dbLive D) (E : CoPset) (hE : ↑dataN ⊆ E) :
    ⊢ isDataStore c cl g γt -∗ dataView g (DataPh.moved, J, i0) -∗ ghostVar g.γa (1 : Qp).half d -∗
      dataFresh c.γf (1 : Qp).half bm -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ={E}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataBorn c.γf ∗
        (∃ γo : GName, dataRunC c cl g γt d J i0 γo) ∗ dataTakeFree g 0 := by
  iintro #Hs Hv Ha Hf Hnc
  imod dataStore_viewStepU c cl g γt d (DataPh.moved, J, i0) (DataPh.run true, J, i0)
    (dataFresh c.γf (1 : Qp).half bm)
    iprop(dataBorn c.γf ∗ dataTakeFree g 0 ∗ (∃ γo : GName, dataPinK g.γpk (γo, i0, g.o)) ∗ dataCurOwn g g.o) E hE
    (dataBody_moved_run c cl g d J i0 bm hbm) $$ Hs Hv Ha Hf Hnc
    with ⟨Hnc, Hv, Ha, #Hborn, Ht, ⟨%γo, #Hpin⟩, Hco⟩
  imodintro
  iframe Hnc Hborn Ht
  iexists γo
  iunfold dataRunC
  iframe Hs Hborn Ha Hv Hpin Hco

end birth

end Robust
end EtcdGrove
end Perennial

end
