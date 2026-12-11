/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4-B; branch `robust-m4-data/2026-12-09`, not for landing).** The data component's restart:
the born store allocated at the next generation from the crash law's born output (`dataBoot_born`), the pieces of the
restart open the component can prove without the Go calls (`dataPin_addPk`: the commit invariant registered in the
handles' registry; `dataRunOpen_split`: `run false`'s closed file and payload lent to the open, `run true` rebuilt from
the open's keep; the recovery rename's abstract step, `dataRecoverAbs`, and its crash, `dataAbsCrash_ren`), and the
image fact at the end (`dataImageOk`, `imageOk_of_certs` keeping the payload). Defs tier: no Go call is proved here.

Findings for the lead (`robust/SCAFFOLD.md`, section "M4-B"):
- the crash law dropped the client's payload `KBc` (D1, 2026-12-09: now carried, `dataCarry`'s born arm at the
  backend the crash left; `dataBoot_born` takes it from there);
- `γdb` and `γk` cannot be fixed for the component's life: the crash carries neither half of `γdb` nor the shot `γk`,
  and a recovery rename moves `db` to a new inode (D2, 2026-12-09: both are now `DataG`'s, per generation);
- `run false`'s file was `fileHoldsMDur`, which the crash-mode `Open` cannot take (D3, 2026-12-09: now
  `fileHoldsMDurS`); the crash leaves `dataBkLeft` (`S ∨ CI`), so `dataBoot_born` takes the carry's `dbLive D` (D7; until then a premise `D ≠ ∅`) to refute the torn-`init`
  arm (the settled arm `C` gives `S`, `fileHoldsMDurC_S`);
- `run false` held no half of the `γpk` pin, so the open could not set it (D4, 2026-12-09: the pins are registries, a
  pin per open, `dataPin_addPk` registers the open's handle; `dataBoot_born` hands out no pin half);
- `DataPh` has no sub-state for a restart open in flight (the crash-mode open's record from its commit point to the
  commit invariant, `bkOpenRow`) nor for the recovery's stopped/renamed backend (`bkRenRow`); without them the
  restart open cannot be a component spec over `isDataStore` (D5, 2026-12-09: `DataPh.ropen` and `DataPh.ren j`, with
  their crash cases in `dataBody_crash`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.ImageOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

/-! ## The recovery's abstract step (pure) -/

section pure
variable [GooseExts]

/-- **The recovery rename's outcome** (`OpenSnapshotBackend`, `storage/backend.go:66-79`: `<j>.snap.db` renamed over
`db`): the backend is the renamed image's data `Ds`. (D13 (1a), applied by H7 for proving-2, 2026-12-09: keyed by
the image's data `Ds`, `notes/specs-only/ledger.md`; D26 (b) D3/D4, #92 7609291060, 2026-12-11: the recovery reads it
off the take's mark, the registry `γs` and `d.snaps` are gone.) -/
def dataRecoverAbs (d : DataAbs) (Ds : backend.Data) : DataAbs := { d with db := some Ds, pend := none }

/-- **The rename in flight, as a pending commit**: before `syncDir` (`backend.go:75`) a crash keeps the old `db` or the
image's data, which is `DataAbs.pend`'s outcome set. -/
def dataRenPend (d : DataAbs) (Ds : backend.Data) : DataAbs := { d with pend := some Ds }

theorem dataAbsCrash_ren {d d' : DataAbs} {Ds : backend.Data} (hr : d.rest)
    (h : dataAbsCrash (dataRenPend d Ds) d') :
    d' = d ∨ d' = { d with db := some Ds, pend := none } := by
  unfold dataRenPend at h
  unfold DataAbs.rest at hr
  rcases h with rfl | ⟨D, hD, rfl⟩
  · left; cases d; simp_all
  · right; simp only [Option.some.injEq] at hD; subst hD; rfl

/-- The rename's sync settles it at the recovered state, which is at rest. (D26 (b) D4, #92 7609291060, 2026-12-11:
no images' map to keep.) -/
theorem dataRecoverAbs_rest (d : DataAbs) (Ds : backend.Data) :
    (dataRecoverAbs d Ds).rest :=
  rfl

end pure


/-! ## The born store at a restart -/

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- (D8, 2026-12-09) **The claim on `db` at a boot, in two halves**: the idle's whole claim (`dataDbNameW`) splits into
the body's half with the crash promise (`dataDbName`) and code's (`nameAtFQJ` on the backend path at `srvRowShare`,
for `fileutil.Exist`, `newFileM`, `bkRecParts`' `bPathQ`, `fileAtID`), the snapshot directory's path from the durable
spine at `discard` and the idle's call share. -/
theorem dataDbName_share (L : GooseLocalGS GF) (c : DataN) (jd J i0 : Ino) (hjd : (c.dd, jd) ∈ c.R) :
    ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
      iprop(osSharedInv (L := atCtxD L) c.R -∗ osSpineDur jd [go!"member", go!"snap"] J -∗ dataDbNameW J i0 -∗
        dataSnapCall L c -∗ dataDbName J i0 ∗ onFs (nameAtFQJ (config.backendPathOf c.dd) srvRowShare i0 J))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hsi #Hsp Hdn Hcall
  iunfold dataDbNameW at Hdn
  icases Hdn with ⟨%hfs, %h, %hcur, Hn, #Hnc⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  have hsplit := osNames_frac (L := atCtxD L) J (.only [go!"db"]) (1 : Qp).half (1 : Qp).half h
  rw [Qp.half_add_half] at hsplit
  icases hsplit.1 $$ Hn with ⟨Hn1, Hn2⟩
  iunfold dataSnapCall at Hcall
  icases Hcall with ⟨%hpf, #Hinv, %qc, Hc⟩
  obtain ⟨hRok, hfit, hsd⟩ := hpf
  isplitl [Hn1]
  · iunfold dataDbName
    isplitr; · ipureintro; exact ⟨_, hcx⟩
    iexists h
    isplitl [Hn1]
    · iexact Hn1
    iexact Hnc
  rw [onFs_some hcx]
  iunfold nameAtFQJ
  iexists c.R, config.snapDirOf c.dd, go!"db", DFrac.discard, qc, h
  isplitr
  · ipureintro; exact ⟨rfl, by unfold NameOk; decide, hcur, hfit⟩
  iframe Hinv Hsi Hc
  isplitr [Hn2]
  · iunfold osPathS
    iexists c.dd, jd, [go!"member", go!"snap"]
    isplitr
    · ipureintro
      refine ⟨hRok, hjd, ?_, hsd⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> (unfold NameOk; decide)
    iapply osSpineDur_spine
    iexact Hsp
  unfold srvRowShare
  iexact Hn2

/-- **`dataBoot_born`**: at the next generation `L`, from the crash law's born output at `d` (`dataIdle … true d`,
`dataCarry … true d`, which carries the client's payload at the backend's data `D`, D1, unkeyed: `KBc0`; #92 D28 (1)
(α): re-keyed by the restart's first open, `dataBkClosed_key`), the generation's shared
invariant (the carry's `dbLive D`, D7, 2026-12-09: until then a premise `D ≠ ∅`; it refutes `dataBkLeft`'s torn-`init`
arm), allocate the
data store of a new generation `g` at `run false` (the backend closed; `g` holds the payload pair `γdb` and the shot `γk`, D2;
the open's constants `γdt` at `(x, D)`, D10), its
crash-side token `γt` (the caller's crash handler's), and code's halves of the open's and record's pins. Exported
beside it: `dataBorn` and the floor's lower bound at most `D`'s index (D26 (b) D4, #92 7609291060, 2026-12-11: the
received images' saved indices went with `d.snaps`). The
generation's birth mark `walBornG γbn` (the WAL store's, `walBootR.law`'s post; (a′), H7-d11 2026-12-09) names `g.γbn`:
the raw directory's images are guarded by it before its invariant is allocated (`snapDirRaw_mono`). (MR9 check, applied
by H7 2026-12-09) The allocation's restart prefix handle `snapDirPre` at the guarded images, which `bootRestartS`'s pre
takes, is exported (it was dropped). -/
theorem dataBoot_born (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (d : DataAbs) (D : backend.Data)
    (hdb : d.db = some D) (E : CoPset) (γbn γpn γwt : GName) :
    ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
      iprop(dataIdle L c cl true d -∗ dataCarry L c cl true d -∗ osSharedInv (L := atCtxD L) c.R -∗
      walBornG γbn ={E}=∗
      ∃ (γt : GName) (g : DataG), ⌜g.γbn = γbn ∧ g.γpn = γpn ∧ g.γwt = γwt⌝ ∗
        isDataStore c cl g γt ∗ token γt ∗ ghostVar g.γa (1 : Qp).half d ∗
        snapDirPre (config.snapDirOf c.dd) c.γd (dataImgG c cl g) (dataRmG c g) ∗
        dataBorn c.γf ∗ (∃ x : Nat, dataTakeFree g x ∗ monoNatLbOwn c.γix x ∗ ⌜x ≤ cl.idx D⌝) ∗
        ∃ J i0 : Ino, dataView g (.run false, J, i0) ∗
          onFs (nameAtFQJ (config.backendPathOf c.dd) srvRowShare i0 J))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hidle Hcarry #Hsi #Hbn
  iunfold dataIdle at Hidle
  icases Hidle with ⟨%hpend, Hidle⟩
  isimp only [↓reduceIte] at Hidle
  iunfold dataIdleBorn at Hidle
  icases Hidle with ⟨%jd, %J, %i0, %D', %hj, #Hsp, Hdn, Hcall, Hbk, Hkeep⟩
  obtain ⟨hjd, hD'⟩ := hj
  rw [hdb] at hD'
  cases hD'
  iunfold dataCarry at Hcarry
  isimp only [↓reduceIte] at Hcarry
  icases Hcarry with ⟨⟨#Hborn, %D0, %hD0, HKB⟩, %x, Hx, %hx⟩
  obtain ⟨hD0, hlive⟩ := hD0
  rw [hdb] at hD0
  cases hD0
  have hD : D ≠ ∅ := dbLive_ne hlive
  have hxD := hx.1 D hdb
  icases dataFloorA_lb c x $$ Hx with ⟨Hx, #Hxlb⟩
  -- (gap (L), H7-restcrash 2026-12-09, (β′)) `γtk`: the generation's revival take, not yet made, at the boot floor `x`
  -- (`dataTakeFree`): a half in the body's floor, a half code's; allocated before the snapshot directory's invariant,
  -- whose removal facts name its mark (`dataRmG`, M′'s lend)
  imod dghostVar_alloc (GF := GF) ((none, x, none) : DataTk) with ⟨%γtk, Htf⟩
  icases dghostVar_split γtk ((none, x, none) : DataTk) (DFrac.own (1 : Qp).half)
    (DFrac.own (1 : Qp).half) $$ [Htf] with ⟨Htb, Htf⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Htf
  -- (liveinst T1, D-T1.4′) the live-take marks' registry, empty, its authority in the born floor; allocated before the
  -- snapshot directory's invariant, whose removal facts name its marks (`dataRmG`)
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Unit) with ⟨%γlt, Hlt⟩
  -- the snapshot directory's invariant, allocated from its raw form (restcrash option 1)
  iunfold dataDbNameW at Hdn
  icases Hdn with ⟨%hfs, Hdn⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  iunfold dataSnapCall at Hcall
  icases Hcall with ⟨%hcall, #Hoi, Hcp⟩
  -- ((a′)) the images guarded by the generation's birth mark
  ihave Hkeep := snapCrash.snapDirRaw_mono c.R (config.snapDirOf c.dd) c.γd cl.imgC
    (fun i D => iprop(cl.imgC i D)) (fun i : w64 => monoNatLbOwn c.γrm (uint.nat i + 1)) (fun i => iprop(walBornG γbn ∗ (monoNatLbOwn c.γrm (uint.nat i + 1) ∨
      (∃ (Js : Ino) (Dm : backend.Data), iprop(∃ x0 : Nat, dghostVar γtk DFrac.discard ((some (uint.nat i, Js, Dm), x0, none) : DataTk))) ∨
      ghostMapElem γlt i DFrac.discard ()))) $$ [] [] Hkeep
  · iintro !> %i %D0 H; iexact H
  · iintro !> %i H; iframe Hbn; ileft; iexact H
  imod snapCrash.snapDirRaw_alloc (nec := nec) (atCtxD L) c.R (config.snapDirOf c.dd) c.γd
    (fun i D => iprop(cl.imgC i D)) (fun i => iprop(walBornG γbn ∗ (monoNatLbOwn c.γrm (uint.nat i + 1) ∨
      (∃ (Js : Ino) (Dm : backend.Data), iprop(∃ x0 : Nat, dghostVar γtk DFrac.discard ((some (uint.nat i, Js, Dm), x0, none) : DataTk))) ∨
      ghostMapElem γlt i DFrac.discard ()))) E
    $$ Hkeep Hoi Hsi with ⟨Hkeep, Hpre⟩
  ihave Hcall : iprop(dataSnapCall L c) $$ [Hcp]
  · iunfold dataSnapCall
    isplitr; · ipureintro; exact hcall
    iframe Hoi Hcp
  ihave Hdn : iprop(dataDbNameW J i0) $$ [Hdn]
  · iunfold dataDbNameW
    isplitr; · ipureintro; exact ⟨_, hcx⟩
    iexact Hdn
  ihave Hdn2 := dataDbName_share L c jd J i0 hjd $$ Hsi Hsp Hdn Hcall
  icases Hdn2 with ⟨Hdn, Hcode⟩
  -- the closed file
  ihave Hf : iprop(bbolt.fileHoldsMDurS i0 D) $$ [Hbk]
  · iunfold dataBkLeft at Hbk
    icases Hbk with (Hs | Hci)
    · iexact Hs
    iunfold bbolt.fileHoldsMDurCI at Hci
    icases Hci with (Hc | ⟨%h0, -⟩)
    · iapply bbolt.fileHoldsMDurC_S $$ Hc
    · iexfalso; ipureintro; exact hD h0
  -- the snapshot directory's invariant and token
  iunfold snapDirKeep at Hkeep
  icases Hkeep with ⟨%γk, %γl, %γh, #Hinv, Htk⟩
  -- fresh names
  -- (D10) the payload pair `γdb`, whole in the payload; the open's constants `γdt` at `(x, D)`, in halves
  imod ghostVar_alloc (GF := GF) (D, D) with ⟨%γdb, Hdb⟩
  imod ghostVar_alloc (GF := GF) ((x, D) : Nat × backend.Data) with ⟨%γdt, Hdt⟩
  icases ghostVar_split_half γdt (1 : Qp) ((x, D) : Nat × backend.Data) $$ Hdt with ⟨Hdt1, Hdt2⟩
  imod dghostVar_alloc (GF := GF) false with ⟨%γrt, Hrt⟩
  -- (#92 D28 (1) C5) the unkeyed mark, unshot, in the closed payload (the restart's first open shoots it)
  imod dghostVar_alloc (GF := GF) false with ⟨%γuk, Huk⟩
  imod dghostVar_alloc (GF := GF) (some i0 : Option Ino) with ⟨%γk', Hk⟩
  imod dghostVar_persist γk' 1 (some i0 : Option Ino) $$ Hk with #Hk
  imod dghostVar_alloc (GF := GF) (some γk : Option GName) with ⟨%γps, Hps⟩
  imod dghostVar_persist γps 1 (some γk : Option GName) $$ Hps with #Hps
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Ino × backend.Data × GName × DataO) with ⟨%γpr, Hpr⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := GName × Ino × DataO) with ⟨%γpk, Hpk⟩
  imod token_alloc (GF := GF) with ⟨%γt, Htt⟩
  imod ghostVar_alloc (GF := GF) d with ⟨%γa, Ha⟩
  icases ghostVar_split_half γa (1 : Qp) d $$ Ha with ⟨Ha1, Ha2⟩
  imod ghostVar_alloc (GF := GF) ((DataPh.run false, J, i0) : DataView) with ⟨%γv, Hv⟩
  icases ghostVar_split_half γv (1 : Qp) ((DataPh.run false, J, i0) : DataView) $$ Hv with ⟨Hv1, Hv2⟩
  -- (H7-d11) `γdr`: the first start's row state, which the body built
  -- here (`.run false`) does not mention (only `dataDirs`, at `.first`/`.opened`/`.moved`); a fresh name all the same, so that no
  -- two roles share one, its whole value dropped
  imod ghostVar_alloc (GF := GF) ((i0, DirCl.whole ⟨∅, [], ∅⟩, (none : DataSub), D) : Ino × DirCl × DataSub × backend.Data)
    with ⟨%γdr, -⟩
  -- (H7-dataB) a first start's open names: fresh, unused at a restart
  imod token_alloc (GF := GF) with ⟨%γfo, -⟩
  -- (P15 (b) (C), E 7617400540) the generation's current open, at the first open (`run false`'s `dataCoRun`)
  imod ghostVar_alloc (GF := GF) (⟨γdb, γdt, γrt⟩ : DataO) with ⟨%γco, Hco⟩
  let g : DataG := ⟨γps, γpr, γpk, γk', γdb, γa, γv, γdr, γbn, γpn, γwt, γtk, γfo, γdt, γrt, γlt, γuk, γco⟩
  -- the born arm's floor (`dataFloorT`) from the carry's strict one
  icases dataFloorA_T c cl g x x noRec (Nat.le_refl x) $$ [Hx Htb Hlt] with Hx
  · iframe Hx
    isplitl [Htb]; · iunfold dataTakeFree; iexact Htb
    iapply dataLiveReg_empty; iexact Hlt
  -- the handles' registry
  imod inv_alloc dataHN E (dataHB c cl g) $$ [Hpr Hpk] with #Hreg
  · inext
    iunfold dataHB
    isplitr
    · iunfold pinSlot; iright; iexists γk
      isplitr
      · iunfold dataPin; iexact Hps
      iunfold snapHandle; iexists γl, γh
      rw [show dataImgG c cl g = (fun i D => iprop(cl.imgC i D)) from rfl,
        show dataRmG c g = (fun i => iprop(walBornG γbn ∗ (monoNatLbOwn c.γrm (uint.nat i + 1) ∨
      (∃ (Js : Ino) (Dm : backend.Data), iprop(∃ x0 : Nat, dghostVar γtk DFrac.discard ((some (uint.nat i, Js, Dm), x0, none) : DataTk))) ∨
      ghostMapElem γlt i DFrac.discard ()))) from rfl]
      iexact Hinv
    isplitl [Hpr]
    · iunfold dataReg; iexists 0, ∅; iframe Hpr
      isplitr; · ipureintro; intro k _; rfl
      iapply BigSepM.bigSepM_empty.2; iempintro
    · iunfold dataReg; iexists 0, ∅; iframe Hpk
      isplitr; · ipureintro; intro k _; rfl
      iapply BigSepM.bigSepM_empty.2; iempintro
  -- the store
  imod inv_alloc dataN E iprop(dataRep c cl g ∨ (crashed (hC := (atCtxD L).goose_crashGS) ∗ token γt))
    $$ [Hx Hsp Hdn Hv1 Hf HKB Hdb Hdt1 Hdt2 Htk Ha1 Hrt Huk Hco] with #Hst
  · inext
    ileft
    iunfold dataRep
    iexists d
    isplitl [Ha1]; · iexact Ha1
    iexists (.run false)
    simp only [dataBodyAt]
    iexists jd, J, i0, D, D, x, g.o
    isplitr
    · ipureintro
      exact ⟨⟨hdb, .inl ⟨hpend, rfl⟩⟩, hjd, fun _ => hxD, fun _ => hxD, hlive, hlive⟩
    iframe Hborn Hx Hsp
    isplitl [Hdn Hv1]
    · iunfold dataDbNameV
      iframe Hdn
      iunfold dataView
      iexact Hv1
    isplitl [Hf HKB Hdb Hdt2 Huk]
    · simp only [dataBkRun, Bool.false_eq_true, ↓reduceIte]
      isplitr; · ipureintro; simp
      iunfold dataBkClosed
      iframe Hf
      -- (#92 D28 (1) C5) the carried payload unkeyed, with the unshot mark
      iright
      iunfold dataKBun
      iframe Hdb HKB Huk
      iunfold dataKBTie
      iexists (x, D)
      iframe Hdt2
      ipureintro
      exact ⟨hxD, hxD, fun h => ⟨h, h⟩⟩
    isplitl [Hdt1]
    · iexact Hdt1
    isplitl [Htk]
    · simp only [dataSnapsB, ↓reduceIte]
      iexists γk
      isplitr; · iunfold dataPin; iexact Hps
      iexact Htk
    isplitl [Hrt]; · iunfold dataLive; iexact Hrt
    iunfold dataCoRun
    icases (ghostVar_split_half γco (1 : Qp) (⟨γdb, γdt, γrt⟩ : DataO)).1 $$ Hco with ⟨Hc1, Hc2⟩
    iframe Hc1; iright; iexact Hc2
  imodintro
  iexists γt, g
  iframe Htt Hborn Ha2
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  isplitr
  · iunfold isDataStore
    isplitr; · iexact Hst
    iunfold dataH
    isplitr; · iexact Hsi
    iexact Hreg
  isplitl [Hpre]
  · rw [show dataImgG c cl g = (fun i D => iprop(cl.imgC i D)) from rfl,
      show dataRmG c g = (fun i => iprop(walBornG γbn ∗ (monoNatLbOwn c.γrm (uint.nat i + 1) ∨
      (∃ (Js : Ino) (Dm : backend.Data), iprop(∃ x0 : Nat, dghostVar γtk DFrac.discard ((some (uint.nat i, Js, Dm), x0, none) : DataTk))) ∨
      ghostMapElem γlt i DFrac.discard ()))) from rfl]
    iexact Hpre
  isplitl [Htf]
  · iexists x
    iframe Hxlb
    isplitl [Htf]; · iunfold dataTakeFree; iexact Htf
    ipureintro; exact hxD
  iexists J, i0
  iframe Hcode
  iunfold dataView
  iexact Hv2

end boot

/-! ## The restart open's component-side steps -/

section openStep
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **The open's commit invariant pinned** (the restart open's last ghost step; D4, 2026-12-09: registered, a pin per
open, until then one-shot from code's half): the commit invariant `bkHandle c cl g x` the open made is registered in
the registry `γpk`; the pin is what `run true`'s `dataBkOpen` holds. The registry is opened with a later credit, outside
any `osAUnc` update. -/
theorem dataPin_addPk (c : DataN) (cl : DataCl GF) (g : DataG) (x : GName × Ino × DataO) :
    ⊢ £ 1 -∗ dataH c cl g -∗ bkHandle c cl g x ={⊤}=∗ dataPinK g.γpk x := by
  iintro Hc #HH #Hbk
  iunfold dataH at HH
  icases HH with ⟨-, #Hreg⟩
  iinv Hreg with Hrb Hclose
  imod lc_fupd_elim_later $$ Hc Hrb with Hrb
  iunfold dataHB at Hrb
  icases Hrb with ⟨Hps, Hpr, Hpk⟩
  imod dataReg_add g.γpk (bkHandle c cl g) x $$ [Hpk] with ⟨Hpk, #Hpin⟩
  · iframe Hpk Hbk
  imod Hclose $$ [Hps Hpr Hpk] with -
  · inext
    iunfold dataHB
    iframe Hps Hpr Hpk
  imodintro
  iexact Hpin

/-- **`run false`'s closed backend, lent to the open**: the body at `run false` is the closed file with its payload
(`dataBkClosed`, the open's file input and the commit invariant's initial content) and a rest that, given the open's
keep (`dataBkOpen`: the commit invariant's pin, its token and a credit), is the body at `run true`, at the same abstract
state (the open changes no durable state). -/
theorem dataRunOpen_split (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) :
    dataBodyAt c cl g d (.run false) ⊢
      ∃ (J i0 : Ino) (Dl : backend.Data), ⌜d.db = some Dl⌝ ∗ dataBkClosed g g.o cl i0 Dl ∗
        dataView g (.run false, J, i0) ∗
        (dataBkOpen g g.o i0 -∗ dataView g (.run true, J, i0) -∗ dataBodyAt c cl g d (.run true) ∗ dataCurOwn g g.o) := by
  simp only [dataBodyAt]
  iintro ⟨%jd, %J, %i0, %Dl, %Dc, %x, %n, %htie, Hborn, Hx, Hsp, Hdn, Hbk, Hγ, Hsn, Hlv⟩
  iunfold dataDbNameV at Hdn
  icases Hdn with ⟨Hdn, Hv⟩
  simp only [dataBkRun, Bool.false_eq_true, ↓reduceIte]
  icases Hbk with ⟨%he, Hcl⟩
  obtain ⟨he, rfl⟩ := he
  subst Dc
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := htie
  iexists J, i0, Dl
  isplitr; · ipureintro; exact h1
  iframe Hcl Hv
  iintro Ho Hv
  -- (P15 (b) (C)) `run false`'s two halves of `γco`: one stays, code gets the other
  icases Hlv with ⟨Hlv, Hc⟩
  iunfold dataCoRun at Hc
  icases Hc with ⟨Hc1, (%hf | Hc2)⟩
  · cases hf
  isplitr [Hc2]; rotate_left; · iunfold dataCurOwn; iexact Hc2
  ihave Hc1 : iprop(dataCoRun g true g.o) $$ [Hc1]
  · iunfold dataCoRun; iframe Hc1; ileft; ipureintro; rfl
  iexists jd, J, i0, Dl, Dl, x, g.o
  isplitr; · ipureintro; exact ⟨⟨h1, h2⟩, h3, fun _ => h4 trivial, fun _ => h5.1 trivial, h5.2⟩
  iframe Hborn Hx Hsp Hγ Hsn Hlv Hc1
  isplitl [Hdn Hv]
  · iunfold dataDbNameV
    iframe Hdn Hv
  try simp only [dataBkRun, ↓reduceIte]
  iexact Ho

end openStep

/-! ## The image fact at restart -/

section image
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver bkImage

include package_sem in
/-- **`dataImageOk`** (`imageOk_of_certs` at the data component's payload, keeping it): the WAL's certificates from the
synced bound `n`, a crash prefix `Hs.take j` at or above `n` reading as `σ`, and the payload at the restart's backend
data `D` (`srvKB k D D`: the store's client payload, `DataCl.KBc := srvKB k`) give the image relation the newServer law
needs, and the payload back (for `dataBoot_born`'s `run false` body). -/
theorem dataImageOk (k : SrvKN GF) (dd : GoString) (cl : Cluster) (sl : Option GName) (Hs : WalHist)
    (n j : Nat) (σ : StorContents) (D : backend.Data) (hnj : n ≤ j) (hj : j ≤ Hs.length)
    (hrd : walRead (Hs.take j) = some σ) (hrf : walReadFacts σ) :
    ⊢ walHistCertsK cl sl k.νk.sd Hs n -∗ srvKB k D D -∗
      (∃ (i : w64) (A : List EntryModel) (m : Membership) (c : Nat), imageOk k dd σ i A D m c) ∗
        srvKB k D D := by
  iintro #Hc HKB
  ihave ⟨-, #Hsd⟩ := walHistCertsK_snapCert cl sl k.νk.sd Hs n j σ hnj hj hrd $$ Hc
  iunfold srvKB at HKB
  iunfold bkPayload at HKB
  icases HKB with ⟨⟨#Himg, -⟩, ⟨%c, Hauth, %hc⟩, ⟨%γf, %f, %hsd, Hfa, %hf⟩, ⟨#Hq1, #Hq2⟩, ⟨%pf, Hpa, %hpf⟩⟩
  iunfold bkImgAny at Himg
  icases Himg with ⟨%i, %A, %m, #Hi⟩
  ihave #Hi' := Hi
  iunfold bkImg at Hi'
  icases Hi' with ⟨#Hlb, %hp, #Hmv, #Hrk, #Hconf, #Hrow⟩
  have hidx : metaIdxOf D = i := metaIdxOf_encMeta (bkImage.bkImgRest_ci hp.2.1)
  have hc' := hc; rw [hidx] at hc'
  ihave Hrow2 : iprop(snapRowB2 k.γ dd σ i k.γd c ∗ monoNatAuthOwn γf 1 f) $$ [Hfa]
  · iunfold snapRowB2
    rcases hrf.2.2.2.2 with ⟨-, hb0⟩ | ⟨ms, hsn, hb⟩
    · iframe Hfa; ileft; ipureintro
      have : σ.b = 0 := by simp [StorContents.b, hb0]
      omega
    · have hbm : σ.b = uint.nat ms.Index' := by simp [StorContents.b, hb]
      iunfold walSnapDur at Hsd
      icases Hsd with (%hn | ⟨%m', %hm', #Hj⟩)
      · rw [hsn] at hn; cases hn
      rw [hsn] at hm'
      cases hm'
      rw [hsd]
      iunfold srvSnapSd at Hj
      icases Hj with (#Hsv | #Hlbf)
      · by_cases hbi : σ.b ≤ uint.nat i
        · iframe Hfa; ileft; ipureintro; omega
        · iframe Hfa; iright
          iexists ms.Index'
          isplitr; · ipureintro; omega
          isplitr; · iexact Hsv
          ileft; ipureintro; omega
      · -- the floor's bound `f`, read off a lower bound of the authority (kept)
        iunfold monoNatAuthOwn at Hfa
        iunfold monoNatLbOwn at Hlbf
        icombine Hfa Hlbf gives %Hv
        obtain ⟨-, hle⟩ := (MonoNat.both_dfrac_valid _ _ _).mp Hv
        have hle2 : uint.nat ms.Index' ≤ f := hle
        rw [hidx] at hf
        iunfold monoNatAuthOwn; iframe Hfa
        ileft; ipureintro; omega
  icases Hrow2 with ⟨Hrow2, Hfa⟩
  isplitl [Hrow2]
  · iexists i, A, m, c
    iunfold imageOk
    isplitr; · iexact Hi
    isplitr; · ipureintro; exact hidx
    iexact Hrow2
  iunfold srvKB
  iunfold bkPayload
  isplitr
  · isplitr
    · imodintro; iunfold bkImgAny; iexists i, A, m; iexact Hi
    · imodintro; iunfold bkImgAny; iexists i, A, m; iexact Hi
  isplitl [Hauth]; · iexists c; iframe Hauth; ipureintro; exact hc
  isplitl [Hfa]; · iexists γf, f; iframe Hfa; ipureintro; exact ⟨hsd, hf⟩
  isplitr; · isplitr; · iexact Hq1
             iexact Hq2
  iexists pf; iframe Hpa; ipureintro; exact hpf

end image

end Robust
end EtcdGrove
end Perennial
