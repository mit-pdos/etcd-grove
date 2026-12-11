/- Lean-first (no Rocq counterpart).

**The first start's backend open at the real data store, every case** (#92, d4-hSC helper bopen, 2026-12-10): the
crash-mode `Open` of `member/snap/db` (`bootstrapBackend`'s `backend.New`, `BtFData.hOpen`) from the open's input
`btfFxR R` (`BtFOpenDefs.lean`), on the three cases the data may be in: an existing file at non-empty data, an existing
file at `∅` (no backend yet, or `init`'s empty database), and no file (the open creates it). One glue covers all
three (`btfOpenGlue`, at any claim whose `db` is absent or a file): the body at
`.first` lends its half of the claim, the file as the crash leaves it (`dbKeepFS_lendO`: nothing at an absent name)
and the payload at `(D0, D0)`; the commit moves the body to `.opened` at the outcome's inode, the claim's history the
outcome's (`crOutHA`), the abstract `db` to `some D0` (`dStep`: `none` read as `∅`, the created file's data) and, at
a backend still `absent`, the member's lifecycle to `stage ∅` (`freshStep`, the member invariant's other half), which
`phaseOk` admits at every phase the member can be in (`C.preCreate ∅`).

The open's inputs that `btfFxR` does not hold, taken as hypotheses (the proposals of the d4-hSC lead's plan, P14, P15,
P20, 2026-12-10):
* `cfg.UnsafeNoFsync' = false` (P14: the crash mode needs it, `InvNew.newFileM`);
* `btfOpenRes cl g` (P15): the open token `g.γfo` and three credits (as `dataFOpenIn`), the mode's saved predicates,
  the client's step and sync laws, and the step `□ (cl.KBown ==∗ cl.KBc ∅ ∅)` (P15 fix, the lead 2026-12-11; `KBfresh`
  until E rules) that makes the payload at `(∅, ∅)` from the left owner side (used only when the data is `∅`; a
  separate `cl.KBc ∅ ∅` was false: the lineage's pin has two halves, both held elsewhere);
* `∀ D, bkPreImage D → cl.C.preCreate D` (P20, approved by E, #92 7608759900), at `∅`;
* the rows law `R dc x d ⊢ btfRowsR dc x d`: code's half of the claim in `existHalf`'s form, its facts `dataFPn`, and
  the tie of the claim to code's row state `x` and to the data (no file: the data is `∅`).

The frames: `btfQc0R` (the update's output: the witness at `dStep d`), `btfQo0R` (the witness and code's half of the
claim at the outcome's inode, under its own directory), `btfQkR` (the path law's rest, `btfPathR`).

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFOpenDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashBorn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataFirstOpenNew
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendExistHalf

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend storage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

/-! ## The abstract state's and the lifecycle's step at the open's commit -/

section pure

/-- **The abstract state after the open's commit**: `db` at the open's data (`none` read as `∅`: the created file's,
or the existing file's). -/
def dStep (d : DataAbs) : DataAbs := { d with db := some (d.db.getD ∅) }

/-- **The lifecycle after the open's commit**: a backend still `absent` is at the stage `∅` (the created or `init`'s
empty file); a stage stays. -/
def freshStep : DbFresh → DbFresh
  | .absent => .stage ∅
  | .stage D => .stage D

theorem dStep_of_isSome (d : DataAbs) (h : d.db.isSome) : dStep d = d := by
  obtain ⟨D1, hD1⟩ := Option.isSome_iff_exists.mp h
  cases d
  simp only at hD1
  simp only [dStep, hD1, Option.getD_some]

theorem freshTie_step (C : CoupleCtx) (d : DataAbs) (b : DbFresh) (hp : d.pend = none) (h : freshTie C d b) :
    freshTie C (dStep d) (freshStep b) := by
  cases b with
  | absent =>
    obtain ⟨h1, -⟩ := h
    have hout : ∀ D', (dStep d).dbOut D' → D' = ∅ := by
      intro D' hD'
      rcases hD' with hD' | hD'
      · simp only [dStep, h1, Option.getD_none, Option.some.injEq] at hD'; exact hD'.symm
      · simp only [dStep, hp] at hD'; cases hD'
    refine ⟨by simp [dStep], .inl (by simp [dStep, h1]), fun hc D' hD' => ?_, fun hc D' hD' => ?_⟩
    · rw [hout D' hD']; exact hc
    · rw [hout D' hD']; exact hc
  | stage D =>
    rw [dStep_of_isSome d h.1]
    exact h

/-- **The member's not-born arm after the restage** (`absent → stage ∅` only; at `∅` a pre-`wal.Create` stage): the
phase and the unsaved WAL's tie, at every phase the member can be in (`pending` is refuted by `absent`). -/
theorem memRest_step {GF : BundledGFunctors} (X : CompExports GF) (C : CoupleCtx) (γnm γhw : GName) (s : Bool)
    (KBn KBs : IProp GF) (k : WalFresh) (b : DbFresh) (hpc : C.preCreate ∅) (A B Cc : IProp GF) :
    iprop(⌜phaseOk C k b⌝ ∗ A ∗ phaseTie X C KBn KBs γnm γhw s k b ∗ B ∗ Cc) ⊢
      iprop(⌜phaseOk C k (freshStep b)⌝ ∗ A ∗ phaseTie X C KBn KBs γnm γhw s k (freshStep b) ∗ B ∗ Cc) := by
  cases b with
  | stage D => exact .rfl
  | absent =>
    iintro ⟨%hk, HA, Hu, HB, HC⟩
    iframe HA HB HC
    cases k with
    | none =>
      simp only [phaseTie]
      isplitr
      · ipureintro; exact hpc
      iexact Hu
    | unsaved md =>
      simp only [phaseTie, freshStep]
      isplitr
      · ipureintro; trivial
      icases Hu with (H | H | ⟨%h, HK⟩)
      · ileft; iexact H
      · iright; ileft; iexact H
      · iright; iright; iframe HK; ipureintro; exact hpc
    | pending md =>
      exfalso
      obtain ⟨D, hD, -⟩ := hk
      cases hD

end pure

/-! ## The glue -/

local instance btfOpenC_inhWalFresh : Inhabited WalFresh := ⟨.none⟩
local instance btfOpenC_inhDbFresh : Inhabited DbFresh := ⟨.absent⟩

section glue
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj]

theorem dataFresh_agreeH (γ : GName) (q1 q2 : Qp) (b1 b2 : DbFresh) :
    dataFresh (GF := GF) γ q1 b1 ∗ dataFresh γ q2 b2 ⊢ ⌜b1 = b2⌝ := by
  unfold dataFresh
  iintro ⟨H1, H2⟩
  icases dghostVar_agree γ _ _ _ _ $$ H1 H2 with %h
  ipureintro; exact Option.some.inj h

theorem dataFresh_updH (γ : GName) (b1 b2 b : DbFresh) :
    ⊢ dataFresh (GF := GF) γ (1 : Qp).half b1 -∗ dataFresh γ (1 : Qp).half b2 ==∗
      dataFresh γ (1 : Qp).half b ∗ dataFresh γ (1 : Qp).half b := by
  unfold dataFresh
  exact dghostVar_update_halves (some b) γ (some b1) (some b2)

/-- (#92 C6 (b2); P15 fix, the lead 2026-12-11; Rk0 amendment, E #92 7616683280) **The payload at `(D0, D0)` out of
what is left**: keyed by the generation's mark, the lifecycle's payload (at the data `getD ∅`, `∅` included); at `∅`
from the keyed owner's arm with its own first payload's input, or from the unkeyed arm with code's `cl.Rk0` (whose
`KBc0 ∅ ∅` is dropped to the owner's side, `KBdrop0`), the payload made by the open's fresh law
`□ (cl.KBown ∗ cl.Rk0 ==∗ cl.KBc ∅ ∅)` (`btfOpenRes`), the generation's mark shot. The return gives `dataKBLeftU` back
keyed (an aborted open's lend: code's loop then holds the shot, `dataUkShot g`, so that its retry needs no `Rk0`). The
unkeyed arm with code's shot is refuted. -/
theorem dataKBLeftU_lendE (cl : DataCl GF) (g : DataG) (d : DataAbs) (D0 : backend.Data) (hD0 : d.db.getD ∅ = D0) :
    dataKBLeftU cl g d ∗ □ (cl.KBown ∗ cl.Rk0 ==∗ cl.KBc ∅ ∅) ∗ (dataUkShot g ∨ (⌜D0 = ∅⌝ ∗ cl.Rk0)) ⊢
      |==> (cl.KBc D0 D0 ∗ dataUkShot g ∗ (cl.KBc D0 D0 -∗ dataKBLeftU cl g d)) := by
  unfold dataKBLeftU
  iintro ⟨(⟨#Hs, (⟨%he, Hown, HR0⟩ | ⟨%Dk, %hk, HK⟩)⟩ | ⟨Hu, HL⟩), #Hfr, Hor⟩
  · have h0 : D0 = ∅ := hD0.symm.trans he
    subst h0
    imod Hfr $$ [Hown HR0] with HK
    · iframe Hown HR0
    imodintro
    iframe HK Hs
    iintro HK
    ileft; iright; iexists ∅; iframe HK; ipureintro; exact he
  · have h0 : Dk = D0 := hk.symm.trans hD0
    subst h0
    imodintro
    iframe HK Hs
    iintro HK
    ileft; iright; iexists Dk; iframe HK; ipureintro; exact hk
  · icases Hor with (#Hs | ⟨%h0, HR⟩)
    · iexfalso
      unfold dataUkShot
      ihave %Hv := dghostVar_valid_2 g.γuk false (DFrac.own 1) true DFrac.discard $$ Hu Hs
      exfalso; exact absurd Hv.2 (by decide)
    · subst h0
      ihave Hown : iprop(cl.KBown) $$ [HL]
      · unfold dataKBLeft
        icases HL with (⟨-, Hown⟩ | ⟨%D, -, HK0⟩)
        · iexact Hown
        · iapply cl.KBdrop0 D D $$ HK0
      imod Hfr $$ [Hown HR] with HK
      · iframe Hown HR
      imod dghostVar_update true g.γuk false $$ Hu with Hu
      imod dghostVar_persist g.γuk 1 true $$ Hu with #Hs
      imodintro
      iframe HK
      isplitr; · unfold dataUkShot; iexact Hs
      iintro HK
      ileft
      isplitr; · unfold dataUkShot; iexact Hs
      iright; iexists ∅; iframe HK; ipureintro; exact hD0

/-- `crOut` at `.only [db]` is the claim at `crOutHA`, `db` absent before a create. -/
theorem crOut_dbA (J : Ino) (h : NamesH) (q : DFrac) (oc : Option (Nat × Nat × Ino)) :
    crOut (GF := GF) J (.only [go!"db"]) go!"db" h q oc ⊢
      ⌜∀ x s i, oc = some (x, s, i) → h.cur !! go!"db" = none⌝ ∗
        Fs.osNames J (.only [go!"db"]) q (crOutHA J h oc) := by
  rcases oc with _ | ⟨y, s, i⟩
  · simp only [crOut, crOutHA]
    iintro H
    iframe H
    ipureintro; intro x s i hc; cases hc
  · simp only [crOut, crOutHA]
    iintro ⟨%hc, -, H⟩
    iframe H
    ipureintro; intro x s' i' _; exact hc.1

private theorem sub_diffN {E : CoPset} {N N' : Namespace} (hs : (↑N : CoPset) ⊆ E) (hd : (↑N : CoPset) ## ↑N') :
    (↑N : CoPset) ⊆ E \ ↑N' := by
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨hs q hq, fun hn => hd q ⟨hq, hn⟩⟩

private theorem dataN_sub_M (p : GoString) :
    (↑dataN : CoPset) ⊆ (((⊤ : CoPset) \ ↑(dbNs p)) \ ↑Fs.osN) \ ↑Fs.osShN := by
  have h0 : (↑dataN : CoPset) ## ↑(dbNs p) := by
    unfold dataN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  exact sub_diffN (sub_diffN (sub_diffN (fun _ _ => CoPset.mem_full) h0) dataN_osN) dataN_osShN

private theorem memberN_sub_M (p : GoString) :
    (↑memberN : CoPset) ⊆ ((((⊤ : CoPset) \ ↑(dbNs p)) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataN := by
  have h0 : (↑memberN : CoPset) ## ↑(dbNs p) := by
    unfold memberN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h1 : (↑memberN : CoPset) ## ↑Fs.osN := by unfold memberN Fs.osN; exact ndot_ne_disjoint nroot (by decide)
  have h2 : (↑memberN : CoPset) ## ↑Fs.osShN := by unfold memberN Fs.osShN; exact ndot_ne_disjoint nroot (by decide)
  exact sub_diffN (sub_diffN (sub_diffN (sub_diffN (fun _ _ => CoPset.mem_full) h0) h1) h2) memberN_disj_dataN

private theorem dataHN_sub_M (p : GoString) :
    (↑dataHN : CoPset) ⊆ (((((⊤ : CoPset) \ ↑(dbNs p)) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataN) \ ↑memberN := by
  have h0 : (↑dataHN : CoPset) ## ↑(dbNs p) := by
    unfold dataHN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h1 : (↑dataHN : CoPset) ## ↑Fs.osN := by unfold dataHN Fs.osN; exact ndot_ne_disjoint nroot (by decide)
  have h2 : (↑dataHN : CoPset) ## ↑Fs.osShN := by unfold dataHN Fs.osShN; exact ndot_ne_disjoint nroot (by decide)
  have h3 : (↑dataHN : CoPset) ## ↑memberN := by unfold dataHN memberN; exact ndot_ne_disjoint nroot (by decide)
  have h4 : (↑dataHN : CoPset) ## ↑dataN := fun q hq => dataN_dataHN q ⟨hq.2, hq.1⟩
  exact sub_diffN (sub_diffN (sub_diffN (sub_diffN (sub_diffN (fun _ _ => CoPset.mem_full) h0) h1) h2) h4) h3

/-- **The rep glue of the first start's open, every case** (at any claim whose `db` is absent or a
file; the update `dataOpenUpdC` at code's claim `h0`): code's side `dataFOpenIn`, the client's payload at `(∅, ∅)` and
the member's fact give the store's update at the data `D0` (`d.db` read as `∅`). Opened at `notCrashed` (the data
store's invariant, then the member's: its born arm refuted by the body's lifecycle half, its crashed arm by
`notCrashed`), the body at `.first` at `d` with code's row state `x` (its claim `h0`); the row's file lent as the
crash leaves it (`dbKeepFS_lendO`), the body's half of the claim, and the payload `dataKB g.o cl D0 D0` (the
lifecycle's, keyed by the generation's mark, or at `∅` the one beside it, `dataKBLeftU_lendE`). The abort puts everything back; the commit registers
the record (a credit), moves the views to `.opened` at the outcome's inode `i'`, shoots the one-shot at `i'`, moves
the row state and the claim to the outcome's history `crOutHA J h0 oc`, the abstract state to `dStep d` and the
lifecycle (both halves) to `freshStep b`, and closes the body at `.opened` with the bound raised to code's
committed `n'`. -/
theorem btfOpenGlue (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF)
    (g : DataG) (fo : DataFO GF) (γt : GName) (d : DataAbs) (x : Fs.Ino × DirCl × DataSub × backend.Data) (J J0 i1 : Fs.Ino)
    (D0 : backend.Data) (jm : Fs.Ino) (cm : DirCl) (h0 : Fs.NamesH) (X : WalAbs → IProp GF) (γnm γhw γds : GName)
    (hx : x.2.2.1 = some (jm, cm, some (J, h0))) (hD0 : d.db.getD ∅ = D0) (hpend : d.pend = none)
    (hfile : h0.cur !! go!"db" = none ∨ ∃ i, h0.cur !! go!"db" = some (.file i))
    (hnone : h0.cur !! go!"db" = none → D0 = ∅)
    (hfs : ∃ cf, theFs GF = some cf) (hpc : cl.C.preCreate ∅) (Qu : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (hQu : ∀ (y : Option (Nat × Nat × Fs.Ino) × Fs.Ino) (x' : Fs.Ino × DirCl × DataSub × backend.Data),
      dataFOpenW c cl g γt (dStep d) x' J y.2 D0 ⊢ Qu y) :
    dataFOpenIn c cl g γt d x J0 i1 ∗ □ (cl.KBown ∗ cl.Rk0 ==∗ cl.KBc ∅ ∅) ∗ (dataUkShot g ∨ (⌜D0 = ∅⌝ ∗ cl.Rk0)) ∗
      memberInvX X cl c g γnm γhw γds ⊢
      dataOpenUpdC (dataBkPath cfg) J h0 D0 (dataKB g.o cl) (dataICw g.o cl.IC) (dataOutw g.o cl.Out) fo.gic fo.gout g.γfo Qu (dataFPn J) := by
  obtain ⟨cf, hcf0⟩ := hfs
  haveI hneF : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne
    rw [hS] at h1
    exact h1
  unfold memberInvX memberInvR compX
  dsimp only
  simp only [dataOpenUpdC, dataFOpenIn, onFs_eq]
  iintro ⟨⟨Hs, Ha, Hvw, Hk, Hdr, Ht, Hlc, %γp, #Hsp⟩, #Hfr, Hor, ⟨%Cm, %id, %γwf, %γt', %γrl, %KBs, -, -, #Hmi⟩⟩ %P %W %Pk HPn
  iunfold dataFPn at HPn
  icases HPn with ⟨%hcoh, %n', #Hcl, %hwb⟩
  iapply Fs.osAUnc_coiter _ _ _ iprop(isDataStore c cl g γt ∗ ghostVar g.γa (1 : Qp).half d ∗
      dataView g (.first, J0, i1) ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Fs.Ino) ∗
      ghostVar g.γdr (1 : Qp).half x ∗ token g.γfo ∗ £ 3 ∗ (dataUkShot g ∨ (⌜D0 = ∅⌝ ∗ cl.Rk0))) _ $$ []
      [$Hs $Ha $Hvw $Hk $Hdr $Ht $Hlc $Hor]
  iintro !> ⟨#Hs, Ha, Hvw, Hk, Hdr, Ht, Hlc, Hor⟩
  unfold Fs.osAUncPre
  iintro Hnc
  iunfold isDataStore at Hs
  icases Hs with ⟨#Hinv, #HH⟩
  imod inv_acc (E := ((((⊤ : CoPset) \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \ ↑Fs.osShN))
    (dataN_sub_M _) $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRep at Hrep
  icases Hrep with ⟨%d', Hw, %ph, Hbody⟩
  icases ghostVar_agree g.γa _ _ _ _ $$ Ha Hw with %hd
  subst hd
  icases dataBody_view c cl g d ph $$ Hbody with ⟨%bv, %hph, Hbv, Hbk⟩
  icases dataView_agree g _ bv $$ Hvw Hbv with %hv
  subst hv
  ihave Hbody := Hbk $$ Hbv
  simp only at hph
  subst hph
  isimp only [dataBodyAt] at Hbody
  icases Hbody with ⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %w, %htie, Hfr, Hlife, ⟨%xf, Hfl, %hxf⟩, Hdirs, Hdbf,
    Hsnaps, %p, Hdb, %w, Hdt, Hlive, Hco⟩
  obtain ⟨hft, hgone, hmk⟩ := htie
  -- code's pin: past the window (`w = false`)
  icases dataSnapsW_pinned c g γp _ _ $$ [Hsnaps] with ⟨%hwm, Hsnaps⟩
  · iframe Hsp Hsnaps
  obtain rfl := dataWin_false hwm
  ihave Hdirs := (dataDirsF_false c g blank jd cd ms n Dd).1 $$ Hdirs
  -- the row state: code's `x`, so the snapshot directory `J` and the claim's history `h0`
  iunfold dataDirs at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsr, Hcn, Hdr2, %hmt⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
  subst hxe
  have hms : ms = some (jm, cm, some (J, h0)) := hx
  subst hms
  isimp only [dataSubRowA, Bool.false_eq_true, ↓reduceIte] at Hsr
  icases Hsr with ⟨Hcm, Hn2⟩
  -- the row's data is the open's `D0`
  have hDd : Dd = D0 := by
    rcases hft with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact h1.symm.trans hD0
    · rw [hpend] at h1; cases h1
  subst hDd
  -- the lifecycle: nothing pending, so not in the removal window
  iunfold dataFirstLife at Hlife
  icases Hlife with (⟨%hfr, HKL, Hwt⟩ | ⟨%Dw, %hwin, -, -⟩)
  rotate_left
  · iexfalso; ipureintro; rw [hwin.2.1] at hpend; cases hpend
  -- the member's invariant: not born (the body's lifecycle half), not crashed
  have hmsub := memberN_sub_M (dataBkPath cfg)
  iinv Hmi with Hm Hmcl
  icases Hm with (⟨%k, %b1, %s, Hwm, Hdm, Hrest⟩ | ⟨%md, -, Hbn, -⟩ | ⟨Hcr, -⟩)
  rotate_left
  · imod Hbn
    iexfalso; iapply dataBorn_fresh c.γf (1 : Qp).half b
    iframe Hbn Hfr
  · imod Hcr
    iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod Hdm
  icases dataFresh_agreeH c.γf _ _ b b1 $$ [Hfr Hdm] with %hb1
  · iframe Hfr Hdm
  subst hb1
  -- the payload at `(D0, D0)`: the lifecycle's, or the one beside it at `∅`
  imod dataKBLeftU_lendE cl g d Dd hD0 $$ [HKL Hor] with ⟨HKc, #Hush, HKback⟩
  · iframe HKL Hfr Hor
  -- the row's file, lent
  isimp only [dataDbFirstF, dataDbFirst] at Hdbf
  icases Hdbf with ⟨%hok, Hkf, Hγk, %Jv, %iv, Hvb⟩
  icases dbKeepFS_lendO (G := hG.goose_globalGS) hG.goose_localGS J h0 n blank Dd hcoh hfile hnone $$ Hkf
    with ⟨Hf, Hback⟩
  imod ghostVar_update ((Dd, Dd) : backend.Data × backend.Data) g.γdb p $$ Hdb with Hdb
  imod ghostVar_update ((xf, Dd) : Nat × backend.Data) g.γdt w $$ Hdt with Hdt
  icases (ghostVar_split_half (A := Nat × backend.Data) g.γdt 1 _).1 $$ Hdt with ⟨Hdt1, Hdt2⟩
  have hxD0 : xf ≤ cl.idx Dd := by rw [hxf.1]; exact Nat.zero_le _
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ (((((⊤ : CoPset) \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \
    ↑Fs.osShN) \ ↑dataN) \ ↑memberN from Std.LawfulSet.empty_subset)) with Hmcl0
  imodintro
  isplitl [Hn2 Hf Hdb Hdt2 HKc]
  · iframe Hn2
    isplitl [Hf]
    · iexact Hf
    iapply dataKB_intro g.o cl xf Dd hxD0
    iframe Hdb HKc Hdt2
  iframe Hnc
  isplit
  · -- abort: the row back, the body at `.first`, the member unchanged
    iintro ⟨Hn2, Hf, HK⟩
    imod Hback $$ Hf with Hkf
    icases dataKB_live g.o cl Dd Dd $$ [Hlive HK] with ⟨Hlive, Hdb, HKc, HT⟩
    · iframe Hlive HK
    iunfold dataKBTie at HT
    icases HT with ⟨%w2, Hw2, -⟩
    icases ghostVar_agree g.γdt _ _ _ _ $$ Hdt1 Hw2 with %hw2
    subst hw2
    ihave Hdt := (ghostVar_split_half (A := Nat × backend.Data) g.γdt 1 _).2 $$ [Hdt1 Hw2]
    · iframe Hdt1 Hw2
    ihave HKL := HKback $$ HKc
    imod Hmcl0 with -
    imod Hmcl $$ [Hwm Hdm Hrest] with -
    · inext; ileft; iexists k, b, s
      isplitl [Hwm]; · iexact Hwm
      isplitl [Hdm]; · iexact Hdm
      iexact Hrest
    imod Hclose $$ [Hw Hfr HKL Hwt Hfl Hcd Hcm Hn2 Hcn Hdr2 Hkf Hγk Hvb Hsnaps Hdb Hdt Hlive Hco] with -
    · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists DataPh.first
      isimp only [dataBodyAt]
      iexists blank, jd, cd, (some (jm, cm, some (J, h0)) : DataSub), n, Dd, b, false
      isplitr; · ipureintro; exact ⟨hft, hgone, hmk⟩
      iframe Hfr
      isplitl [HKL Hwt]
      · iunfold dataFirstLife
        ileft
        iframe HKL Hwt
        ipureintro; exact hfr
      isplitl [Hfl]
      · iexists xf; iframe Hfl; ipureintro; exact hxf
      isplitl [Hcd Hcm Hn2 Hcn Hdr2]
      · iapply (dataDirsF_false c g blank jd cd _ _ _).2
        iunfold dataDirs
        isplitr; · ipureintro; exact hdirs
        iframe Hcd Hcn Hdr2
        isplitl [Hcm Hn2]
        · isimp only [dataSubRowA, Bool.false_eq_true, ↓reduceIte]
          iframe Hcm Hn2
        · ipureintro; exact hmt
      isplitl [Hkf Hγk Hvb]
      · isimp only [dataDbFirstF, dataDbFirst]
        iframe Hkf Hγk
        isplitr; · ipureintro; exact hok
        iexists Jv, iv; iexact Hvb
      isplitl [Hsnaps]
      · iapply dataSnapsW_of_B; iexact Hsnaps
      iexists ((Dd, Dd) : backend.Data × backend.Data); iframe Hdb
      iexists ((xf, Dd) : Nat × backend.Data); iframe Hdt Hlive Hco
    imodintro
    try dsimp only
    iframe Ha Hvw Hk Hdr Ht Hlc
    isplitr
    · iunfold isDataStore
      iframe Hinv HH
    ileft; iexact Hush
  · -- commit: the record pinned, the body at `.opened` at the outcome
    iintro %xx
    rcases xx with ⟨oc, i'⟩
    iintro ⟨%hcr, #Hrec, Hout⟩
    icases crOut_dbA J h0 _ oc $$ Hout with ⟨%hnone', Hn⟩
    imod Hmcl0 with -
    icases Hlc with ⟨Hl1, Hl2, Hl3⟩
    ihave #Hreg : inv dataHN (dataHB c cl g) $$ [HH]
    · iunfold dataH at HH; icases HH with ⟨-, Hr⟩; iexact Hr
    imod inv_acc (E := (((((⊤ : CoPset) \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataN) \ ↑memberN)
      (dataHN_sub_M _) $$ Hreg with ⟨Hrb, Hclose2⟩
    imod lc_fupd_elim_later $$ Hl1 Hrb with Hrb
    iunfold dataHB at Hrb
    icases Hrb with ⟨Hps, Hpr, Hpk⟩
    imod dataReg_add g.γpr (recHandle c cl g) (i', Dd, g.γfo, g.o) $$ [Hpr] with ⟨Hpr, #Hpin⟩
    · iframe Hpr
      iunfold recHandle
      iexists dataKB g.o cl, dataICw g.o cl.IC, dataOutw g.o cl.Out, fo.gic, fo.gout, P, W, Pk
      isplitr; · ipureintro; rfl
      iexact Hrec
    imod Hclose2 $$ [Hps Hpr Hpk] with -
    · inext; iunfold dataHB; iframe Hps Hpr Hpk
    -- the views at `.opened`, the one-shot shot at `i'`
    imod dataView_update g _ _ (DataPh.opened, J, i') $$ Hvw Hvb with ⟨Hvw, Hvb⟩
    imod dghostVar_update_halves (some i' : Option Fs.Ino) g.γk _ _ $$ Hk Hγk with ⟨-, Hγk⟩
    imod dghostVar_persist g.γk _ (some i' : Option Fs.Ino) $$ Hγk with #Hγk
    -- the abstract state, the row state and the lifecycle at the outcome
    imod ghostVar_update_halves (dStep d) g.γa _ _ $$ Ha Hw with ⟨Ha, Hw⟩
    imod ghostVar_update_halves ((jd, cd, (some (jm, cm, some (J, crOutHA J h0 oc)) : DataSub), Dd) :
      Fs.Ino × DirCl × DataSub × backend.Data) g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
    imod dataFresh_updH c.γf b b (freshStep b) $$ Hfr Hdm with ⟨Hfr, Hdm⟩
    -- the bound raised to code's committed `n'`: every crash finds `db` absent or at `i'`
    have hN : ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ (crOutHA J h0 oc).ents → y < max n n' → K y) →
        pendNamed i' ((crOutHA J h0 oc).valAfter J K go!"db") := fun K hK =>
      crOutHA_pend J h0 n' oc i' hcoh hwb hcr hnone' K
        (fun y e E hm hy => hK y e E hm (Nat.lt_of_lt_of_le hy (Nat.le_max_right n n')))
    have hgone' : dataGoneTie jd cd (some (jm, cm, some (J, crOutHA J h0 oc))) (max n n') (dStep d) := by
      intro K hK hg
      by_cases hz : Dd = ∅
      · left; simp only [dStep, Option.getD_some]; rw [hD0]; exact hz
      · have hoc : oc = none := by
          rcases oc with _ | ⟨y, s', i⟩
          · rfl
          · exact absurd (hnone (hnone' y s' i rfl)) hz
        subst hoc
        have := hgone K (fun c hc y e E hm hy => hK c hc y e E hm (Nat.lt_of_lt_of_le hy (Nat.le_max_left n n'))) hg
        simpa only [dStep, Option.getD_some] using this
    -- ((b′)) the made directories' names durable, at the open's history and bound
    have hmk' : dataMkDur jd cd (some (jm, cm, some (J, crOutHA J h0 oc))) (max n n') := by
      intro K hK jm0 cm0 js0 hs0 he
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      refine hmk rfl rfl K (fun c hc y e E hm hy => ?_) jm cm J h0 rfl
      simp only [dataHs, List.mem_append, List.mem_singleton] at hc
      have hy' := Nat.lt_of_lt_of_le hy (Nat.le_max_left n n')
      rcases hc with (hc | hc) | hc
      · exact hK c (by simp [dataHs, hc]) y e E hm hy'
      · exact hK c (by simp [dataHs, hc]) y e E hm hy'
      · rw [hc] at hm
        exact hK _ (by simp [dataHs]) y e E (crOutHA_ents J h0 oc _ hm) hy'
    ihave Hcn' : iprop(osCommitLb (max n n')) $$ [Hcn]
    · rcases Nat.le_total n n' with hle | hle
      · rw [Nat.max_eq_right hle]; iexact Hcl
      · rw [Nat.max_eq_left hle]; iexact Hcn
    isimp only [DataSub.snapMade, Bool.not_false, Bool.and_true] at Hsnaps
    -- the member's arm at the restaged lifecycle
    imod Hmcl $$ [Hwm Hdm Hrest] with -
    · inext; ileft; iexists k, freshStep b, s
      isplitl [Hwm]; · iexact Hwm
      isplitl [Hdm]; · iexact Hdm
      iapply memRest_step _ cl.C γnm γhw s cl.KBnone KBs k b hpc
      iexact Hrest
    imod Hclose $$ [Hw Hfr Hfl Hcd Hcm Hn Hcn' Hdr2 Hvb Ht Hl2 Hl3 Hdt1 Hsnaps Hlive Hco] with -
    · inext; ileft; iunfold dataRep; iexists dStep d; iframe Hw; iexists DataPh.opened
      isimp only [dataBodyAt]
      iexists blank, jd, cd, (some (jm, cm, some (J, crOutHA J h0 oc)) : DataSub), max n n', Dd, i', Dd, Dd,
        freshStep b, xf
      isplitr
      · ipureintro
        refine ⟨⟨by simp only [dStep, hD0], .inl ⟨hpend, rfl⟩⟩, hgone', hmk', freshTie_step cl.C d b hpend hfr, ?_, ?_,
          hxf.1⟩
        · rw [hxf.1]; exact Nat.zero_le _
        · rw [hxf.1]; exact Nat.zero_le _
      iframe Hfr Hfl
      isplitl [Hcd Hcm Hn Hcn' Hdr2]
      · iunfold dataDirs
        isplitr
        · ipureintro
          obtain ⟨d1, d2, d3, d4, d5⟩ := hdirs
          exact ⟨d1, d2, d3, d4, dataLeftHA_mono jd cd _ n (max n n') blank (Nat.le_max_left n n')
            (dataLeftHA_crOut jd cd jm cm J h0 n blank oc d5)⟩
        ihave Hcd := (dataRowOwn_congr (some (jm, cm, some (J, h0))) (some (jm, cm, some (J, crOutHA J h0 oc)))
          jd cd rfl).1 $$ Hcd
        iframe Hcd Hcn' Hdr2
        isplitl [Hcm Hn]
        · isimp only [dataSubRowA, Bool.false_eq_true, ↓reduceIte]
          iframe Hcm Hn
        · ipureintro; exact dataMsTie_hs hmt
      isplitl [Hvb Ht Hl2 Hl3]
      · isimp only [dataDbOpened]
        isplitr
        · ipureintro; exact ⟨⟨cf, hcf0⟩, hN⟩
        iexists g.γfo
        iframe Hpin Ht Hl2 Hl3 Hγk
        iexists J; iexact Hvb
      iframe Hdt1 Hlive Hco
      iexact Hsnaps
    imodintro
    iapply hQu (oc, i') ((jd, cd, (some (jm, cm, some (J, crOutHA J h0 oc)) : DataSub), Dd) :
      Fs.Ino × DirCl × DataSub × backend.Data)
    iunfold dataFOpenW
    iunfold isDataStore
    iframe Hinv HH Ha Hvw Hdr Hpin

end glue

/-! ## `hOpen` at the real data store -/

section top
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj]

/-- **The open's rows at code's row state `x`** (what `btfFxR`'s `R dc x d` must give the open, `btfOpenR`'s `hR`):
the snapshot directory `J` and code's claim `h` on `db` that `x` names, `db` naming nothing or a file there, nothing
meaning the open's data is empty; code's half of the claim in `existHalf`'s form (`existHalfPre`, what `Exist` gives
back), and the claim's facts (`dataFPn`: coherent, its writes of `db` below a committed bound). -/
def btfRowsR (dc : DataN) (x : Fs.Ino × DirCl × DataSub × backend.Data) (d : DataAbs) : IProp GF :=
  iprop(∃ (jm : Fs.Ino) (cm : DirCl) (J : Fs.Ino) (h : Fs.NamesH),
    ⌜x.2.2.1 = some (jm, cm, some (J, h)) ∧
      (h.cur !! go!"db" = none ∨ ∃ i, h.cur !! go!"db" = some (.file i)) ∧
      (h.cur !! go!"db" = none → btfD0 d = ∅)⌝ ∗
    bootstrapBackend.existHalfPre (config.backendPathOf dc.dd) (.only [go!"db"]) J (1 : Qp).half h ∗
    □ dataFPn J h)

/-- **The open's resources `btfFxR` does not hold** (P15): the open token, the client's step law at `cl.IC`, and the
payload at `(∅, ∅)` made from the owner's side (`KBfresh`; the payload the open takes at the empty data, where the
lifecycle holds none). (#92 D28 (2): the mode's saved predicates are the open's inputs `dataFOIn g fo`, not the
store's.) (#92 P15, E #92 7615595371) The three credits and the sync law are no longer here: `hOpen` takes them from
`bootFirstS` (its pre's `£ 3`, its premise `⊢ kbSyncI cl.KBc cl.Out`); the step law and `KBfresh` wait on P15's option
2 + 3. -/
def btfOpenRes (cl : DataCl GF) (g : DataG) : IProp GF :=
  iprop(token g.γfo ∗ kbStepI cl.KBc cl.IC ∗ □ (cl.KBown ∗ cl.Rk0 ==∗ cl.KBc ∅ ∅))

/-- **The open's update output** (`Qc0`): code's witness after the commit at the outcome's inode, at the abstract
state `dStep d`. -/
def btfQc0R (_cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (y : Option (Nat × Nat × Fs.Ino) × Fs.Ino) : IProp GF :=
  iprop(∃ (x : Fs.Ino × DirCl × DataSub × backend.Data) (J : Fs.Ino),
    dataFOpenW dc cl g γt (dStep d) x J y.2 (btfD0 d))

/-- **The open's frame** (`Qo0`): the witness and code's half of the claim on the backend's name at the outcome's
inode. -/
def btfQo0R (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (y : Option (Nat × Nat × Fs.Ino) × Fs.Ino) : IProp GF :=
  iprop(btfQc0R cfg dc cl g γt d y ∗ ∃ J : Fs.Ino, onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 J))

/-- **The path law's rest** (`Qk`): the witness and the open's commit invariant as the registry's handle. -/
def btfQkR (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (i0 : Fs.Ino) : IProp GF :=
  iprop(btfQc0R cfg dc cl g γt d (none, i0) ∗ bkHandle dc cl g (g.γfo, i0, g.o))

/-- `existHalf`'s claim as the crash-mode open takes it (`dataOpen0KC`'s input), with code's facts. -/
theorem existHalfPre_open (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (p : GoString)
    (hp : p = dataBkPath cfg) (J : Fs.Ino) (h : Fs.NamesH) (Pn : Fs.NamesH → IProp GF)
    (hf : h.cur !! go!"db" = none ∨ ∃ i, h.cur !! go!"db" = some (.file i)) :
    bootstrapBackend.existHalfPre p (.only [go!"db"]) J (1 : Qp).half h ∗ □ Pn h ⊢
      onFs iprop(∃ (R : Fs.Roots) (d b : GoString) (dq : DFrac) (qc : Qp),
        ⌜dataBkPath cfg = child d b ∧ NameOk b ∧
          (h.cur !! b = none ∨ ∃ i, h.cur !! b = some (.file i)) ∧ PathFits (dataBkPath cfg)⌝ ∗
        osInv ∗ osSharedInv R ∗ osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗
        osNames J (.only [b]) (DFrac.own srvRowShare) h ∗ □ Pn h) := by
  subst hp
  rcases hfs : theFs GF with _ | cf
  · simp only [bootstrapBackend.existHalfPre, onFs_none hfs]
    iintro ⟨H, -⟩
    iexact H
  simp only [bootstrapBackend.existHalfPre, onFs_some hfs]
  iintro ⟨⟨%R, %dr, %b, %dq, %qc, %hpp, Hi, Hs, Hp, Hc, Hn⟩, #HPn⟩
  obtain ⟨hpath, hb, -, hfit, -⟩ := hpp
  have hdb : NameOk go!"db" := by unfold NameOk; decide
  have hbdb : b = go!"db" := by
    have h1 := congrArg baseOf (hpath.symm.trans (show dataBkPath cfg =
      child (config.snapDirOf cfg.DataDir') go!"db" from rfl))
    rwa [Fs.baseOf_child' _ _ hb, Fs.baseOf_child' _ _ hdb] at h1
  subst hbdb
  iexists R, dr, go!"db", dq, qc
  simp only [srvRowShare]
  iframe Hi Hs Hp Hc Hn HPn
  ipureintro; exact ⟨hpath, hb, hf, hfit⟩

/-- **`hOpen` at the real data store** (`BtFData.hOpen` at `Fx := btfFxR R`, `D0 := btfD0`, `mf := btfMf`, `Qc0 :=
btfQc0R`, `Qo0 := btfQo0R`, all three cases: an existing file at any data, or none, which the open creates), under
the proposals' hypotheses: no `UnsafeNoFsync` (P14), the open's resources `btfOpenRes` (P15), the pre-images
pre-`wal.Create` (P20), and the rows law `hR`. -/
theorem btfOpenR (R : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF)
    (hR : ∀ dc x d, R dc x d ⊢ btfRowsR dc x d)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName)
    (hdd : dc.dd = cfg.DataDir') (hnf : cfg.UnsafeNoFsync' = false)
    (hpc : ∀ D, bkImage.bkPreImage D → cl.C.preCreate D) (hsy : ⊢ kbSyncI cl.KBc cl.Out) (fo : DataFO GF)
    (hfo : fo.IC = cl.IC ∧ fo.Out = cl.Out) (d : DataAbs) :
    btfFxR R dc cl g γt d ∗ btfRkOut cl g d ∗ btfOpenRes cl g ∗ £ 3 ∗ dataFOIn g fo ⊢
      ∀ (P : backend.BParams) (W Pk : backend.BNames → IProp GF),
        backend.newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' (btfD0 d)
          (btfQc0R cfg dc cl g γt d) (btfQo0R cfg dc cl g γt d) P W Pk (btfMf cfg dc cl g γt fo) := by
  obtain ⟨hI, hO⟩ := hfo
  unfold btfFxR dataFOIn btfMf
  rw [hI, hO]
  rcases hfs : theFs GF with _ | cf
  · iintro ⟨⟨-, %x, -, -, HR, -, -⟩, -, -, -, -⟩
    ihave HR := hR dc x d $$ HR
    iunfold btfRowsR at HR
    icases HR with ⟨%jm, %cm, %J, %h, -, Hpre, -⟩
    simp only [bootstrapBackend.existHalfPre, onFs_none hfs]
    iexfalso; iexact Hpre
  iintro ⟨⟨#Hds, %x, Hc, %hp, HR, ⟨%X, %γnm, %γhw, %γds, #Hmi⟩, Hpin⟩, Hrk, Hres, Hlc, #Hsv, #Hso⟩
  ihave Hor : iprop(dataUkShot g ∨ (⌜btfD0 d = ∅⌝ ∗ cl.Rk0)) $$ [Hrk]
  · unfold btfRkOut
    icases Hrk with (⟨#Hs, -⟩ | H)
    · ileft; iexact Hs
    · iright; iexact H
  ihave HR := hR dc x d $$ HR
  iunfold btfRowsR at HR
  icases HR with ⟨%jm, %cm, %J, %h, %ht, Hpre, #HPn⟩
  obtain ⟨hx, hfile, hnone⟩ := ht
  iunfold dataCodeFoR at Hc
  icases Hc with ⟨Ha, %jd, %J0, %i1, Hvw, -, -, Hk, -, Hdr⟩
  iunfold btfOpenRes at Hres
  icases Hres with ⟨Ht, #Hst, #Hfr⟩
  ihave #Hsy := hsy
  ihave Hupd := btfOpenGlue cfg dc cl g fo γt d x J J0 i1 (btfD0 d) jm cm h X γnm γhw γds hx rfl hp.1 hfile hnone
    ⟨cf, hfs⟩ (hpc ∅ (.inl rfl)) (btfQc0R cfg dc cl g γt d)
    (fun y x' => by unfold btfQc0R; iintro H; iexists x', J; iexact H) $$ [Hds Ha Hvw Hk Hdr Ht Hlc Hmi Hpin Hor]
  · unfold dataFOpenIn
    iframe Hfr Hmi Hor
    iframe Hds Ha Hvw Hk Hdr Ht Hlc Hpin
  ihave Hn0 := existHalfPre_open cfg (config.backendPathOf dc.dd) (by rw [hdd]) J h (dataFPn J) hfile $$ [Hpre]
  · iframe Hpre HPn
  ihave Hkb := dataKBStep_holds g.o cl cl.IC cl.Out $$ []
  · isplitl []
    · iexact Hst
    · iexact Hsy
  icases Hkb with ⟨#Hst', #Hsy'⟩
  unfold dataMd dataMdO
  iapply dataOpen0KC cfg J h (btfD0 d) (dataKB g.o cl) (fun Dl Dc => dataKB_timeless g.o cl Dl Dc) (dataICw g.o cl.IC) (dataOutw g.o cl.Out)
    fo.gic fo.gout g.γfo (config.snapDirOf cfg.DataDir') hnf rfl
    (fun i => btfQc0R cfg dc cl g γt d (none, i)) _ _
    (fun _ => by unfold btfQc0R; exact .rfl)
    (fun y => by
      unfold btfQo0R btfQc0R
      iintro ⟨HA, Hn⟩
      iframe HA
      iexists J; iexact Hn) (dataFPn J)
  iframe Hn0 Hsv Hso Hupd Hst' Hsy'

/-- **`hPath` at `btfQo0R`/`btfQkR`**: the record's path row `bPathQ … srvRowShare J` from the tag and code's half of
the claim in the frame (`dataBPathQ`), the witness and the commit invariant (as `bkHandle`) beside it. -/
theorem btfPathR (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (fo : DataFO GF) (d : DataAbs) (i0 : Fs.Ino) :
    ⊢ bootPathLaw cfg (btfQo0R cfg dc cl g γt d) i0 (btfMf cfg dc cl g γt fo) (btfQkR cfg dc cl g γt d i0) := by
  iunfold bootPathLaw
  iintro !> %γB %P' %W %Pk Ho #Ht
  simp only [btfMf, dataMd, dataMdO, BModeF.at, BMode.tagOf, openOutM, bootPathRow]
  icases Ho with ⟨#Hci, ⟨%oc, Hq⟩, -⟩
  iunfold btfQo0R at Hq
  icases Hq with ⟨Hw, %J, Hn⟩
  imodintro
  isplitl [Hn]
  · iexists J
    iapply dataBPathQ
    iframe Ht Hn
  iunfold btfQkR
  isplitl [Hw]
  · unfold btfQc0R
    icases Hw with ⟨%x, %J', Hw⟩
    iexists x, J'
    iexact Hw
  iunfold bkHandle
  iexists γB, P', W γB, Pk γB, dataICw g.o fo.IC, dataOutw g.o fo.Out, fo.gic, fo.gout
  iexact Hci

end top

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
