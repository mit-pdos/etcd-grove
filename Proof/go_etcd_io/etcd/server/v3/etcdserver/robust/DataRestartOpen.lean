/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4 Bt-DATA; branch `robust-m4-bt-data2/2026-12-09`, not for landing).** The data store's
instance of `bootstrapBackend.specRestartAtM`'s mode parameters and laws (`Spec/.../bootstrapBackendRestartAt.lean`):
what the generic restart core (CORE's `BootRestartG.lean`) takes for the backend, at the data store `isDataStore c cl g
γt` (n2os's `DataRep.lean`, after D1-D6) and its client's side. The slot-world analogues are dist/crash's
`crashK.srvOpen0Lent` (the open's file input), `crashK.srvStopLent` (the stop), `crashK.srvRecLawK` (the recovery's
bundle), and `CrashContractK.lean`'s `srvBootMd0`/`srvBootMd1`.

The instance (`dataRestartModes` packages it):
* `md0 := dataMd g cl IC0 Out0 gic0 gout0 γo` (crash mode, the store's payload `dataKB g cl`, the open's token `γo`,
  which the body's `DataPh.ropen` holds from the open's commit point, and `run true`'s `dataBkOpen` after);
* `Fx := dataFx …`: the client's side (`dataClientR`: the store, the abstract state's half, `dataBorn`, code's half of the
  backend path's claim), the open's token, credits, and the payload's step/sync laws with the saved predicates;
* `Qu0`/`Qc0`: the client's witness that the body is at `ropen` at `(i0, D, γo)` (`dataROpenW`), with a quarter / half of
  the claim, as `srvCodeQc`/`srvOpen0Law`; `Qs := Qc0` (the stop is the identity on the store: the record's crash law
  covers the stopped and closed backend, `cmtBodyK`'s arms);
* the recovery at `(j, Ds)`: `c2 := srvRowShare`, `s2 := some srvRowShare`, the new open's mode `dataMd … γo1`, the
  rename's output `dataQrJ` (the body at `ren j`), the new open's frames at the recovered abstract state.

Gaps (named `….law`s or listed in SCAFFOLD.md "M4 Bt-DATA"): the store's rep holds the whole claim on `db`
(`dataDbName`), where `Exist`, `bkRecParts`' `bPathQ` and `fileAtID` need code to hold a share (request D7); the client
cannot observe the body's sub-state (request D8); `kbStepI`/`kbSyncI` over `dataKB` are not provable from the client's
laws (the `γdb` half in `dataKB` steps only with the body's, `dataKBStep.law`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestart
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendRestartAt
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendExistNamed

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section modes
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- The backend's path of the configuration. -/
abbrev dataBkPath (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : GoString :=
  config.backendPathOf cfg.DataDir'

/-! ## The modes -/

/-- **The store's crash mode** (`specRestartAtM`'s `md0` and `bmJ`; `srvBootMd0`/`srvBootMd1`'s analogue): the
store's payload `dataKB g cl` (the `γdb` half and the client's `KBc`), the client's certificate `IC` saved at `gic`, its
sync output `Out` at `gout`, the open's token `γo` (a token per open: the body's `ropen` holds it, `recHandle` at
`(i0, D, γo)`, then `run true`'s `dataBkOpen` at `(γo, i0)`). -/
def dataMd (g : DataG) (cl : DataCl GF) (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF)
    (gic gout γo : GName) : BModeF HasLC.hasLC GF :=
  .crash (dataKB g cl) IC Out gic gout γo rfl (fun Dl Dc => dataKB_timeless g cl Dl Dc)

theorem dataMd_tagOf (g : DataG) (cl : DataCl GF) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) (gic gout γo : GName) (i : Fs.Ino) :
    ((dataMd g cl IC Out gic gout γo).at i).tagOf = some i := rfl

/-! ## The client's side and the open's frames -/

/-- **The data client's side at a restart** (what `compK`'s `dir` holds for the data store; `dataBoot_born`'s output
with code's half of the backend path's claim and the view, D8/D9): the store, the abstract state's half `γa`, the
birth, `nameAtFQJ` at the rows' share on the name `db` of the snapshot directory `J` naming the backend file `i0`, and
the client's half of the view at `(.run false, J, i0)`. -/
def dataClientR (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) : IProp GF :=
  iprop(isDataStore c cl g γt ∗ ghostVar g.γa (1 : Qp).half d ∗ dataBorn c.γf ∗
    onFs (nameAtFQJ (dataBkPath cfg) srvRowShare i0 J) ∗ dataView g (.run false, J, i0))

/-- **The open's inputs beyond the client's side** for the mode `dataMd … γo`: the open's token, three later credits
(two for `ropen`'s record crash law, one to register the record's pin in `dataHB`'s registry), the payload's step and
sync laws (`dataKBStep.law`'s gap) and the saved certificate and output predicates. -/
def dataOpenIn (g : DataG) (cl : DataCl GF) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) (gic gout γo : GName) : IProp GF :=
  iprop(token γo ∗ £ 3 ∗ kbStepI (dataKB g cl) IC ∗ kbSyncI (dataKB g cl) Out ∗
    savedPredOwn gic DFrac.discard (fun p : backend.Data × backend.Data => IC p.1 p.2) ∗
    savedPredOwn gout DFrac.discard Out)

/-- **`specRestartAtM`'s `Fx` at the store** (`srvOpen0Law`'s `Wt ⟨w, .settled⟩ ∗ nameAtFQJ …`). -/
def dataFx (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) (gic gout γo : GName) : IProp GF :=
  iprop(dataClientR cfg c cl g γt d J i0 ∗ dataOpenIn g cl IC Out gic gout γo)

/-- **The client's witness of an open in flight**: the store, the abstract state's half, the view's half at
`(.ropen, J, i0)` (D9), the open's record pinned at `(i0, D, γo)`. -/
def dataROpenW (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data)
    (γo : GName) : IProp GF :=
  iprop(isDataStore c cl g γt ∗ dataBorn c.γf ∗ ghostVar g.γa (1 : Qp).half d ∗ dataView g (.ropen, J, i0) ∗
    dataPinK g.γpr (i0, D, γo))

/-- **The first open's update output** (`specRestartAtM`'s `Qu0`; `srvCodeQc`'s analogue): the witness and a quarter of
the claim on `db` of `J`. -/
def dataQu0 (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data)
    (γo : GName) : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF :=
  fun _ => iprop(dataROpenW c cl g γt d J i0 D γo ∗
    onFs iprop(∃ hh : Fs.NamesH, Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) hh))

/-- **The first open's frame** (`specRestartAtM`'s `Qc0`; `srvOpen0Law`'s closing frame): the witness and code's half of
the claim back. -/
def dataQc0 (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data) (γo : GName) : IProp GF :=
  iprop(dataROpenW c cl g γt d J i0 D γo ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare i0 J))

/-- **The recovery's caller resource** (`specRestartAtM`'s `Kp`): the second open's inputs (its token `γo1`, credits,
laws, saved predicates), and two credits for the rename's step into `ren j`. -/
def dataKp (g : DataG) (cl : DataCl GF) (IC1 : backend.Data → backend.Data → IProp GF)
    (Out1 : backend.Data → IProp GF) (gic1 gout1 γo1 : GName) : IProp GF :=
  iprop(dataOpenIn g cl IC1 Out1 gic1 gout1 γo1 ∗ £ 2)

/-- **The recovery's abstract state** after the rename of `<j>.snap.db` (`dataRecoverAbs`; unchanged if `j` is no
received image, which the recovery law's premise refutes). -/
def dataRecD (d : DataAbs) (j : w64) : DataAbs := (dataRecoverAbs d j).getD d

/-- **The rename's output** (`specRestartAtM`'s `QrJ j Ds is`; `srvRecLaw`'s `Wt ⟨w, .renamed j⟩ ∗ srvSnapShot`): the
store, the abstract state at the rename in flight (`dataRenPend d Ds`: the body at `ren j`, the renamed file `is`). -/
def dataQrJ (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (j : w64) (Ds : backend.Data)
    (_is : Fs.Ino) : IProp GF :=
  iprop(isDataStore c cl g γt ∗ dataBorn c.γf ∗ ghostVar g.γa (1 : Qp).half (dataRenPend d Ds) ∗
    ⌜d.snaps !! j = some Ds⌝)

/-- **The second open's update output** (`QuJ j`): the witness at the recovered state, the record at the renamed inode
`x.2`, a quarter of the claim. -/
def dataQuJ (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J : Fs.Ino) (γo1 : GName)
    (j : w64) : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF :=
  fun x => iprop(∃ Ds : backend.Data, ⌜d.snaps !! j = some Ds⌝ ∗ dataROpenW c cl g γt (dataRecD d j) J x.2 Ds γo1 ∗
    onFs iprop(∃ hh : Fs.NamesH, Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) hh))

/-- **The second open's frame** (`QcJ j`): the witness at the recovered state, code's half of the claim at the renamed
inode. -/
def dataQcJ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J : Fs.Ino) (γo1 : GName) (j : w64) :
    Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF :=
  fun x => iprop(∃ Ds : backend.Data, ⌜d.snaps !! j = some Ds⌝ ∗ dataROpenW c cl g γt (dataRecD d j) J x.2 Ds γo1 ∗
    onFs (nameAtFQJ (dataBkPath cfg) srvRowShare x.2 J))

/-- **The client's side once the backend runs** (the posts' target; `compK`'s `run` for the data store): the store at
`run true` over the open at `(γo, i0)` (its commit invariant registered, `dataPin_addPk`), the abstract state's half.
Code's half of the claim is in the record's path row (`bootPathRow`'s `bPathQ … srvRowShare J`). -/
def dataRunC (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (γo : GName) :
    IProp GF :=
  iprop(isDataStore c cl g γt ∗ dataBorn c.γf ∗ ghostVar g.γa (1 : Qp).half d ∗ dataView g (.run true, J, i0) ∗
    dataPinK g.γpk (γo, i0))

/-- **What the path law leaves beside the path row, the kept open** (CORE's `bootPathLaw`'s `Qk` at the first open):
the witness of the open in flight and the open's commit invariant as the registry's handle (`bkHandle`, from
`openOutM`'s `cmtInvKc`, persistent), for the post's step to `run true`. -/
def dataKeptK (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data)
    (γo : GName) : IProp GF :=
  iprop(dataROpenW c cl g γt d J i0 D γo ∗ bkHandle c cl g (γo, i0))

/-- **`dataKeptK` for the recovered open** (`Qk` at the snapshot open: fixed before the renamed inode `i1` is known, so
`i1` and the image's data are bound). -/
def dataRecK (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J : Fs.Ino) (γo1 : GName) (j : w64) :
    IProp GF :=
  iprop(∃ (i1 : Fs.Ino) (Ds : backend.Data), ⌜d.snaps !! j = some Ds⌝ ∗ dataKeptK c cl g γt (dataRecD d j) J i1 Ds γo1)

/-! ## The sketch's steps (n2os's sketch, #92 7560340064, over D8/D9's view) -/

/-- **The body's half of the view, at its phase** (every arm holds one, D9): lent out with a continuation that takes it
back. -/
theorem dataBody_view (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) (ph : DataPh) :
    dataBodyAt c cl g d ph ⊢
      ∃ v : DataView, ⌜v.1 = ph⌝ ∗ dataView g v ∗ (dataView g v -∗ dataBodyAt c cl g d ph) := by
  cases ph with
  | first =>
    simp only [dataBodyAt]
    iintro ⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %h, H1, H2, H3, H4, Hdb, H6, H7⟩
    rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
    · isimp only [dataDbFirst] at Hdb
      icases Hdb with ⟨%hD, Hk, %J, %i0, Hv⟩
      iexists (DataPh.first, J, i0)
      iframe Hv
      isplitr; · ipureintro; rfl
      iintro Hv
      iexists blank, jd, cd, none, n, Dd, b
      isplitr; · ipureintro; exact h
      iframe H1 H2 H3 H4 H6 H7
      simp only [dataDbFirst]
      iframe Hk
      isplitr; · ipureintro; exact hD
      iexists J, i0; iexact Hv
    · isimp only [dataDbFirst] at Hdb
      icases Hdb with ⟨%hD, Hk, %J, %i0, Hv⟩
      iexists (DataPh.first, J, i0)
      iframe Hv
      isplitr; · ipureintro; rfl
      iintro Hv
      iexists blank, jd, cd, (some (jm, cm, none)), n, Dd, b
      isplitr; · ipureintro; exact h
      iframe H1 H2 H3 H4 H6 H7
      simp only [dataDbFirst]
      iframe Hk
      isplitr; · ipureintro; exact hD
      iexists J, i0; iexact Hv
    · isimp only [dataDbFirst] at Hdb
      icases Hdb with ⟨%hD, Hf, Hk, %J, %i0, Hv⟩
      iexists (DataPh.first, J, i0)
      iframe Hv
      isplitr; · ipureintro; rfl
      iintro Hv
      iexists blank, jd, cd, (some (jm, cm, some (js, hs))), n, Dd, b
      isplitr; · ipureintro; exact h
      iframe H1 H2 H3 H4 H6 H7
      simp only [dataDbFirst]
      iframe Hf Hk
      isplitr; · ipureintro; exact hD
      iexists J, i0; iexact Hv
  | opened =>
    simp only [dataBodyAt]
    iintro ⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, %b, %x, %h, H1, H2, H3, Hdb, H5, H6⟩
    rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
    · isimp only [dataDbOpened] at Hdb; iexfalso; iexact Hdb
    · isimp only [dataDbOpened] at Hdb; iexfalso; iexact Hdb
    · isimp only [dataDbOpened] at Hdb
      icases Hdb with ⟨%hp, %γo, Hpin, Ht, Hl1, Hl2, Hk, %J, Hv⟩
      iexists (DataPh.opened, J, i0)
      iframe Hv
      isplitr; · ipureintro; rfl
      iintro Hv
      iexists blank, jd, cd, (some (jm, cm, some (js, hs))), n, Dd, i0, Dl, Dc, b, x
      isplitr; · ipureintro; exact h
      iframe H1 H2 H3 H5 H6
      simp only [dataDbOpened]
      isplitr; · ipureintro; exact hp
      iexists γo
      iframe Hpin Ht Hl1 Hl2 Hk
      iexists J; iexact Hv
  | moved =>
    simp only [dataBodyAt]
    iintro ⟨%blank, %jd, %cd, %ms, %n, %Dd, %J, %i0, %Dl, %Dc, %b, %x, %h, H1, H2, H3, H4, Hdn, H6, H7, H8, H9⟩
    iunfold dataDbNameV at Hdn
    icases Hdn with ⟨Hdn, Hv⟩
    iexists (DataPh.moved, J, i0)
    iframe Hv
    isplitr; · ipureintro; rfl
    iintro Hv
    iexists blank, jd, cd, ms, n, Dd, J, i0, Dl, Dc, b, x
    isplitr; · ipureintro; exact h
    iframe H1 H2 H3 H4 H6 H7 H8 H9
    iunfold dataDbNameV
    iframe Hdn Hv
  | run o =>
    simp only [dataBodyAt]
    iintro ⟨%jd, %J, %i0, %Dl, %Dc, %x, %h, H1, H2, H3, Hdn, H5, H6, H7⟩
    iunfold dataDbNameV at Hdn
    icases Hdn with ⟨Hdn, Hv⟩
    iexists (DataPh.run o, J, i0)
    iframe Hv
    isplitr; · ipureintro; rfl
    iintro Hv
    iexists jd, J, i0, Dl, Dc, x
    isplitr; · ipureintro; exact h
    iframe H1 H2 H3 H5 H6 H7
    iunfold dataDbNameV
    iframe Hdn Hv
  | ropen =>
    simp only [dataBodyAt]
    iintro ⟨%jd, %J, %i0, %Dl, %Dc, %x, %h, H1, H2, H3, Hdn, H5, H6, H7⟩
    iunfold dataDbNameV at Hdn
    icases Hdn with ⟨Hdn, Hv⟩
    iexists (DataPh.ropen, J, i0)
    iframe Hv
    isplitr; · ipureintro; rfl
    iintro Hv
    iexists jd, J, i0, Dl, Dc, x
    isplitr; · ipureintro; exact h
    iframe H1 H2 H3 H5 H6 H7
    iunfold dataDbNameV
    iframe Hdn Hv
  | ren j =>
    simp only [dataBodyAt]
    iintro ⟨%jd, %J, %i0, %is, %Ka, %Kb, %Dn, %Ds, %x, %h, H1, H2, H3, Hdn, H5, H6, H7, H8, H9⟩
    iunfold dataRenNameV at Hdn
    icases Hdn with ⟨Hdn, Hv⟩
    iexists (DataPh.ren j, J, is)
    iframe Hv
    isplitr; · ipureintro; rfl
    iintro Hv
    iexists jd, J, i0, is, Ka, Kb, Dn, Ds, x
    isplitr; · ipureintro; exact h
    iframe H1 H2 H3 H5 H6 H7 H8 H9
    iunfold dataRenNameV
    iframe Hdn Hv

/-- **A step of the store at the client's view** (the sketch's shared shape at `⊤`, outside any `os` step): the store
opened at `notCrashed`, the client's abstract state and view agreed with the body's (so the body is at `v.1`), the body
step `hstep` from `v.1` to `v'.1` (it lends the body's view half, checked equal to `v`, and takes the new one), the two
view halves moved to `v'`. -/
theorem dataStore_viewStep (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (v v' : DataView)
    (A B : IProp GF)
    (hstep : dataBodyAt c cl g d v.1 ∗ A ⊢
      ∃ v0 : DataView, dataView g v0 ∗ (⌜v0 = v⌝ -∗ dataView g v' -∗ dataBodyAt c cl g d v'.1 ∗ B)) :
    ⊢ isDataStore c cl g γt -∗ dataView g v -∗ ghostVar g.γa (1 : Qp).half d -∗ A -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataView g v' ∗ ghostVar g.γa (1 : Qp).half d ∗ B := by
  iintro #Hs Hv Ha HA Hnc
  iunfold isDataStore at Hs
  icases Hs with ⟨#Hinv, -⟩
  imod inv_acc (E := ⊤) (show ↑dataN ⊆ (⊤ : CoPset) from CoPset.subseteq_top) $$ Hinv with ⟨Hi, Hclose⟩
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
  icases Hk $$ %h0.symm Hv' with ⟨Hb, HB⟩
  imod Hclose $$ [Hw Hb] with -
  · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists v'.1; iexact Hb
  imodintro
  iframe Hnc Hv Ha HB

/-- **`dataOpenDone_step` at the body** (`ropen` → run true): the open's commit invariant pinned at `(γt', i0)`, its
token and a credit replace the record's pin and token (dropped, superseded); the body's view lent and taken back at
`(.run true, J, i0)` once it is known to be `(.ropen, J, i0)`. -/
theorem dataBody_ropen_run (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) (J i0 : Ino) (γt' : GName) :
    dataBodyAt c cl g d .ropen ∗ iprop(dataPinK g.γpk (γt', i0) ∗ token γt' ∗ £ 1) ⊢
      ∃ v0 : DataView, dataView g v0 ∗ (⌜v0 = (DataPh.ropen, J, i0)⌝ -∗ dataView g (DataPh.run true, J, i0) -∗
        dataBodyAt c cl g d (DataPh.run true, J, i0).1 ∗ iprop(True)) := by
  simp only [dataBodyAt]
  iintro ⟨⟨%jd, %J', %i1, %Dl, %Dc, %x, %htie, Hborn, Hx, Hsp, Hdn, -, Hγ, Hsn⟩, #Hpin, Ht, Hlc⟩
  iunfold dataDbNameV at Hdn
  icases Hdn with ⟨Hdn, Hv⟩
  iexists (DataPh.ropen, J', i1)
  iframe Hv
  iintro %he Hv
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, rfl⟩ := he
  isplitl; rotate_left; · itrivial
  iexists jd, J', i1, Dl, Dc, x
  isplitr; · ipureintro; exact htie
  iframe Hborn Hx Hsp Hγ Hsn
  isplitl [Hdn Hv]
  · iunfold dataDbNameV; iframe Hdn Hv
  simp only [dataBkRun, ↓reduceIte]
  iunfold dataBkOpen
  iexists γt'
  iframe Hpin Ht Hlc


/-! ## The laws -/

/-- **Gap (`dataKBStep.law`)**: the payload's step and sync laws over `dataKB`, from the client's over `cl.KBc`. Not
provable today: `dataKB` holds half of `γdb` at the pair, the body the other half (`dataDbTie`), and `kbStepI` is a
basic update, which cannot open the store to step the body's half. Stated for the lead to decide (request D9: drop the
`γdb` tie from `dataKB`, or step it at the store's commit). -/
abbrev dataKBStep.law (g : DataG) (cl : DataCl GF) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) : Prop :=
  kbStepI (GF := GF) cl.KBc IC ∗ kbSyncI cl.KBc Out ⊢ kbStepI (dataKB g cl) IC ∗ kbSyncI (dataKB g cl) Out

/-- **The client's certificate law lifts to the store's payload** (`kbIcLaw` at `cl.KBc` gives it at `dataKB g cl`:
the `γdb` half is framed). -/
theorem kbIcLaw_dataKB (γ : BNames) (P : BParams) (W Pk : IProp GF) (g : DataG) (cl : DataCl GF)
    (IC : backend.Data → backend.Data → IProp GF) :
    kbIcLaw (GF := GF) γ P W Pk cl.KBc IC ⊢ kbIcLaw γ P W Pk (dataKB g cl) IC := by
  iintro #Hl
  iunfold kbIcLaw at Hl
  iunfold kbIcLaw
  iintro !> %Dl %Dn %S %X HK Ho
  iunfold dataKB at HK
  icases HK with ⟨Hg, HK⟩
  imod Hl $$ %Dl %Dn %S %X HK Ho with ⟨HK, Ho, #Hic⟩
  imodintro
  iframe Ho Hic
  iunfold dataKB
  iframe Hg HK

/-- **The opens' certificate laws** (`specRestartAtM`'s `□ ∀ i, bootIcLaw … (md0.at i)`, and at `bmJ`): from the
client's law at its payload `cl.KBc` (the `bootIcLaw` at the crash mode over `cl.KBc`, any inode and token). -/
theorem dataIcLaw (clr : Cluster) (P : BParams) (g : DataG) (cl : DataCl GF)
    (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γo : GName) :
    (□ ∀ i : Fs.Ino, bootIcLaw clr P (.crash i cl.KBc IC Out gic gout γo rfl cl.hKBt)) ⊢
      □ ∀ i : Fs.Ino, bootIcLaw clr P ((dataMd g cl IC Out gic gout γo).at i) := by
  iintro #Hl
  iintro !> %i
  ihave #Hi := Hl $$ %i
  iunfold bootIcLaw at Hi
  iunfold bootIcLaw
  iintro !> %γA %π %γB %gx %Ir'
  ihave #H := Hi $$ %γA %π %γB %gx %Ir'
  isimp only [kbIcM] at H
  simp only [dataMd, BModeF.at, kbIcM]
  iapply kbIcLaw_dataKB
  iexact H

/-- **`fileutil.Exist` of the backend path on the store's file input** (`specRestartAtM`'s premise `hEx`): `true`, from
`bootstrapBackend.existNamed.law` at code's half of the claim, the rest framed. -/
theorem dataFx_exist (hEx : bootstrapBackend.existNamed.law (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName)
    (d : DataAbs) (J i0 : Fs.Ino) (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF)
    (gic gout γo : GName) (D : backend.Data) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
        dataFx cfg c cl g γt d J i0 IC Out gic gout γo }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(dataBkPath cfg)))
    {{ (b : Bool), RET #b; dataFx cfg c cl g γt d J i0 IC Out gic gout γo ∗ ⌜b = false → D = ∅⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hfx⟩ HΦ
  iunfold dataFx at Hfx
  iunfold dataClientR at Hfx
  icases Hfx with ⟨⟨Hs, Ha, Hb, Hn, Hvw⟩, Hin⟩
  wp_apply (hEx (dataBkPath cfg) srvRowShare i0 J) $$ [$Hpkg $Hn] as Hn
  iapply HΦ
  isplitl [Hs Ha Hb Hn Hvw Hin]
  · iunfold dataFx
    iunfold dataClientR
    iframe Hs Ha Hb Hn Hvw Hin
  ipureintro; intro h; cases h

/-- **The first open's update over the store** (the rep glue `dataOpen0` needs; what is left once D7/D8 land): for
every claim `h` on `db` of `J` naming `i0` and code's quarter of it, an `osAUnc` over the rest of the claim (`¾`: the
body's half, D7, and code's other quarter), the file as a crash leaves it and the payload at `(D, D)`, whose commit hands
back the record's handoff and the claim, and leaves code `dataQu0` (the witness at `ropen`, D8, and the quarter). The
store's side of `crashK.srvOpen0Lent`'s `osAUnc_coiter` (the rows opened at `.settled`, closed at `.open0`). -/
def dataOpenUpdG (path : GoString) (J i0 : Fs.Ino) (D : backend.Data) (KB : backend.Data → backend.Data → IProp GF)
    (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γo : GName)
    (Qu : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) : IProp GF :=
  onFs iprop(∀ (h : Fs.NamesH) (P : BParams) (W Pk : BNames → IProp GF),
    ⌜h.cur !! go!"db" = some (.file i0)⌝ -∗ Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) h -∗
    Fs.osAUnc iprop(Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.threeQuarters) h ∗ bbolt.openFileC h go!"db" D ∗
        KB D D)
      (fun x : Option (Nat × Nat × Fs.Ino) × Fs.Ino => iprop(⌜crIno go!"db" h x.1 x.2⌝ ∗
        bkRecAt x.2 D KB IC Out gic gout γo P W Pk ∗
        crOut J (.only [go!"db"]) go!"db" h (DFrac.own Qp.threeQuarters) x.1))
      Qu ((((⊤ : CoPset) \ ↑(dbNs path)) \ ↑Fs.osN) \ ↑Fs.osShN))

/-- `dataOpenUpdG` at the store (the payload `dataKB g cl`, the update's output `dataQu0`). -/
def dataOpenUpd (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) (gic gout γo : GName) : IProp GF :=
  dataOpenUpdG (dataBkPath cfg) J i0 D (dataKB g cl) IC Out gic gout γo (dataQu0 c cl g γt d J i0 D γo)

private theorem threeQuarters_half' : Qp.threeQuarters = (1 : Qp).half + Qp.quarter :=
  Subtype.ext (by simp only [Qp.val_half, Qp.val_one, Qp.val_add, Qp.val_quarter, Qp.val_threeQuarters]; grind)

private theorem dataN_sub_openMask (p : GoString) :
    (↑dataN : CoPset) ⊆ (((⊤ : CoPset) \ ↑(dbNs p)) \ ↑Fs.osN) \ ↑Fs.osShN := by
  have h0 : (↑dataN : CoPset) ## ↑(dbNs p) := by
    unfold dataN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h1 := dataN_osN
  have h2 := dataN_osShN
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h0 q ⟨hq, hn⟩⟩, fun hn => h1 q ⟨hq, hn⟩⟩,
    fun hn => h2 q ⟨hq, hn⟩⟩

private theorem dataHN_sub_openMask (p : GoString) :
    (↑dataHN : CoPset) ⊆ ((((⊤ : CoPset) \ ↑(dbNs p)) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataN := by
  have h0 : (↑dataHN : CoPset) ## ↑(dbNs p) := by
    unfold dataHN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h1 : (↑dataHN : CoPset) ## ↑Fs.osN := by unfold dataHN Fs.osN; exact ndot_ne_disjoint nroot (by decide)
  have h2 : (↑dataHN : CoPset) ## ↑Fs.osShN := by unfold dataHN Fs.osShN; exact ndot_ne_disjoint nroot (by decide)
  have h3 := dataN_dataHN
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h0 q ⟨hq, hn⟩⟩, fun hn => h1 q ⟨hq, hn⟩⟩,
    fun hn => h2 q ⟨hq, hn⟩⟩, fun hn => h3 q ⟨hn, hq⟩⟩

private theorem srvRowShare_quarters' : srvRowShare = Qp.quarter + Qp.quarter :=
  Subtype.ext (by simp only [srvRowShare, Qp.val_half, Qp.val_one, Qp.val_add, Qp.val_quarter]; grind)

/-- **The first open's file input from code's half of the claim and the store's update** (the rep-independent part of
`dataOpen0`; `crashK.srvOpen0Lent` without the rows): code keeps half of the directory's side for the closing wand,
splits its half of the claim in quarters (the caller's part `qo = some ¼` and the update's), and the closing wand joins
the update's quarter (returned in `dataQu0`) with the caller's part back into `nameAtFQJ … srvRowShare i0 J`. -/
theorem dataOpen0_of (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) (gic gout γo : GName) (dsn : GoString)
    (hnf : cfg.UnsafeNoFsync' = false) (hdst : dataBkPath cfg = child dsn go!"db") :
    onFs (nameAtFQJ (dataBkPath cfg) srvRowShare i0 J) ∗ kbStepI (dataKB g cl) IC ∗ kbSyncI (dataKB g cl) Out ∗
      savedPredOwn gic DFrac.discard (fun p : backend.Data × backend.Data => IC p.1 p.2) ∗
      savedPredOwn gout DFrac.discard Out ∗ dataOpenUpd cfg c cl g γt d J i0 D IC Out gic gout γo ⊢
    ∀ (P : BParams) (W Pk : BNames → IProp GF),
      newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D (dataQu0 c cl g γt d J i0 D γo)
        (fun x => iprop(⌜x.2 = i0⌝ ∗ dataQc0 cfg c cl g γt d J i0 D γo)) P W Pk (dataMd g cl IC Out gic gout γo) := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]
    iintro ⟨Hf, -⟩
    iexfalso; iexact Hf
  letI := S; letI := ok; letI := has
  have hdb : NameOk go!"db" := by unfold NameOk; decide
  have hsplit : ∀ hh : NamesH, osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own srvRowShare) hh ⊣⊢
      osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own Qp.quarter) hh ∗
        osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own Qp.quarter) hh := by
    intro hh
    rw [srvRowShare_quarters']
    exact osNames_frac (L := hG.goose_localGS) J (.only [go!"db"]) Qp.quarter Qp.quarter hh
  iintro ⟨Hn0, Hstep, Hsync, Hsv, Hso, Hupd⟩ %P %W %Pk
  simp only [newFileM, dataMd, nameAtFQJ, dataQc0, dataOpenUpd, dataOpenUpdG, onFs_some hfs]
  icases Hn0 with ⟨%R, %dr, %b, %dq, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hc, Hn⟩
  obtain ⟨hpath, hb, hi, hfit⟩ := hp
  have hbdb : b = go!"db" := by
    have h1 := congrArg baseOf (hpath.symm.trans hdst)
    rwa [Fs.baseOf_child' _ _ hb, Fs.baseOf_child' _ _ hdb] at h1
  subst hbdb
  icases osPathS_dfracHalf R dr dq J $$ Hp with ⟨Hp, Hp2⟩
  icases (osCallPerm_halves (callKey R dr) qc).1 $$ Hc with ⟨Hc, Hc2⟩
  icases (hsplit h).1 $$ Hn with ⟨Hn, Hq⟩
  isplitr
  · ipureintro; exact hnf
  isplitr [Hstep Hsync Hsv Hso]
  rotate_left
  · iframe Hstep Hsync Hsv Hso
  iexists J, go!"db", NameSet.only [go!"db"], h, some Qp.quarter, Qp.threeQuarters
  simp only [osCrOwn, osCrSplit]
  isplitr
  · ipureintro
    exact ⟨by simp [NameSet.Mem], Qp.quarter_add_threeQuarters, fun J hJ => by simp [hi] at hJ⟩
  isplitl [Hp Hc]
  · iunfold nameDirF
    iexists R, dr, dfracHalf dq, qc.half
    iframe Hinv Hsh Hp Hc
    ipureintro; exact ⟨hpath, hb, hfit⟩
  isplitl [Hq]
  · iexact Hq
  isplitl [Hupd Hn]
  · iapply Hupd $$ %h %P %W %Pk %hi Hn
  iintro %x %oc
  rcases oc with _ | ⟨y, s, i⟩
  · simp only [osCrOutO, crOut, ocDur]
    iintro %hcr HQ Hout -
    iunfold dataQu0 at HQ
    isimp only [onFs_some hfs] at HQ
    icases HQ with ⟨HW, %h', Hq'⟩
    have hx : x.2 = i0 := by
      simp only [crIno] at hcr
      rw [hi] at hcr
      injection hcr with hcr
      injection hcr with hcr
      exact hcr.symm
    icases osNames_agree J (.only [go!"db"]) _ _ h' h $$ Hq' Hout with %hh
    subst hh
    ihave Hn := (hsplit h').2 $$ [Hq' Hout]
    · iframe Hq' Hout
    isplitr
    · ipureintro; exact hx
    iframe HW
    iexists R, dr, go!"db", dfracHalf dq, qc.half, h'
    iframe Hinv Hsh Hp2 Hc2 Hn
    ipureintro; exact ⟨hpath, hb, hi, hfit⟩
  · simp only [osCrOutO, crOut]
    iintro - - ⟨%hc, -⟩ -
    exact absurd (hi.symm.trans hc.1) (Option.some_ne_none _)

/-- **The rep glue of the first open** (D7, D8): the store, the abstract state's half, the birth, the open's token and
credits give the store's update `dataOpenUpd`: opened at `notCrashed`, the body at `run false` at `d` (D8: known to be
there) joins its half of the claim (D7) with code's quarter, lends the closed file (`dataBkClosed`'s `fileHoldsMDurS`
as `openFileC`'s settled arm) and the payload `dataKB g cl D D`; the abort closes it unchanged, the commit at `ropen`
with the record's pin registered (`dataReg_add` on `g.γpr`, a credit) and its token and two credits. -/
theorem dataOpenGlue (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) (gic gout γo : GName) (hdb : d.db = some D)
    (hfs : ∃ cf, theFs GF = some cf) :
    isDataStore c cl g γt ∗ ghostVar g.γa (1 : Qp).half d ∗ dataBorn c.γf ∗ dataView g (.run false, J, i0) ∗
      token γo ∗ £ 3 ⊢
      dataOpenUpd cfg c cl g γt d J i0 D IC Out gic gout γo := by
  obtain ⟨cf, hcf0⟩ := hfs
  -- the program's instances are the ones in scope (`FsCtx` is a subsingleton)
  haveI hne : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne
    rw [hS] at h1
    exact h1
  have h34 : ∀ hh : Fs.NamesH, Fs.osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own Qp.threeQuarters) hh ⊣⊢
      Fs.osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own (1 : Qp).half) hh ∗
        Fs.osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own Qp.quarter) hh := by
    intro hh
    rw [threeQuarters_half']
    exact Fs.osNames_frac (L := hG.goose_localGS) J (.only [go!"db"]) (1 : Qp).half Qp.quarter hh
  simp only [dataOpenUpd, dataOpenUpdG, onFs_eq]
  iintro ⟨Hs, Ha, Hb, Hvw, Ht, Hlc⟩ %h %P %W %Pk %hi Hq
  iapply Fs.osAUnc_coiter _ _ _ iprop(isDataStore c cl g γt ∗ ghostVar g.γa (1 : Qp).half d ∗ dataBorn c.γf ∗
      dataView g (.run false, J, i0) ∗ token γo ∗ £ 3 ∗
      Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) h) _ $$ [] [$Hs $Ha $Hb $Hvw $Ht $Hlc $Hq]
  iintro !> ⟨#Hs, Ha, #Hb, Hvw, Ht, Hlc, Hq⟩
  unfold Fs.osAUncPre
  iintro Hnc
  iunfold isDataStore at Hs
  icases Hs with ⟨#Hinv, #HH⟩
  imod inv_acc (E := ((((⊤ : CoPset) \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \ ↑Fs.osShN))
    (dataN_sub_openMask _) $$ Hinv with ⟨Hi, Hclose⟩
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
  icases Hbody with ⟨%jd, %J', %i1, %Dl, %Dc, %x, %htie, #Hborn, Hx, Hsp, Hdn, Hbk, Hγ, Hsn⟩
  iunfold dataDbNameV at Hdn
  icases Hdn with ⟨Hdn, Hv⟩
  icases dataView_agree g _ _ $$ Hvw Hv with %hv2
  simp only [Prod.mk.injEq] at hv2
  obtain ⟨-, rfl, rfl⟩ := hv2
  isimp only [dataBkRun, Bool.false_eq_true, ↓reduceIte] at Hbk
  icases Hbk with ⟨%hDc, Hcl⟩
  subst hDc
  iunfold dataBkClosed at Hcl
  icases Hcl with ⟨Hf, HK⟩
  have hlive : dbLive Dc := htie.2.2.2.2.1
  have hDl : Dc = D := by
    have h1 := htie.1.1
    rw [hdb] at h1
    exact (Option.some.inj h1).symm
  subst hDl
  iunfold dataDbName at Hdn
  icases Hdn with ⟨%hfs', %h', Hn2, #Hcrn⟩
  icases Fs.osNames_agree J (.only [go!"db"]) _ _ h' h $$ Hn2 Hq with %hh
  subst hh
  ihave Hn := (h34 h').2 $$ [Hn2 Hq]
  · iframe Hn2 Hq
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ ((((⊤ : CoPset) \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \
    ↑Fs.osShN) \ ↑dataN from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [Hn Hf HK]
  · iframe Hn HK
    simp only [bbolt.openFileC, hi]
    iunfold bbolt.fileHoldsMDurCI
    ileft
    iapply bbolt.fileHoldsMDurS_C _ _ (dbLive_ne hlive) $$ Hf
  iframe Hnc
  isplit
  · -- abort: the body back at `run false`, unchanged
    iintro ⟨Hn, Hf, HK⟩
    ihave Hf : bbolt.fileHoldsMDurS i0 Dc $$ [Hf]
    · isimp only [bbolt.openFileC, hi] at Hf
      iunfold bbolt.fileHoldsMDurCI at Hf
      icases Hf with (Hf | ⟨%he, -⟩)
      · iapply bbolt.fileHoldsMDurC_S $$ Hf
      · iexfalso; ipureintro; exact dbLive_ne hlive he
    imod Hmcl with -
    icases (h34 h').1 $$ Hn with ⟨Hn2, Hq⟩
    imod Hclose $$ [Hw Hx Hsp Hn2 Hv Hf HK Hγ Hsn] with -
    · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists (DataPh.run false)
      isimp only [dataBodyAt]
      iexists jd, J, i0, Dc, Dc, x
      isplitr; · ipureintro; exact htie
      iframe Hborn Hx Hsp Hγ Hsn
      isplitl [Hn2 Hv]
      · iunfold dataDbNameV; iunfold dataDbName
        iframe Hv
        isplitr; · ipureintro; exact hfs'
        iexists h'; iframe Hn2 Hcrn
      isimp only [dataBkRun, Bool.false_eq_true, ↓reduceIte]
      isplitr; · ipureintro; trivial
      iunfold dataBkClosed
      iframe Hf HK
    imodintro
    try dsimp only
    iframe Ha Hvw Ht Hlc Hq Hb
    iunfold isDataStore
    iframe Hinv HH
  · -- commit: the record pinned, the body at `ropen`
    iintro %xx
    rcases xx with ⟨_ | ⟨y, s, ii⟩, i'⟩
    · simp only [crOut]
      iintro ⟨%hcr, #Hrec, Hn⟩
      have hx : i' = i0 := by
        simp only [crIno] at hcr
        rw [hi] at hcr
        injection hcr with hcr
        injection hcr with hcr
        exact hcr.symm
      subst i'
      imod Hmcl with -
      icases Hlc with ⟨Hl1, Hl2, Hl3⟩
      ihave #Hreg : inv dataHN (dataHB c cl g) $$ [HH]
      · iunfold dataH at HH; icases HH with ⟨-, Hr⟩; iexact Hr
      imod inv_acc (E := (((((⊤ : CoPset) \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataN))
        (dataHN_sub_openMask _) $$ Hreg with ⟨Hrb, Hclose2⟩
      imod lc_fupd_elim_later $$ Hl1 Hrb with Hrb
      iunfold dataHB at Hrb
      icases Hrb with ⟨Hps, Hpr, Hpk⟩
      imod dataReg_add g.γpr (recHandle c cl g) (i0, Dc, γo) $$ [Hpr] with ⟨Hpr, #Hpin⟩
      · iframe Hpr
        iunfold recHandle
        iexists IC, Out, gic, gout, P, W, Pk
        iexact Hrec
      imod Hclose2 $$ [Hps Hpr Hpk] with -
      · inext; iunfold dataHB; iframe Hps Hpr Hpk
      imod dataView_update g _ _ (DataPh.ropen, J, i0) $$ Hvw Hv with ⟨Hvw, Hv⟩
      icases (h34 h').1 $$ Hn with ⟨Hn2, Hq⟩
      imod Hclose $$ [Hw Hx Hsp Hn2 Hv Ht Hl2 Hl3 Hγ Hsn] with -
      · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists DataPh.ropen
        isimp only [dataBodyAt]
        iexists jd, J, i0, Dc, Dc, x
        isplitr; · ipureintro; exact htie
        iframe Hborn Hx Hsp Hγ Hsn
        isplitl [Hn2 Hv]
        · iunfold dataDbNameV; iunfold dataDbName
          iframe Hv
          isplitr; · ipureintro; exact hfs'
          iexists h'; iframe Hn2 Hcrn
        iunfold dataBkROpen
        iexists Dc, γo
        iframe Hpin Ht Hl2 Hl3
      imodintro
      iunfold dataQu0
      isimp only [onFs_eq]
      isplitl [Ha Hvw]
      · iunfold dataROpenW
        iunfold isDataStore
        iframe Hinv HH Hb Ha Hvw Hpin
      iexists h'
      iexact Hq
    · simp only [crOut]
      iintro ⟨-, -, %hc, -⟩
      exact absurd (hi.symm.trans hc.1) (Option.some_ne_none _)

/-- **The first open's file input from the store** (law (L1); `specRestartAtM`'s `Fx -∗ ∀ P W Pk, newFileM … md0`;
`crashK.srvOpen0Lent`'s analogue): `dataOpen0_of` over the glue `dataOpenGlue`. -/
theorem dataOpen0 (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) (gic gout γo : GName) (dsn : GoString)
    (hnf : cfg.UnsafeNoFsync' = false) (hdst : dataBkPath cfg = child dsn go!"db") (hdb : d.db = some D) :
    dataFx cfg c cl g γt d J i0 IC Out gic gout γo ⊢
      ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D (dataQu0 c cl g γt d J i0 D γo)
          (fun x => iprop(⌜x.2 = i0⌝ ∗ dataQc0 cfg c cl g γt d J i0 D γo)) P W Pk
          (dataMd g cl IC Out gic gout γo) := by
  iintro Hfx
  iunfold dataFx at Hfx
  icases Hfx with ⟨Hcl, Hin⟩
  iunfold dataClientR at Hcl
  icases Hcl with ⟨Hs, Ha, Hb, Hn, Hvw⟩
  iunfold dataOpenIn at Hin
  icases Hin with ⟨Ht, Hlc, Hstep, Hsync, Hsv, Hso⟩
  rcases hfs : theFs GF with _ | cf
  · iintro %P %W %Pk
    isimp only [nameAtFQJ, onFs_none hfs] at Hn
    iexfalso; iexact Hn
  ihave Hupd := dataOpenGlue cfg c cl g γt d J i0 D IC Out gic gout γo hdb ⟨cf, hfs⟩ $$ [Hs Ha Hb Hvw Ht Hlc]
  · iframe Hs Ha Hb Hvw Ht Hlc
  iapply dataOpen0_of cfg c cl g γt d J i0 D IC Out gic gout γo dsn hnf hdst
  iframe Hn Hstep Hsync Hsv Hso Hupd

/-- **The old backend's stop** (law (L2); `specRestartAtM`'s `□ (Qc0 -∗ |NC={⊤}=> Qs)` at `Qs := Qc0`;
`crashK.srvStopLent`'s analogue): the identity. The store needs no stopped sub-state: `ropen`'s record crash law
(`dataRec_crash`, through `cmtBodyK`'s stopped and closed arms) covers the backend stopped and closed. -/
theorem dataStop (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data) (γo : GName) :
    ⊢ □ (dataQc0 cfg c cl g γt d J i0 D γo -∗ |NC={⊤}=> dataQc0 cfg c cl g γt d J i0 D γo) := by
  iintro !> H Hnc
  imodintro
  iframe H Hnc

/-- **The recovery's bundle at the received image `(j, Ds)`** (law (L3); `specRestartAtM`'s `□` recovery law at the WAL
snapshot's pair, and the revival's take's continuation at a revived pair; `crashK.srvRecLawK`'s analogue): from `Kp`,
the old backend's inode tag and the stopped open's output (`openOutM … (fun _ => Qs) i0 md0`), `bkRecParts` at code's
half (`c2 = s2 = srvRowShare`), the new open's mode `dataMd … γo1`, its frames `dataQuJ`/`dataQcJ` and the rename's
output `dataQrJ`. The rename's update opens the store and moves the body `ropen → ren j` (the old file and payload
taken out of the stopped commit invariant's closed arm with the token `γo`); the continuation's open moves it
`ren j → ropen` at the recovered state `dataRecD d j`. Needs D7, D8. -/
theorem dataRecLaw (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data) (IC0 IC1 : backend.Data → backend.Data → IProp GF)
    (Out0 Out1 : backend.Data → IProp GF) (gic0 gout0 γo gic1 gout1 γo1 : GName) (j : w64) (Ds : backend.Data)
    (hj : d.snaps !! j = some Ds) :
    ⊢ □ (∀ (γB : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF),
        dataKp g cl IC1 Out1 gic1 gout1 γo1 -∗
        tagIno γB.db ((dataMd g cl IC0 Out0 gic0 gout0 γo).at i0).tagOf -∗
        openOutM (dataBkPath cfg) γB P0 W0 Pk0 cfg.UnsafeNoFsync' (fun _ => dataQc0 cfg c cl g γt d J i0 D γo) i0
          (dataMd g cl IC0 Out0 gic0 gout0 γo) -∗
        bkRecParts cfg j Ds γB ((dataMd g cl IC0 Out0 gic0 gout0 γo).at i0).tagOf srvRowShare (some srvRowShare)
          (fun _ => dataMd g cl IC1 Out1 gic1 gout1 γo1) (dataQuJ c cl g γt d J γo1 j) (dataQcJ cfg c cl g γt d J γo1 j)
          (dataQrJ c cl g γt d j Ds) P W Pk) := by
  sorry

/-- The tag's inode and code's half of the claim give the record's path row (`crashK.srvBPathQ_of_open0`). -/
theorem dataBPathQ (γd : DBNames) (path : GoString) (i0 J : Fs.Ino) :
    tagIno (GF := GF) γd (some i0) ∗ onFs (nameAtFQJ path srvRowShare i0 J) ⊢ bPathQ γd path srvRowShare J := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [tagIno, bPathQ, onFs_none hfs]
    iintro ⟨H, -⟩
    iexact H
  simp only [tagIno, bPathQ, onFs_some hfs]
  iintro ⟨#Ht, Hn⟩
  iexists i0
  iframe Ht Hn

/-- (local copy of CORE's `bootPathRow`, `BootRestartG.lean`, the same text: defeq) The record's path row at the tag. -/
def dataPathRow (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γd : DBNames) (t : Option Fs.Ino) : IProp GF :=
  match t with
  | none => backend.bPath γd (config.backendPathOf cfg.DataDir')
  | some _ => iprop(∃ J : Fs.Ino, backend.bPathQ γd (config.backendPathOf cfg.DataDir') srvRowShare J)

/-- (local copy of CORE's `bootPathLaw`, the same text: defeq) The path law at an open's output. -/
def dataPathLaw (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (Qc : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (i : Fs.Ino) (md : BModeF HasLC.hasLC GF) (Qk : IProp GF) :
    IProp GF :=
  iprop(□ ∀ (γB : BNames) (P : BParams) (W Pk : BNames → IProp GF),
    openOutM (config.backendPathOf cfg.DataDir') γB P W Pk cfg.UnsafeNoFsync' Qc i md -∗
    tagIno γB.db (md.at i).tagOf -∗ |={⊤}=> dataPathRow cfg γB.db (md.at i).tagOf ∗ Qk)

/-- **The path law at the first open** (CORE's `bootPathLaw cfg (fun _ => Qc0) i0 md0 Qk` at `Qk := dataKeptK`): the
record's path row `bPathQ … srvRowShare J` from the tag and code's half in the frame (`dataBPathQ`), the witness and
the commit invariant (as `bkHandle`) beside it. -/
theorem dataPathLaw0 (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) (gic gout γo : GName) :
    ⊢ dataPathLaw cfg (fun _ => dataQc0 cfg c cl g γt d J i0 D γo) i0 (dataMd g cl IC Out gic gout γo)
        (dataKeptK c cl g γt d J i0 D γo) := by
  iunfold dataPathLaw
  iintro !> %γB %P %W %Pk Ho #Ht
  simp only [dataMd, BModeF.at, BMode.tagOf, openOutM, dataPathRow]
  icases Ho with ⟨#Hci, ⟨%oc, Hq⟩, -⟩
  iunfold dataQc0 at Hq
  icases Hq with ⟨Hw, Hn⟩
  imodintro
  isplitl [Hn]
  · iexists J
    iapply dataBPathQ
    iframe Ht Hn
  iunfold dataKeptK
  iframe Hw
  iunfold bkHandle
  iexists γB, P, W γB, Pk γB, IC, Out, gic, gout
  iexact Hci

/-- **The path law at the recovered open** (CORE's `∀ is i1, bootPathLaw cfg (QcJ j) i1 (bmJ j Ds is) Qk` at
`Qk := dataRecK`). -/
theorem dataPathLawJ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J : Fs.Ino) (IC1 : backend.Data → backend.Data → IProp GF)
    (Out1 : backend.Data → IProp GF) (gic1 gout1 γo1 : GName) (j : w64) (i1 : Fs.Ino) :
    ⊢ dataPathLaw cfg (dataQcJ cfg c cl g γt d J γo1 j) i1 (dataMd g cl IC1 Out1 gic1 gout1 γo1)
        (dataRecK c cl g γt d J γo1 j) := by
  iunfold dataPathLaw
  iintro !> %γB %P %W %Pk Ho #Ht
  simp only [dataMd, BModeF.at, BMode.tagOf, openOutM, dataPathRow]
  icases Ho with ⟨#Hci, ⟨%oc, Hq⟩, -⟩
  iunfold dataQcJ at Hq
  icases Hq with ⟨%Ds, %hj, Hw, Hn⟩
  imodintro
  isplitl [Hn]
  · iexists J
    iapply dataBPathQ
    iframe Ht Hn
  iunfold dataRecK
  iexists i1, Ds
  isplitr
  · ipureintro; exact hj
  iunfold dataKeptK
  iframe Hw
  iunfold bkHandle
  iexists γB, P, W γB, Pk γB, IC1, Out1, gic1, gout1
  iexact Hci

/-- **The post: the store to `run true`** (both arms): the kept open's witness and commit invariant, a credit and
`notCrashed` register the commit invariant (`dataPin_addPk`) and move the body `ropen → run true` (the store opened at
`notCrashed`; the record's token moves into `dataBkOpen`). Needs D8 (the body at `ropen` at `(i0, γo)`). -/
theorem dataPostRun (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino)
    (D : backend.Data) (γo : GName) :
    ⊢ dataKeptK c cl g γt d J i0 D γo -∗ £ 2 -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataRunC c cl g γt d J i0 γo := by
  iintro HK ⟨Hl1, Hl2⟩ Hnc
  iunfold dataKeptK at HK
  icases HK with ⟨HW, #Hbk⟩
  iunfold dataROpenW at HW
  icases HW with ⟨#Hs, #Hborn, Ha, Hv, -⟩
  ihave #HH : dataH c cl g $$ [Hs]
  · iunfold isDataStore at Hs
    icases Hs with ⟨-, HH⟩
    iexact HH
  imod dataPin_addPk c cl g (γo, i0) $$ Hl1 HH Hbk with #Hpin
  -- (gap D9b) the record's token: the body's `dataBkROpen` holds `token γo'` with the pin `(i0, D', γo')` at some key of
  -- the registry, and nothing ties `γo'` to the client's `γo` (the view is `(ph, J, i0)`): the commit invariant's pin
  -- `(γo, i0)` needs the body's token at `γo`
  ihave Ht : token γo $$ []
  · sorry
  imod dataStore_viewStep c cl g γt d (DataPh.ropen, J, i0) (DataPh.run true, J, i0)
    iprop(dataPinK g.γpk (γo, i0) ∗ token γo ∗ £ 1) iprop(True)
    (dataBody_ropen_run c cl g d J i0 γo) $$ Hs Hv Ha [Ht Hl2] Hnc with ⟨Hnc, Hv, Ha, -⟩
  · iframe Hpin Ht Hl2
  imodintro
  iframe Hnc
  iunfold dataRunC
  iframe Hs Hborn Ha Hv Hpin

/-- The recovered arm's post: `dataPostRun` at the renamed inode. -/
theorem dataPostRec (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (γo1 : GName) (j : w64) :
    ⊢ dataRecK c cl g γt d J γo1 j -∗ £ 2 -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      ∃ (i1 : Fs.Ino), dataRunC c cl g γt (dataRecD d j) J i1 γo1 := by
  iintro HK Hlc Hnc
  iunfold dataRecK at HK
  icases HK with ⟨%i1, %Ds, %hj, HK⟩
  imod dataPostRun c cl g γt (dataRecD d j) J i1 Ds γo1 $$ HK Hlc Hnc with ⟨Hnc, Hr⟩
  imodintro
  iframe Hnc
  iexists i1
  iexact Hr

/-! ## The bundle -/

/-- **What `specRestartAtM` takes of the backend at the data store** (its pre's backend conjuncts, at `Fx := dataFx`,
`md0 := dataMd … γo`, `Qu0 := dataQu0`, `Qc0 = Qs := dataQc0`, `Kp := dataKp`, `c2 := srvRowShare`, `s2 := some
srvRowShare`, `bmJ := fun _ _ _ => dataMd … γo1`, `QuJ := dataQuJ`, `QcJ := dataQcJ`, `QrJ := dataQrJ` at the WAL
snapshot's pair `j`), in the order of the pre. The revival's take's continuation is `dataRecLaw` at the revived pair. -/
def dataRestartModes (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (clr : Cluster)
    (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data)
    (IC0 IC1 : backend.Data → backend.Data → IProp GF) (Out0 Out1 : backend.Data → IProp GF)
    (gic0 gout0 γo gic1 gout1 γo1 : GName) (j : w64) (Ds : backend.Data) : IProp GF :=
  iprop(dataFx cfg c cl g γt d J i0 IC0 Out0 gic0 gout0 γo ∗
    (dataFx cfg c cl g γt d J i0 IC0 Out0 gic0 gout0 γo -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
      newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D (dataQu0 c cl g γt d J i0 D γo)
        (fun x => iprop(⌜x.2 = i0⌝ ∗ dataQc0 cfg c cl g γt d J i0 D γo)) P W Pk (dataMd g cl IC0 Out0 gic0 gout0 γo)) ∗
    □ (∀ i : Fs.Ino, bootIcLaw clr (bootP (storage.openLimit cfg)) ((dataMd g cl IC0 Out0 gic0 gout0 γo).at i)) ∗
    □ (∀ (j' : w64) (Dj : backend.Data) (is i : Fs.Ino), bootIcLaw clr (bootP (storage.openLimit cfg))
        (((fun _ _ _ => dataMd g cl IC1 Out1 gic1 gout1 γo1 : w64 → backend.Data → Fs.Ino → BModeF HasLC.hasLC GF)
          j' Dj is).at i)) ∗
    □ (dataQc0 cfg c cl g γt d J i0 D γo -∗ |NC={⊤}=> dataQc0 cfg c cl g γt d J i0 D γo) ∗
    dataKp g cl IC1 Out1 gic1 gout1 γo1 ∗
    □ (∀ (γB : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF),
        dataKp g cl IC1 Out1 gic1 gout1 γo1 -∗
        tagIno γB.db ((dataMd g cl IC0 Out0 gic0 gout0 γo).at i0).tagOf -∗
        openOutM (dataBkPath cfg) γB P0 W0 Pk0 cfg.UnsafeNoFsync' (fun _ => dataQc0 cfg c cl g γt d J i0 D γo) i0
          (dataMd g cl IC0 Out0 gic0 gout0 γo) -∗
        bkRecParts cfg j Ds γB ((dataMd g cl IC0 Out0 gic0 gout0 γo).at i0).tagOf srvRowShare (some srvRowShare)
          (fun _ => dataMd g cl IC1 Out1 gic1 gout1 γo1) (dataQuJ c cl g γt d J γo1 j) (dataQcJ cfg c cl g γt d J γo1 j)
          (dataQrJ c cl g γt d j Ds) P W Pk))

theorem srvRowShare_fracRest : fracRest srvRowShare (some srvRowShare) := by
  simp only [fracRest, srvRowShare]
  exact Qp.half_add_half 1

/-- **The bundle from the client's side** (the instance's assembly): the client's side, the two opens' inputs, the
client's certificate laws over `cl.KBc` and two credits give `dataRestartModes`, at the WAL snapshot's received image
`(j, Ds)` and the store's backend data `D`. -/
theorem dataRestartModes_of (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (clr : Cluster)
    (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data)
    (IC0 IC1 : backend.Data → backend.Data → IProp GF) (Out0 Out1 : backend.Data → IProp GF)
    (gic0 gout0 γo gic1 gout1 γo1 : GName) (j : w64) (Ds : backend.Data)
    (dsn : GoString) (hnf : cfg.UnsafeNoFsync' = false) (hdst : dataBkPath cfg = child dsn go!"db")
    (hdb : d.db = some D) (hj : d.snaps !! j = some Ds) :
    dataClientR cfg c cl g γt d J i0 ∗ dataOpenIn g cl IC0 Out0 gic0 gout0 γo ∗
      dataKp g cl IC1 Out1 gic1 gout1 γo1 ∗
      (□ ∀ i : Fs.Ino, bootIcLaw clr (bootP (storage.openLimit cfg)) (.crash i cl.KBc IC0 Out0 gic0 gout0 γo rfl cl.hKBt)) ∗
      (□ ∀ i : Fs.Ino, bootIcLaw clr (bootP (storage.openLimit cfg)) (.crash i cl.KBc IC1 Out1 gic1 gout1 γo1 rfl cl.hKBt)) ⊢
    dataRestartModes cfg clr c cl g γt d J i0 D IC0 IC1 Out0 Out1 gic0 gout0 γo gic1 gout1 γo1 j Ds := by
  iintro ⟨Hc, Hin, Hkp, #Hl0, #Hl1⟩
  iunfold dataRestartModes
  ihave #HI0 := dataIcLaw clr (bootP (storage.openLimit cfg)) g cl IC0 Out0 gic0 gout0 γo $$ Hl0
  ihave #HI1 := dataIcLaw clr (bootP (storage.openLimit cfg)) g cl IC1 Out1 gic1 gout1 γo1 $$ Hl1
  ihave #Hst := dataStop cfg c cl g γt d J i0 D γo
  ihave #Hrec := dataRecLaw cfg c cl g γt d J i0 D IC0 IC1 Out0 Out1 gic0 gout0 γo gic1 gout1 γo1 j Ds hj
  iframe Hkp Hst Hrec HI0
  isplitl [Hc Hin]
  · iunfold dataFx; iframe Hc Hin
  isplitr
  · iintro Hfx
    iapply dataOpen0 cfg c cl g γt d J i0 D IC0 Out0 gic0 gout0 γo dsn hnf hdst hdb $$ Hfx
  iintro !> %j' %Dj %is %i
  iapply HI1

end modes

end Robust
end EtcdGrove
end Perennial
