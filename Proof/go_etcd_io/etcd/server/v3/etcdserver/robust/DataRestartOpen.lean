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
cannot observe the body's sub-state (request D8). (D10, H7-D10e 2026-12-09) `kbStepI`/`kbSyncI` over `dataKB` are the
client's (`dataKBStep_holds`): the payload holds `γdb` whole.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.LendRoots
public import Proof.go_etcd_io.etcd.server.v3.storage.SnapHeld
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
store's payload `dataKB g cl` (`γdb` whole, the client's `KBc` and the tie to the open's constants, D10), the client's certificate `IC` saved at `gic`, its
sync output `Out` at `gout`, the open's token `γo` (a token per open: the body's `ropen` holds it, `recHandle` at
`(i0, D, γo)`, then `run true`'s `dataBkOpen` at `(γo, i0)`). -/
def dataMdO (o : DataO) (cl : DataCl GF) (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF)
    (gic gout γo : GName) : BModeF HasLC.hasLC GF :=
  .crash (dataKB o cl) (dataICw o IC) (dataOutw o Out) gic gout γo rfl (fun Dl Dc => dataKB_timeless o cl Dl Dc)

/-- (liveinst T2/T3, 2026-12-10, ledger "D12′ per open") **The mode at the generation's first open's names** (a
restart's opens, a first start's): `dataMdO` at `g.o`. The payload `dataKB g.o cl` and the certificate and output with
the retired arm (`dataICw`, `dataOutw`). -/
abbrev dataMd (g : DataG) (cl : DataCl GF) (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF)
    (gic gout γo : GName) : BModeF HasLC.hasLC GF :=
  dataMdO g.o cl IC Out gic gout γo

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
sync laws (the client's give them, `dataKBStep_holds`, D10) and the saved certificate and output predicates. -/
def dataOpenIn (g : DataG) (cl : DataCl GF) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) (gic gout γo : GName) : IProp GF :=
  iprop(token γo ∗ £ 3 ∗ kbStepI (dataKB g.o cl) (dataICw g.o IC) ∗ kbSyncI (dataKB g.o cl) (dataOutw g.o Out) ∗
    savedPredOwn gic DFrac.discard (fun p : backend.Data × backend.Data => dataICw g.o IC p.1 p.2) ∗
    savedPredOwn gout DFrac.discard (dataOutw g.o Out))

/-- **`specRestartAtM`'s `Fx` at the store** (`srvOpen0Law`'s `Wt ⟨w, .settled⟩ ∗ nameAtFQJ …`). -/
def dataFx (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) (gic gout γo : GName) : IProp GF :=
  iprop(dataClientR cfg c cl g γt d J i0 ∗ dataOpenIn g cl IC Out gic gout γo)

/-- **The client's witness of an open in flight**: the store, the abstract state's half, the view's half at
`(.ropen γo n, J, i0)` (D9, D9b), the open's record pinned at `(i0, D, γo, n)`. (liveinst T1) At the open's names `n`:
a restart's opens at the generation's `g.o`, a live install's at its new open's. -/
def dataROpenW (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data)
    (γo : GName) (n : DataO) : IProp GF :=
  iprop(isDataStore c cl g γt ∗ dataBorn c.γf ∗ ghostVar g.γa (1 : Qp).half d ∗
    dataView g (.ropen γo n, J, i0) ∗ dataPinK g.γpr (i0, D, γo, n) ∗ ⌜d.pend = none ∨ d.pend = d.db⌝)

/-- (integ, 2026-12-11; C5's shot moved off `dataROpenW`) **The restart's witness of its open in flight**: `dataROpenW`
with the generation's shot `dataUkShot g` (#92 D28 (1) C5), which the restart carries to the recovery's second open
(`dataQrJ`). A live install's open (`dataLive_open`) has no shot to carry and uses `dataROpenW` alone. -/
def dataROpenWS (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data)
    (γo : GName) (n : DataO) : IProp GF :=
  iprop(dataROpenW c cl g γt d J i0 D γo n ∗ dataUkShot g)

/-- (#92 D28 (1) C5, E #92 7613082197) **The restart's first open's key input**: code's one-shot re-key of the boot's
unkeyed payload at the backend's data `D` (the restart contract's `dataRekeyAt`), or the generation's shot once spent
(the recovery's second open, from `dataQrJ`). -/
abbrev dataUkIn (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : DataCl GF) (g : DataG)
    (D : backend.Data) : IProp GF :=
  iprop(dataRekeyAt cl (((((⊤ : CoPset) \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataN) D ∨ dataUkShot g)

/-- **The first open's update output** (`specRestartAtM`'s `Qu0`; `srvCodeQc`'s analogue): the witness and a quarter of
the claim on `db` of `J`. -/
def dataQu0 (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data)
    (γo : GName) : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF :=
  fun _ => iprop(dataROpenWS c cl g γt d J i0 D γo g.o ∗
    onFs iprop(∃ hh : Fs.NamesH, Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) hh))

/-- **The first open's frame** (`specRestartAtM`'s `Qc0`; `srvOpen0Law`'s closing frame): the witness and code's half of
the claim back. -/
def dataQc0 (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data) (γo : GName) : IProp GF :=
  iprop(dataROpenWS c cl g γt d J i0 D γo g.o ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare i0 J))

/-- **The recovery's caller resource** (`specRestartAtM`'s `Kp`): the second open's inputs (its token `γo1`, credits,
laws, saved predicates), and two credits for the rename's step into `ren j`. -/
def dataKp (g : DataG) (cl : DataCl GF) (IC1 : backend.Data → backend.Data → IProp GF)
    (Out1 : backend.Data → IProp GF) (gic1 gout1 γo1 : GName) : IProp GF :=
  iprop(dataOpenIn g cl IC1 Out1 gic1 gout1 γo1 ∗ £ 2)

/-- **The recovery's abstract state** after the rename of `<j>.snap.db` at the image's data `Ds` (`dataRecoverAbs`). -/
def dataRecD (d : DataAbs) (Ds : backend.Data) : DataAbs := dataRecoverAbs d Ds

/-- (#92 d4 hSC revival live-install, Option U, 2026-12-11) **The take's row into the rename's output**, at the WAL
snapshot's index `b` (`specRestartAtM` uses one family `QrJ` for the recovery's rename, at `j = b`, and the revival's,
at `j > b`): the recovery's (`j = b`: no take), or the revival's ticket (`dataTakeRev`, code's half, out of
`dataSnapTake`) with the image reaching `j`. `dataRen_done` frees the token with the ticket. -/
def dataRevIn (g : DataG) (cl : DataCl GF) (b j : w64) (Ds : backend.Data) : IProp GF :=
  iprop(⌜j = b⌝ ∨ ((∃ (x0 : Nat) (Js : Fs.Ino) (Dj : backend.Data), dataTakeRev g x0 j Js Dj) ∗
    ⌜uint.nat j ≤ cl.idx Ds⌝))

/-- (Option U) **The take's row out of the durable rename** (`dataRen_done`): the recovery's (`j = b`), or code's free
half of the take token, back after the revival (the generation can take again: a later live install). -/
def dataRevOut (g : DataG) (b j : w64) : IProp GF :=
  iprop(⌜j = b⌝ ∨ ∃ x : Nat, dataTakeFree g x)

/-- **The rename's output** (`specRestartAtM`'s `QrJ j Ds is`; `srvRecLaw`'s `Wt ⟨w, .renamed j⟩ ∗ srvSnapShot`): the
store, the abstract state at the rename in flight (`dataRenPend d' Ds`: the body at `ren j`, the renamed file `is`), where
(D10 R1, H7-D10e 2026-12-09) `d'` is `d` with the backend's data `Dn` the payload's at the rename, the stale open's
commits included (`dataRen_step`): `dataRecD` forgets it. (D26 (b) D3, #92 7609291060, 2026-12-11) The registry
fragment `dataRegAt c j Ds` is gone with the registry `γs`: a lent take's mark carries the image's data. -/
def dataQrJ (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J : Fs.Ino) (b j : w64)
    (Ds : backend.Data) (is : Fs.Ino) : IProp GF :=
  iprop(isDataStore c cl g γt ∗ dataBorn c.γf ∗ dataUkShot g ∗
    (∃ Dn : backend.Data, ghostVar g.γa (1 : Qp).half (dataRenPend { d with db := some Dn } Ds)) ∗
    dataView g (.ren j, J, is) ∗ dataRevIn g cl b j Ds)

/-- (Option U) **The second open's update output without the take's row** (the glue's `Qu`). -/
def dataQuJ0 (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J : Fs.Ino) (γo1 : GName) :
    Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF :=
  fun x => iprop(∃ Ds : backend.Data, dataROpenWS c cl g γt (dataRecD d Ds) J x.2 Ds γo1 g.o ∗
    onFs iprop(∃ hh : Fs.NamesH, Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) hh))

/-- **The second open's update output** (`QuJ j`): the witness at the recovered state, the record at the renamed inode
`x.2`, a quarter of the claim; (Option U) and the take's row out (`dataRevOut`: the revival's free half). -/
def dataQuJ (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J : Fs.Ino) (γo1 : GName)
    (b j : w64) : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF :=
  fun x => iprop(dataQuJ0 c cl g γt d J γo1 x ∗ dataRevOut g b j)

/-- **The second open's frame** (`QcJ j`): the witness at the recovered state, code's half of the claim at the renamed
inode; (Option U) and the take's row out (`dataRevOut`). -/
def dataQcJ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J : Fs.Ino) (γo1 : GName) (b j : w64) :
    Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF :=
  fun x => iprop((∃ Ds : backend.Data, dataROpenWS c cl g γt (dataRecD d Ds) J x.2 Ds γo1 g.o ∗
    onFs (nameAtFQJ (dataBkPath cfg) srvRowShare x.2 J)) ∗ dataRevOut g b j)

/-- **The client's side once the backend runs** (the posts' target; `compK`'s `run` for the data store): the store at
`run true` over the open at `(γo, i0)` (its commit invariant registered, `dataPin_addPk`), the abstract state's half.
Code's half of the claim is in the record's path row (`bootPathRow`'s `bPathQ … srvRowShare J`). -/
def dataRunC (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (γo : GName) :
    IProp GF :=
  iprop(isDataStore c cl g γt ∗ dataBorn c.γf ∗ ghostVar g.γa (1 : Qp).half d ∗ dataView g (.run true, J, i0) ∗
    dataPinK g.γpk (γo, i0, g.o) ∗ dataCurOwn g g.o)

/-- **What the path law leaves beside the path row, the kept open** (CORE's `bootPathLaw`'s `Qk` at the first open):
the witness of the open in flight and the open's commit invariant as the registry's handle (`bkHandle`, from
`openOutM`'s `cmtInvKc`, persistent), for the post's step to `run true`. -/
def dataKeptK (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data)
    (γo : GName) : IProp GF :=
  iprop(dataROpenWS c cl g γt d J i0 D γo g.o ∗ bkHandle c cl g (γo, i0, g.o))

/-- **`dataKeptK` for the recovered open** (`Qk` at the snapshot open: fixed before the renamed inode `i1` is known, so
`i1` and the image's data are bound). -/
def dataRecK (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J : Fs.Ino) (γo1 : GName) (j : w64) :
    IProp GF :=
  iprop(∃ (i1 : Fs.Ino) (Ds : backend.Data), dataKeptK c cl g γt (dataRecD d Ds) J i1 Ds γo1)

/-! ## The sketch's steps (n2os's sketch, #92 7560340064, over D8/D9's view) -/

/-- **The body's half of the view, at its phase** (every arm holds one, D9): lent out with a continuation that takes it
back. -/
theorem dataBody_view (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) (ph : DataPh) :
    dataBodyAt c cl g d ph ⊢
      ∃ v : DataView, ⌜v.1 = ph⌝ ∗ dataView g v ∗ (dataView g v -∗ dataBodyAt c cl g d ph) := by
  cases ph with
  | first =>
    simp only [dataBodyAt]
    iintro ⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %w, %h, H1, H2, H3, H4, Hdb, H6, H7⟩
    icases dataDbFirstF_view w c g blank jd cd ms n Dd $$ Hdb with ⟨%J, %i0, Hv, Hdb⟩
    iexists (DataPh.first, J, i0)
    iframe Hv
    isplitr; · ipureintro; rfl
    iintro Hv
    iexists blank, jd, cd, ms, n, Dd, b, w
    isplitr; · ipureintro; exact h
    iframe H1 H2 H3 H4 H6 H7
    iapply Hdb; iexact Hv
  | opened =>
    simp only [dataBodyAt]
    iintro ⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, %b, %x, %h, H1, H2, H3, Hdb, H5, H6, H6l⟩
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
      iframe H1 H2 H3 H5 H6 H6l
      simp only [dataDbOpened]
      isplitr; · ipureintro; exact hp
      iexists γo
      iframe Hpin Ht Hl1 Hl2 Hk
      iexists J; iexact Hv
  | moved =>
    simp only [dataBodyAt]
    iintro ⟨%blank, %jd, %cd, %ms, %n, %Dd, %J, %i0, %Dl, %Dc, %b, %x, %h, H1, H2, H3, H4, Hdn, H6, H7, H8, H9, H10⟩
    iunfold dataDbNameV at Hdn
    icases Hdn with ⟨Hdn, Hv⟩
    iexists (DataPh.moved, J, i0)
    iframe Hv
    isplitr; · ipureintro; rfl
    iintro Hv
    iexists blank, jd, cd, ms, n, Dd, J, i0, Dl, Dc, b, x
    isplitr; · ipureintro; exact h
    iframe H1 H2 H3 H4 H6 H7 H8 H9 H10
    iunfold dataDbNameV
    iframe Hdn Hv
  | run o =>
    simp only [dataBodyAt]
    iintro ⟨%jd, %J, %i0, %Dl, %Dc, %x, %no, %h, H1, H2, H3, Hdn, H5, H6, H7, H8⟩
    iunfold dataDbNameV at Hdn
    icases Hdn with ⟨Hdn, Hv⟩
    iexists (DataPh.run o, J, i0)
    iframe Hv
    isplitr; · ipureintro; rfl
    iintro Hv
    iexists jd, J, i0, Dl, Dc, x, no
    isplitr; · ipureintro; exact h
    iframe H1 H2 H3 H5 H6 H7 H8
    iunfold dataDbNameV
    iframe Hdn Hv
  | ropen γo nn =>
    simp only [dataBodyAt]
    iintro ⟨%jd, %J, %i0, %Dl, %Dc, %x, %h, H1, H2, H3, Hdn, H5, H6, H7, H8⟩
    iunfold dataDbNameV at Hdn
    icases Hdn with ⟨Hdn, Hv⟩
    iexists (DataPh.ropen γo nn, J, i0)
    iframe Hv
    isplitr; · ipureintro; rfl
    iintro Hv
    iexists jd, J, i0, Dl, Dc, x
    isplitr; · ipureintro; exact h
    iframe H1 H2 H3 H5 H6 H7 H8
    iunfold dataDbNameV
    iframe Hdn Hv
  | ren j =>
    simp only [dataBodyAt]
    iintro ⟨%jd, %J, %i0, %is, %Ka, %Kb, %Dn, %Ds, %x, %xr, %er, %h, H1, H2, H3, Hdn, H5, H6, H7, H8, H9⟩
    iunfold dataRenNameV at Hdn
    icases Hdn with ⟨Hdn, Hv⟩
    iexists (DataPh.ren j, J, is)
    iframe Hv
    isplitr; · ipureintro; rfl
    iintro Hv
    iexists jd, J, i0, is, Ka, Kb, Dn, Ds, x, xr, er
    isplitr; · ipureintro; exact h
    iframe H1 H2 H3 H5 H6 H7 H8 H9
    iunfold dataRenNameV
    iframe Hdn Hv
  | live j dur m =>
    cases dur
    · simp only [dataBodyAt]
      iintro ⟨%jd, %J, %i0, %is, %Dl, %Dc, %Ds, %x, %xs, %xr, %er, %nn, %h, H1, H2, H3, Hdn, H5, H6, H7, H8, H9,
        H10, H11, H12⟩
      iunfold dataLiveNameV at Hdn
      icases Hdn with ⟨Hdn, Hv⟩
      iexists (DataPh.live j false m, J, is)
      iframe Hv
      isplitr; · ipureintro; rfl
      iintro Hv
      iexists jd, J, i0, is, Dl, Dc, Ds, x, xs, xr, er, nn
      isplitr; · ipureintro; exact h
      iframe H1 H2 H3 H5 H6 H7 H8 H9 H10 H11 H12
      iunfold dataLiveNameV
      iframe Hdn Hv
    · simp only [dataBodyAt]
      iintro ⟨%jd, %J, %is, %Ds, %x, %h, H1, H2, H3, Hdn, H5, H6, H7, H8, H9⟩
      iunfold dataDbNameV at Hdn
      icases Hdn with ⟨Hdn, Hv⟩
      iexists (DataPh.live j true m, J, is)
      iframe Hv
      isplitr; · ipureintro; rfl
      iintro Hv
      iexists jd, J, is, Ds, x
      isplitr; · ipureintro; exact h
      iframe H1 H2 H3 H5 H6 H7 H8 H9
      iunfold dataDbNameV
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

/-- **`dataOpenDone_step` at the body** (`ropen γo` → run true): the open's commit invariant pinned at `(γo, i0)` and a
credit replace the record's pin (dropped, superseded); (D9b) the token `γo` is the body's own, the record's
(`dataBkROpen g g.o i0 γo`), now the commit invariant's; the body's view lent and taken back at `(.run true, J, i0)` once it
is known to be `(.ropen γo g.o, J, i0)`. -/
theorem dataBody_ropen_run (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) (J i0 : Ino) (γo : GName) :
    dataBodyAt c cl g d (.ropen γo g.o) ∗ iprop(dataPinK g.γpk (γo, i0, g.o) ∗ £ 1) ⊢
      ∃ v0 : DataView, dataView g v0 ∗ (⌜v0 = (DataPh.ropen γo g.o, J, i0)⌝ -∗ dataView g (DataPh.run true, J, i0) -∗
        dataBodyAt c cl g d (DataPh.run true, J, i0).1 ∗ dataCurOwn g g.o) := by
  simp only [dataBodyAt]
  iintro ⟨⟨%jd, %J', %i1, %Dl, %Dc, %x, %htie, Hborn, Hx, Hsp, Hdn, Hbk, Hγ, Hsn, Hlv⟩, #Hpin, Hlc⟩
  iunfold dataDbNameV at Hdn
  icases Hdn with ⟨Hdn, Hv⟩
  iunfold dataBkROpen at Hbk
  icases Hbk with ⟨%D0, -, Ht, -, -⟩
  iexists (DataPh.ropen γo g.o, J', i1)
  iframe Hv
  iintro %he Hv
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, rfl⟩ := he
  -- (P15 (b) (C)) the whole `γco` at the open split: code's half `dataCurOwn g g.o`
  icases Hlv with ⟨Hlv, Hco⟩
  icases (ghostVar_split_half g.γco (1 : Qp) g.o).1 $$ Hco with ⟨Hc1, Hc2⟩
  isplitr [Hc2]; rotate_left; · iunfold dataCurOwn; iexact Hc2
  ihave Hc1 : iprop(dataCoRun g true g.o) $$ [Hc1]
  · iunfold dataCoRun; iframe Hc1; ileft; ipureintro; rfl
  iexists jd, J', i1, Dl, Dc, x, g.o
  isplitr; · ipureintro; exact ⟨htie.1, htie.2.1, fun _ => htie.2.2.1, fun _ => htie.2.2.2.1, htie.2.2.2.2⟩
  iframe Hborn Hx Hsp Hγ Hsn Hlv Hc1
  isplitl [Hdn Hv]
  · iunfold dataDbNameV; iframe Hdn Hv
  simp only [dataBkRun, ↓reduceIte]
  iunfold dataBkOpen
  iexists γo
  iframe Hpin Ht Hlc


/-! ## The laws -/

/-- **`dataKBStep.law`**: the payload's step and sync laws over `dataKB`, from the client's over `cl.KBc`. (D10,
H7-D10e 2026-12-09, ledger "D10") A theorem, `dataKBStep_holds`: `dataKB` holds `γdb` whole (the body none while an
open is current), and its tie to the open's constants (`dataKBTie`) is re-proved at the new pair from the client's
order `cl.KBord`. Was a gap (D9) while the body held half of `γdb`. -/
abbrev dataKBStep.law (o : DataO) (cl : DataCl GF) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) : Prop :=
  kbStepI (GF := GF) cl.KBc IC ∗ kbSyncI cl.KBc Out ⊢
    kbStepI (dataKB o cl) (dataICw o IC) ∗ kbSyncI (dataKB o cl) (dataOutw o Out)

open Classical in
/-- (D10) **`dataKBStep.law` holds**: the client's step gives `cl.KBc` at the new pair, `γdb` follows it, and the tie's
floor and liveness carry over to the new pair through `cl.KBord` (the new pair's left is one of the old pair).
(liveinst T3, 2026-12-10) A retired payload stays retired; a retired certificate (`dataICw`'s left arm) retires the
payload, dropping the client's `KBc` and the tie: the commits of an open whose file a live install unnamed need no
image. A retired payload's sync outputs the retired witness (`dataOutw`'s left arm). -/
theorem dataKBStep_holds (o : DataO) (cl : DataCl GF) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) : dataKBStep.law o cl IC Out := by
  iintro ⟨#Hs, #Hy⟩
  isplitl []
  · iunfold kbStepI at Hs
    iunfold kbStepI
    iintro !> %Dl %Dn %S HK #Hic
    iunfold dataKB at HK
    icases HK with ⟨Hg, HK⟩
    imod ghostVar_update ((if S = Dn then Dl else Dn), S) o.γdb (Dl, Dn) $$ Hg with Hg
    icases HK with (#Hr | ⟨HK, HT⟩)
    · imodintro
      iunfold dataKB
      iframe Hg
      ileft; iexact Hr
    iunfold dataICw at Hic
    icases Hic with (#Hr | #Hic)
    · imodintro
      iunfold dataKB
      iframe Hg
      ileft; iexact Hr
    iunfold dataKBTie at HT
    icases HT with ⟨%w, Hw, %hw⟩
    imod Hs $$ %Dl %Dn %S HK Hic with HK
    icases dataCl_KBord cl _ _ $$ HK with ⟨%ho, HK⟩
    imodintro
    iunfold dataKB
    iframe Hg
    iright
    iframe HK
    iunfold dataKBTie
    iexists w
    isplitl [Hw]; · iexact Hw
    ipureintro
    obtain ⟨h1, h2, h3⟩ := hw
    obtain ⟨o1, o2⟩ := ho
    by_cases hS : S = Dn
    · rw [if_pos hS] at o1 o2 ⊢
      rw [hS]
      exact ⟨h1, h2, h3⟩
    · rw [if_neg hS] at o1 o2 ⊢
      exact ⟨h2, Nat.le_trans h2 o1, fun h => ⟨(h3 h).2, o2 (h3 h).2⟩⟩
  · iunfold kbSyncI at Hy
    iunfold kbSyncI
    iintro !> %Dl %Dn HK
    iunfold dataKB at HK
    icases HK with ⟨Hg, HK⟩
    imod ghostVar_update (Dn, Dn) o.γdb (Dl, Dn) $$ Hg with Hg
    icases HK with (#Hr | ⟨HK, HT⟩)
    · imodintro
      isplitl [Hg]
      · iunfold dataKB
        iframe Hg
        ileft; iexact Hr
      · iunfold dataOutw
        imodintro
        ileft; iexact Hr
    iunfold dataKBTie at HT
    icases HT with ⟨%w, Hw, %hw⟩
    imod Hy $$ %Dl %Dn HK with ⟨HK, #Ho⟩
    imodintro
    isplitl [Hg HK Hw]
    · iunfold dataKB
      iframe Hg
      iright
      iframe HK
      iunfold dataKBTie
      iexists w
      isplitl [Hw]; · iexact Hw
      ipureintro
      exact ⟨hw.2.1, hw.2.1, fun h => ⟨(hw.2.2 h).2, (hw.2.2 h).2⟩⟩
    · iunfold dataOutw
      imodintro
      iright; iexact Ho

/-- (liveinst T3) **The client's certificate law lifts to the store's payload, at the retirable certificate**
(`kbIcLaw` at `cl.KBc` and `dataICw o IC` gives it at `dataKB o cl`): a retired payload certifies itself retired; a
current one by the client's law, `γdb` and the tie framed. The form a live install's server side discharges (its old
backend's commits after `SetBackend`, with `dataRetired o` in hand). -/
theorem kbIcLaw_dataKBw (γ : BNames) (P : BParams) (W Pk : IProp GF) (o : DataO) (cl : DataCl GF)
    (IC : backend.Data → backend.Data → IProp GF) :
    kbIcLaw (GF := GF) γ P W Pk cl.KBc (dataICw o IC) ⊢ kbIcLaw γ P W Pk (dataKB o cl) (dataICw o IC) := by
  iintro #Hl
  iunfold kbIcLaw at Hl
  iunfold kbIcLaw
  iintro !> %Dl %Dn %S %X HK Ho
  iunfold dataKB at HK
  icases HK with ⟨Hg, (#Hr | ⟨HK, HT⟩)⟩
  · imodintro
    iframe Ho
    isplitl [Hg]
    · iunfold dataKB
      iframe Hg
      ileft; iexact Hr
    · iunfold dataICw
      imodintro
      ileft; iexact Hr
  imod Hl $$ %Dl %Dn %S %X HK Ho with ⟨HK, Ho, #Hic⟩
  imodintro
  iframe Ho Hic
  iunfold dataKB
  iframe Hg
  iright
  iframe HK HT

/-- **The client's certificate law lifts to the store's payload** (`kbIcLaw` at `cl.KBc` gives it at `dataKB o cl`, at
the retirable certificate `dataICw o IC`: `γdb` and the tie `dataKBTie` are framed). -/
theorem kbIcLaw_dataKB (γ : BNames) (P : BParams) (W Pk : IProp GF) (o : DataO) (cl : DataCl GF)
    (IC : backend.Data → backend.Data → IProp GF) :
    kbIcLaw (GF := GF) γ P W Pk cl.KBc IC ⊢ kbIcLaw γ P W Pk (dataKB o cl) (dataICw o IC) := by
  iintro #Hl
  iapply kbIcLaw_dataKBw
  iunfold kbIcLaw at Hl
  iunfold kbIcLaw
  iintro !> %Dl %Dn %S %X HK Ho
  imod Hl $$ %Dl %Dn %S %X HK Ho with ⟨HK, Ho, #Hic⟩
  imodintro
  iframe HK Ho
  iunfold dataICw
  imodintro
  iright
  iexact Hic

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
  simp only [dataMd, dataMdO, BModeF.at, kbIcM]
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
    (Qu : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Pn : Fs.NamesH → IProp GF := fun _ => iprop(True)) :
    IProp GF :=
  onFs iprop(∀ (h : Fs.NamesH) (P : BParams) (W Pk : BNames → IProp GF),
    ⌜h.cur !! go!"db" = some (.file i0)⌝ -∗ Pn h -∗ Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) h -∗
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
  dataOpenUpdG (dataBkPath cfg) J i0 D (dataKB g.o cl) (dataICw g.o IC) (dataOutw g.o Out) gic gout γo (dataQu0 c cl g γt d J i0 D γo)

theorem threeQuarters_half' : Qp.threeQuarters = (1 : Qp).half + Qp.quarter :=
  Subtype.ext (by simp only [Qp.val_half, Qp.val_one, Qp.val_add, Qp.val_quarter, Qp.val_threeQuarters]; grind)

theorem dataN_sub_openMask (p : GoString) :
    (↑dataN : CoPset) ⊆ (((⊤ : CoPset) \ ↑(dbNs p)) \ ↑Fs.osN) \ ↑Fs.osShN := by
  have h0 : (↑dataN : CoPset) ## ↑(dbNs p) := by
    unfold dataN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h1 := dataN_osN
  have h2 := dataN_osShN
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h0 q ⟨hq, hn⟩⟩, fun hn => h1 q ⟨hq, hn⟩⟩,
    fun hn => h2 q ⟨hq, hn⟩⟩

theorem dataHN_sub_openMask (p : GoString) :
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
theorem dataOpen0G (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (g : DataG) (cl : DataCl GF)
    (J i0 : Fs.Ino) (D : backend.Data) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) (gic gout γo : GName) (dsn : GoString)
    (hnf : cfg.UnsafeNoFsync' = false) (hdst : dataBkPath cfg = child dsn go!"db")
    (A : IProp GF) (Qu Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (hQu : ∀ x : Option (Nat × Nat × Fs.Ino) × Fs.Ino, x.2 = i0 →
      Qu x ⊢ A ∗ onFs iprop(∃ hh : Fs.NamesH, Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) hh))
    (hQo : ∀ x : Option (Nat × Nat × Fs.Ino) × Fs.Ino, x.2 = i0 →
      A ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare i0 J) ⊢ Qo x) (Pn : Fs.NamesH → IProp GF) :
    onFs iprop(∃ (R : Fs.Roots) (d b : GoString) (dq : DFrac) (qc : Qp) (h : Fs.NamesH),
        ⌜dataBkPath cfg = child d b ∧ NameOk b ∧ h.cur !! b = some (.file i0) ∧ PathFits (dataBkPath cfg)⌝ ∗
        osInv ∗ osSharedInv R ∗ osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗
        osNames J (.only [b]) (DFrac.own srvRowShare) h ∗ □ Pn h) ∗
      kbStepI (dataKB g.o cl) (dataICw g.o IC) ∗ kbSyncI (dataKB g.o cl) (dataOutw g.o Out) ∗
      savedPredOwn gic DFrac.discard (fun p : backend.Data × backend.Data => dataICw g.o IC p.1 p.2) ∗
      savedPredOwn gout DFrac.discard (dataOutw g.o Out) ∗ dataOpenUpdG (dataBkPath cfg) J i0 D (dataKB g.o cl) (dataICw g.o IC) (dataOutw g.o Out) gic gout γo Qu Pn ⊢
    ∀ (P : BParams) (W Pk : BNames → IProp GF),
      newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D Qu Qo P W Pk (dataMd g cl IC Out gic gout γo) := by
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
  simp only [newFileM, dataMd, dataMdO, dataOpenUpdG, onFs_some hfs]
  icases Hn0 with ⟨%R, %dr, %b, %dq, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hc, Hn, #HPn⟩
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
  · iapply Hupd $$ %h %P %W %Pk %hi HPn Hn
  iintro %x %oc
  rcases oc with _ | ⟨y, s, i⟩
  · simp only [osCrOutO, crOut]
    iintro %hcr HQ Hout
    have hx : x.2 = i0 := by
      simp only [crIno] at hcr
      rw [hi] at hcr
      injection hcr with hcr
      injection hcr with hcr
      exact hcr.symm
    ihave HQ := hQu x hx $$ HQ
    isimp only [onFs_some hfs] at HQ
    icases HQ with ⟨HW, %h', Hq'⟩
    icases osNames_agree J (.only [go!"db"]) _ _ h' h $$ Hq' Hout with %hh
    subst hh
    ihave Hn := (hsplit h').2 $$ [Hq' Hout]
    · iframe Hq' Hout
    iapply hQo (none, x.2) hx
    iframe HW
    isimp only [nameAtFQJ, onFs_some hfs]
    iexists R, dr, go!"db", dfracHalf dq, qc.half, h'
    iframe Hinv Hsh Hp2 Hc2 Hn
    ipureintro; exact ⟨hpath, hb, hi, hfit⟩
  · simp only [osCrOutO, crOut]
    iintro - - ⟨%hc, -⟩
    exact absurd (hi.symm.trans hc.1) (Option.some_ne_none _)

theorem dataOpen0_of (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) (gic gout γo : GName) (dsn : GoString)
    (hnf : cfg.UnsafeNoFsync' = false) (hdst : dataBkPath cfg = child dsn go!"db") :
    onFs (nameAtFQJ (dataBkPath cfg) srvRowShare i0 J) ∗ kbStepI (dataKB g.o cl) (dataICw g.o IC) ∗ kbSyncI (dataKB g.o cl) (dataOutw g.o Out) ∗
      savedPredOwn gic DFrac.discard (fun p : backend.Data × backend.Data => dataICw g.o IC p.1 p.2) ∗
      savedPredOwn gout DFrac.discard (dataOutw g.o Out) ∗ dataOpenUpd cfg c cl g γt d J i0 D IC Out gic gout γo ⊢
    ∀ (P : BParams) (W Pk : BNames → IProp GF),
      newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D (dataQu0 c cl g γt d J i0 D γo)
        (fun x => iprop(⌜x.2 = i0⌝ ∗ dataQc0 cfg c cl g γt d J i0 D γo)) P W Pk (dataMd g cl IC Out gic gout γo) :=
  by
  iintro ⟨Hn, Hst, Hsy, Hsv, Hso, Hupd⟩
  iapply dataOpen0G cfg g cl J i0 D IC Out gic gout γo dsn hnf hdst (dataROpenWS c cl g γt d J i0 D γo g.o) _ _
    (fun _ _ => by unfold dataQu0; exact .rfl)
    (fun x hx => by
      unfold dataQc0
      iintro ⟨HW, Hn⟩
      iframe HW Hn
      ipureintro; exact hx) (fun _ => iprop(True))
  iframe Hst Hsy Hsv Hso
  isplitl [Hn]
  · rcases hfs : theFs GF with _ | cf
    · simp only [onFs_none hfs]; iexact Hn
    · simp only [onFs_some hfs, nameAtFQJ]
      icases Hn with ⟨%R, %dr, %b, %dq, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hc, Hn⟩
      iexists R, dr, b, dq, qc, h
      iframe Hinv Hsh Hp Hc Hn
      isplitr
      · ipureintro; exact hp
      imodintro; itrivial
  iunfold dataOpenUpd at Hupd
  iexact Hupd

/-- **The rep glue of the first open** (D7, D8): the store, the abstract state's half, the birth, the open's token and
credits give the store's update `dataOpenUpd`: opened at `notCrashed`, the body at `run false` at `d` (D8: known to be
there) joins its half of the claim (D7) with code's quarter, lends the closed file (`dataBkClosed`'s `fileHoldsMDurS`
as `openFileC`'s settled arm) and the payload `dataKB g cl D D`; the abort closes it unchanged, the commit at `ropen`
with the record's pin registered (`dataReg_add` on `g.γpr`, a credit) and its token and two credits. -/
theorem dataOpenGlueG (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) (gic gout γo : GName) (hdb : d.db = some D)
    (hfs : ∃ cf, theFs GF = some cf) (Qu : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (hQu : ∀ x : Option (Nat × Nat × Fs.Ino) × Fs.Ino, x.2 = i0 → dataQu0 c cl g γt d J i0 D γo x ⊢ Qu x)
    (Pn : Fs.NamesH → IProp GF) :
    isDataStore c cl g γt ∗ ghostVar g.γa (1 : Qp).half d ∗ dataBorn c.γf ∗ dataView g (.run false, J, i0) ∗
      token γo ∗ £ 3 ∗ dataUkIn cfg cl g D ⊢
      dataOpenUpdG (dataBkPath cfg) J i0 D (dataKB g.o cl) (dataICw g.o IC) (dataOutw g.o Out) gic gout γo Qu Pn := by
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
  simp only [dataOpenUpdG, onFs_eq]
  iintro ⟨Hs, Ha, Hb, Hvw, Ht, Hlc, Huk⟩ %h %P %W %Pk %hi - Hq
  iapply Fs.osAUnc_coiter _ _ _ iprop(isDataStore c cl g γt ∗ ghostVar g.γa (1 : Qp).half d ∗ dataBorn c.γf ∗
      dataView g (.run false, J, i0) ∗ token γo ∗ £ 3 ∗ dataUkIn cfg cl g D ∗
      Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) h) _ $$ [] [$Hs $Ha $Hb $Hvw $Ht $Hlc $Huk $Hq]
  iintro !> ⟨#Hs, Ha, #Hb, Hvw, Ht, Hlc, Huk, Hq⟩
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
  icases Hbody with ⟨%jd, %J', %i1, %Dl, %Dc, %x, %no, %htie, #Hborn, Hx, Hsp, Hdn, Hbk, Hγ, Hsn, Hlv⟩
  iunfold dataDbNameV at Hdn
  icases Hdn with ⟨Hdn, Hv⟩
  icases dataView_agree g _ _ $$ Hvw Hv with %hv2
  simp only [Prod.mk.injEq] at hv2
  obtain ⟨-, rfl, rfl⟩ := hv2
  isimp only [dataBkRun, Bool.false_eq_true, ↓reduceIte] at Hbk
  icases Hbk with ⟨%hDc, Hcl⟩
  obtain ⟨hDc, rfl⟩ := hDc
  subst hDc
  iunfold dataBkClosed at Hcl
  icases Hcl with ⟨Hf, HK⟩
  have hlive : dbLive Dc := htie.2.2.2.2.1
  have hDl : Dc = D := by
    have h1 := htie.1.1
    rw [hdb] at h1
    exact (Option.some.inj h1).symm
  subst hDl
  -- (#92 D28 (1) C5) the closed payload keyed: the boot's unkeyed payload by code's one-shot, which leaves the shot
  imod dataBkClosed_key g g.o cl _ _ $$ [HK Huk] with ⟨HK, #Hsh⟩
  · iframe HK Huk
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
    imod Hclose $$ [Hw Hx Hsp Hn2 Hv Hf HK Hγ Hsn Hlv] with -
    · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists (DataPh.run false)
      isimp only [dataBodyAt]
      iexists jd, J, i0, Dc, Dc, x, g.o
      isplitr; · ipureintro; exact htie
      iframe Hborn Hx Hsp Hγ Hsn Hlv
      isplitl [Hn2 Hv]
      · iunfold dataDbNameV; iunfold dataDbName
        iframe Hv
        isplitr; · ipureintro; exact hfs'
        iexists h'; iframe Hn2 Hcrn
      isimp only [dataBkRun, Bool.false_eq_true, ↓reduceIte]
      isplitr; · ipureintro; simp
      iunfold dataBkClosed
      iframe Hf
      ileft
      iframe HK Hsh
    imodintro
    try dsimp only
    iframe Ha Hvw Ht Hlc Hq Hb
    iunfold isDataStore
    iframe Hinv HH
    iright
    iexact Hsh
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
      imod dataReg_add g.γpr (recHandle c cl g) (i0, Dc, γo, g.o) $$ [Hpr] with ⟨Hpr, #Hpin⟩
      · iframe Hpr
        iunfold recHandle
        iexists dataKB g.o cl, dataICw g.o IC, dataOutw g.o Out, gic, gout, P, W, Pk
        isplitr; · ipureintro; exact rfl
        iexact Hrec
      imod Hclose2 $$ [Hps Hpr Hpk] with -
      · inext; iunfold dataHB; iframe Hps Hpr Hpk
      imod dataView_update g _ _ (DataPh.ropen γo g.o, J, i0) $$ Hvw Hv with ⟨Hvw, Hv⟩
      icases (h34 h').1 $$ Hn with ⟨Hn2, Hq⟩
      -- (P15 (b) (C)) `run false`'s two halves of `γco` joined: `ropen` holds it whole at the open
      icases Hlv with ⟨Hlv, Hco⟩
      iunfold dataCoRun at Hco
      icases Hco with ⟨Hc1, (%hf | Hc2)⟩
      · cases hf
      imod Hclose $$ [Hw Hx Hsp Hn2 Hv Ht Hl2 Hl3 Hγ Hsn Hlv Hc1 Hc2] with -
      · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists (DataPh.ropen γo g.o)
        isimp only [dataBodyAt]
        iexists jd, J, i0, Dc, Dc, x
        isplitr; · ipureintro; exact ⟨htie.1, htie.2.1, htie.2.2.1 trivial, htie.2.2.2.1 trivial, htie.2.2.2.2⟩
        ihave Hco := (ghostVar_split_half g.γco (1 : Qp) g.o).2 $$ [Hc1 Hc2]
        · iframe Hc1 Hc2
        iframe Hborn Hx Hsp Hγ Hsn Hlv Hco
        isplitl [Hn2 Hv]
        · iunfold dataDbNameV; iunfold dataDbName
          iframe Hv
          isplitr; · ipureintro; exact hfs'
          iexists h'; iframe Hn2 Hcrn
        iunfold dataBkROpen
        iexists Dc
        iframe Hpin Ht Hl2 Hl3
      imodintro
      iapply hQu (none, i0) rfl
      iunfold dataQu0
      isimp only [onFs_eq]
      isplitl [Ha Hvw]
      · iunfold dataROpenWS
        iunfold dataROpenW
        iunfold isDataStore
        iframe Hinv HH Hb Hsh Ha Hvw Hpin
        ipureintro
        rcases htie.1.2 with ⟨hp, -⟩ | hp
        · exact Or.inl hp
        · exact Or.inr (hp.trans htie.1.1.symm)
      iexists h'
      iexact Hq
    · simp only [crOut]
      iintro ⟨-, -, %hc, -⟩
      exact absurd (hi.symm.trans hc.1) (Option.some_ne_none _)

/-- `dataOpenGlueG` at the first open's output `dataQu0`. -/
theorem dataOpenGlue (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) (gic gout γo : GName) (hdb : d.db = some D)
    (hfs : ∃ cf, theFs GF = some cf) :
    isDataStore c cl g γt ∗ ghostVar g.γa (1 : Qp).half d ∗ dataBorn c.γf ∗ dataView g (.run false, J, i0) ∗
      token γo ∗ £ 3 ∗ dataUkIn cfg cl g D ⊢
      dataOpenUpd cfg c cl g γt d J i0 D IC Out gic gout γo :=
  dataOpenGlueG cfg c cl g γt d J i0 D IC Out gic gout γo hdb hfs _ (fun _ _ => .rfl) _

/-- **The first open's file input from the store** (law (L1); `specRestartAtM`'s `Fx -∗ ∀ P W Pk, newFileM … md0`;
`crashK.srvOpen0Lent`'s analogue): `dataOpen0_of` over the glue `dataOpenGlue`. -/
theorem dataOpen0 (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) (gic gout γo : GName) (dsn : GoString)
    (hnf : cfg.UnsafeNoFsync' = false) (hdst : dataBkPath cfg = child dsn go!"db") (hdb : d.db = some D) :
    dataFx cfg c cl g γt d J i0 IC Out gic gout γo ∗ dataUkIn cfg cl g D ⊢
      ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D (dataQu0 c cl g γt d J i0 D γo)
          (fun x => iprop(⌜x.2 = i0⌝ ∗ dataQc0 cfg c cl g γt d J i0 D γo)) P W Pk
          (dataMd g cl IC Out gic gout γo) := by
  iintro ⟨Hfx, Huk⟩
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
  ihave Hupd := dataOpenGlue cfg c cl g γt d J i0 D IC Out gic gout γo hdb ⟨cf, hfs⟩ $$ [Hs Ha Hb Hvw Ht Hlc Huk]
  · iframe Hs Ha Hb Hvw Ht Hlc Huk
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

/-! ## The recovery (`ropen → ren j → run false → ropen`) -/

private theorem dataN_sub_osAuMask : (↑dataN : CoPset) ⊆ Fs.osAuMask := by
  have h1 := dataN_osN
  have h2 := dataN_osShN
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨CoPset.mem_full, fun hn => h1 q ⟨hq, hn⟩⟩, fun hn => h2 q ⟨hq, hn⟩⟩

private theorem cmtN_sub_auData : (↑cmtN : CoPset) ⊆ Fs.osAuMask \ ↑dataN := by
  have h1 : (↑Fs.osN : CoPset) ## ↑cmtN := by
    unfold Fs.osN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h2 : (↑Fs.osShN : CoPset) ## ↑cmtN := by
    unfold Fs.osShN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h3 := dataN_cmtN
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨CoPset.mem_full, fun hn => h1 q ⟨hn, hq⟩⟩, fun hn => h2 q ⟨hn, hq⟩⟩, fun hn => h3 q ⟨hn, hq⟩⟩

private theorem fsNoErrOf {cf : FsCtx GF} (_hcf : theFs GF = some cf) : FsNoErrAll := by
  have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
    cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
  have h1 := cf.ne
  rw [hS] at h1
  exact h1

theorem dataRecD_eq {d : DataAbs} {Ds : backend.Data} :
    dataRecD d Ds = { d with db := some Ds, pend := none } := rfl

open Classical in
/-- (D10 R1, H7-D10e 2026-12-09, form B) **A payload's move to a renamed image `Ds`**, over a payload `KBc` with index
reader `idx`: a payload at any pair `(Dl, Dn)` whose committed data's index is at most `Ds`'s moves to the pair naming
`Ds` and one of the old two (`kbStepI`'s shape, with the index bound in place of a commit's certificate). Persistent. -/
def kbRenB (KBc : backend.Data → backend.Data → IProp GF) (idx : backend.Data → Nat) (Ds : backend.Data) : IProp GF :=
  iprop(□ ∀ (Dl Dn : backend.Data), ⌜idx Dn ≤ idx Ds⌝ -∗ KBc Dl Dn ==∗ KBc (if Ds = Dn then Dl else Dn) Ds)

instance kbRenB_persistent (KBc : backend.Data → backend.Data → IProp GF) (idx : backend.Data → Nat)
    (Ds : backend.Data) : Persistent (kbRenB KBc idx Ds) := by
  unfold kbRenB; infer_instance

/-- **The image's move of the client's payload** (the client's, as `crashK`'s `srvKBWF_move` from the image's
certificate): (D10 R1, H7-D10e 2026-12-09, form B; was the fixed move `KBc D D ==∗ KBc D Ds` at the open's data `D`) the
payload at whatever pair the stale open's commits left, synced to `(Dn, Dn)` at the rename (`dataRen_step`), becomes the
payload of the rename in flight, `(Dn, Ds)` (`dataBodyAt`'s `ren j` arm holds `KBc Ka Kb` with both data among `Ka`,
`Kb`), for `idx Dn ≤ idx Ds`. Persistent; the client builds it from the image's certificate of `Ds` (witness at the
member's payload: `srvKB_kbRenB`, `DataClWitness.lean`). -/
def dataKBRen (cl : DataCl GF) (Ds : backend.Data) : IProp GF := kbRenB cl.KBc cl.idx Ds

instance dataKBRen_persistent (cl : DataCl GF) (Ds : backend.Data) : Persistent (dataKBRen (GF := GF) cl Ds) := by
  unfold dataKBRen; infer_instance

/-- (D10 R1) **The resync law of a commit invariant** (`cmtInvKc`'s second conjunct). -/
theorem cmtInvKc_sync (γB : BNames) (P0 : BParams) (W0 Pk0 : IProp GF) (i0 : Fs.Ino)
    (KB IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γo : GName) :
    cmtInvKc γB P0 W0 Pk0 i0 KB IC Out gic gout γo ⊢ kbSyncI KB Out := by
  unfold cmtInvKc
  iintro ⟨-, #Hs, -⟩
  iexact Hs

/-- **(D9b) The open's token at the client's view.** The client's view `(.ropen γo, J, i0)` names the body's record
token (D9b, n2os: `DataPh.ropen γo`, `dataBkROpen g g.o i0 γo`): the token is the projection of `dataBkROpen g g.o i0 γo`. -/
theorem dataBkROpen_tok (g : DataG) (J i0 : Fs.Ino) (D : backend.Data) (γo : GName) :
    dataView g (.ropen γo g.o, J, i0) ∗ dataPinK g.γpr (i0, D, γo, g.o) ∗ dataBkROpen g g.o i0 γo ⊢
      dataView g (.ropen γo g.o, J, i0) ∗ token γo ∗ (token γo -∗ dataBkROpen g g.o i0 γo) := by
  iintro ⟨Hv, -, Hbk⟩
  iunfold dataBkROpen at Hbk
  icases Hbk with ⟨%D', #Hp, Ht, Hl1, Hl2⟩
  iframe Hv Ht
  iintro Ht
  iunfold dataBkROpen
  iexists D'
  iframe Hp Ht Hl1 Hl2

/-- **A step before an `osAUnc`'s first opening**: an update at the opening's mask, with `notCrashed`, run at the first
opening (then the update itself). -/
theorem osAUnc_preStep {A : Type} (α : IProp GF) (β Q : A → IProp GF) (M : CoPset) (Y : IProp GF) :
    ⊢ (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        |={M}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Y) -∗
      (Y -∗ Fs.osAUnc (L := hG.goose_localGS) α β Q M) -∗ Fs.osAUnc (L := hG.goose_localGS) α β Q M := by
  iintro Hpre Hk
  iapply Fs.osAUnc_coiter α β Q iprop(((notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        |={M}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Y) ∗
      (Y -∗ Fs.osAUnc (L := hG.goose_localGS) α β Q M)) ∨ Fs.osAUnc (L := hG.goose_localGS) α β Q M) M
    $$ [] [Hpre Hk]
  rotate_left
  · ileft; iframe Hpre Hk
  iintro !> HP
  unfold Fs.osAUncPre
  iintro Hnc
  icases HP with (⟨Hpre, Hk⟩ | Hau)
  · imod Hpre $$ Hnc with ⟨Hnc, HY⟩
    ihave Hau := Hk $$ HY
    ihave Hacc := Fs.osAUnc_unfold α β Q M $$ Hau
    unfold Fs.osAUncPre
    imod Hacc $$ Hnc with ⟨Hα, Hnc, Hcl⟩
    imodintro
    iframe Hα Hnc
    isplit
    · iintro Hα
      icases Hcl with ⟨Hab, -⟩
      imod Hab $$ Hα with Hau
      imodintro
      iright; iexact Hau
    · icases Hcl with ⟨-, Hco⟩
      iexact Hco
  · ihave Hacc := Fs.osAUnc_unfold α β Q M $$ Hau
    unfold Fs.osAUncPre
    imod Hacc $$ Hnc with ⟨Hα, Hnc, Hcl⟩
    imodintro
    iframe Hα Hnc
    isplit
    · iintro Hα
      icases Hcl with ⟨Hab, -⟩
      imod Hab $$ Hα with Hau
      imodintro
      iright; iexact Hau
    · icases Hcl with ⟨-, Hco⟩
      iexact Hco

/-- (Option U) **A resource framed into an `osAUnc`'s result** (`WalFs.osAUnc_frameW` at the data store's
`Fs.osAUnc`, any mask). -/
theorem osAUnc_frameD {A : Type} (α : IProp GF) (β Q Q' : A → IProp GF) (M : CoPset) (Fr : IProp GF) :
    ⊢ □ (∀ o, Q o ∗ Fr -∗ Q' o) -∗ Fr -∗ Fs.osAUnc (L := hG.goose_localGS) α β Q M -∗
      Fs.osAUnc (L := hG.goose_localGS) α β Q' M := by
  iintro #HQ HF Hau
  ihave HP : iprop(Fr ∗ Fs.osAUnc (L := hG.goose_localGS) α β Q M) $$ [HF Hau]
  · isplitl [HF]
    · iexact HF
    · iexact Hau
  iapply Fs.osAUnc_coiter α β Q' iprop(Fr ∗ Fs.osAUnc (L := hG.goose_localGS) α β Q M) M $$ [] HP
  iintro !> ⟨HF, Hau⟩
  ihave Hp := Fs.osAUnc_unfold α β Q M $$ Hau
  unfold Fs.osAUncPre
  iintro Hnc
  imod Hp $$ Hnc with ⟨Hα, Hnc, Hcl⟩
  imodintro
  iframe Hα Hnc
  isplit
  · icases Hcl with ⟨Hcl, -⟩
    iintro Hα
    imod Hcl $$ Hα with Hau
    imodintro
    isplitl [HF]
    · iexact HF
    · iexact Hau
  · icases Hcl with ⟨-, Hcl⟩
    iintro %o Hb
    imod Hcl $$ %o Hb with HQo
    imodintro
    iapply HQ $$ [HQo HF]
    isplitl [HQo]
    · iexact HQo
    · iexact HF

/-- **The rename's commit undone, the name durable** (`ren j → run false`, the sketch's step 3's end): once the rename is
durable (code's promise `durNamed is` on `db`'s history, `OpenSnapshotBackend`'s `fileAtID`), the store at `ren j` moves
to `run false` at the recovered state `dataRecD d Ds` over the renamed file `is` at `Ds`: the body's half of the claim
takes code's promise (the same history: code's share agrees), the old file is dropped, the payload read at `Ds`
(`cl.KBat`) and `γdb` whole at `(Ds, Ds)` in `dataBkClosed`'s payload, the open's constants `γdt` at `(x, Ds)` split
between the body and the payload's tie (D10). -/
theorem dataRen_done (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (Dq : backend.Data)
    (J is : Fs.Ino) (b j : w64)
    (Ds : backend.Data) (q : Qp) (h : Fs.NamesH) (E : CoPset) (hE : (↑dataN : CoPset) ⊆ E) :
    ⊢ isDataStore c cl g γt -∗ dataUkShot g -∗ dataRevIn g cl b j Ds -∗
      ghostVar g.γa (1 : Qp).half (dataRenPend { d with db := some Dq } Ds) -∗ dataView g (.ren j, J, is) -∗
      Fs.osNames J (.only [go!"db"]) (DFrac.own q) h -∗ nameCrash h J go!"db" (durNamed is) -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ={E}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ghostVar g.γa (1 : Qp).half (dataRecD d Ds) ∗
        dataView g (.run false, J, is) ∗ Fs.osNames J (.only [go!"db"]) (DFrac.own q) h ∗ dataRevOut g b j := by
  iintro #Hs #Hsh Hri Ha Hv Hq #Hcr Hnc
  iunfold isDataStore at Hs
  icases Hs with ⟨#Hinv, #HH⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcrd, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcrd
  iunfold dataRep at Hrep
  icases Hrep with ⟨%d', Hw, %ph, Hbody⟩
  icases ghostVar_agree g.γa _ _ _ _ $$ Ha Hw with %hd
  subst hd
  icases dataBody_view c cl g _ ph $$ Hbody with ⟨%bv, %hph, Hbv, Hbk⟩
  icases dataView_agree g _ bv $$ Hv Hbv with %hv
  subst hv
  ihave Hbody := Hbk $$ Hbv
  simp only at hph
  subst hph
  isimp only [dataBodyAt] at Hbody
  icases Hbody with ⟨%jd, %J', %i0, %is', %Ka, %Kb, %Dn, %Ds', %x, %xr, %er, %hren, #Hborn, Hx, Hsp, Hrn, Hf0, Hfs, HK, Hsn, Hdb⟩
  iunfold dataRenNameV at Hrn
  icases Hrn with ⟨Hrn, Hv2⟩
  icases dataView_agree g _ _ $$ Hv Hv2 with %hv2
  simp only [Prod.mk.injEq] at hv2
  obtain ⟨-, rfl, rfl⟩ := hv2
  obtain ⟨hdn, hps, hR, hx1, hx2, -, hka, hl1, hl2⟩ := hren
  have hDs : Ds' = Ds := by
    simp only [dataRenPend] at hps
    exact (Option.some.inj hps).symm
  subst hDs
  iunfold dataRenName at Hrn
  icases Hrn with ⟨%hfs', %h0, Hn0, -⟩
  icases Fs.osNames_agree J (.only [go!"db"]) _ _ h0 h $$ Hn0 Hq with %hh
  subst hh
  imod ghostVar_update_halves (dataRecD d Ds') g.γa _ _ $$ Ha Hw with ⟨Ha, Hw⟩
  imod dataView_update g _ _ (DataPh.run false, J, is) $$ Hv Hv2 with ⟨Hv, Hv2⟩
  icases Hdb with ⟨⟨Hdb, %w, Hdt, Hlv⟩, Hco⟩
  -- (P15 (b) (C)) `run false`'s `γco` at the open, from the body's whole
  imod dataCoRun_false g g.o $$ Hco with Hco
  imod ghostVar_update (Ds', Ds') g.γdb (Ka, Kb) $$ Hdb with Hdb
  -- (Option U) the recovery's rename (`j = b`) keeps the floor; the revival's frees the take token with its ticket
  ihave Hro : iprop(|==> ((∃ x' : Nat, ⌜x' ≤ cl.idx Ds'⌝ ∗ dataFloorT c cl g x' noRec) ∗ dataRevOut g b j)) $$ [Hx Hri]
  · iunfold dataRevIn at Hri
    icases Hri with (%hb | ⟨⟨%x0, %Js, %Dj, Hk⟩, %hjD⟩)
    · imod dataFloorT_doneL c cl g x j is Ds' xr er hx2 $$ Hx with Hx
      imodintro
      iframe Hx
      iunfold dataRevOut; ileft; ipureintro; exact hb
    · imod dataFloorT_doneR c cl g x _ Ds' x0 j Js Dj hx2 hjD $$ [Hx Hk] with ⟨%x', %hx', Hx, Hf⟩
      · iframe Hx Hk
      imodintro
      isplitl [Hx]
      · iexists x'; iframe Hx; ipureintro; exact hx'
      iunfold dataRevOut; iright; iexists x'; iexact Hf
  imod Hro with ⟨⟨%x', %hx', Hx⟩, Hro⟩
  imod ghostVar_update (x', Ds') g.γdt w $$ Hdt with Hdt
  icases (ghostVar_split_half g.γdt (1 : Qp) (x', Ds')).1 $$ Hdt with ⟨Hd1, Hd2⟩
  ihave HK := cl.KBat Ka Kb Ds' hka $$ HK
  ihave HK := dataKB_intro g.o cl x' Ds' hx' $$ [Hdb HK Hd2]
  · iframe Hdb HK Hd2
  ihave Hfs := bbolt.fileHoldsMDurC_S $$ Hfs
  imod Hclose $$ [Hw Hx Hsp Hn0 Hv2 Hfs HK Hd1 Hsn Hlv Hco] with -
  · inext; ileft; iunfold dataRep; iexists (dataRecD d Ds'); iframe Hw; iexists (DataPh.run false)
    isimp only [dataBodyAt]
    iexists jd, J, is, Ds', Ds', x', g.o
    isplitr
    · ipureintro
      refine ⟨⟨?_, Or.inl ⟨?_, rfl⟩⟩, hR, fun _ => hx', fun _ => hx', hl2, hl2⟩ <;> simp [dataRecD_eq]
    iframe Hborn Hx Hsp
    isplitl [Hn0 Hv2]
    · iunfold dataDbNameV; iunfold dataDbName
      iframe Hv2
      isplitr; · ipureintro; exact hfs'
      iexists h0; iframe Hn0 Hcr
    isplitl [Hfs HK]
    · isimp only [dataBkRun, Bool.false_eq_true, ↓reduceIte]
      isplitr; · ipureintro; simp
      iunfold dataBkClosed
      iframe Hfs
      ileft
      iframe HK Hsh
    iframe Hd1 Hlv Hco
    iexact Hsn
  imodintro
  iframe Hnc Ha Hv Hq Hro

/-- **The recovery's rename, over the store** (n2os's `dataRen_step`, `ropen → ren j`; `crashK.srvRenStepLent`'s
analogue): the `renStep` code passes `OpenSnapshotBackend` at the rename of `<j>.snap.db` onto `db`, with the body's half
of `db`'s claim (`s2 := some srvRowShare`). Its opening opens the store at `ropen` (the client's view and abstract state
agreed), joins the body's half with code's lent fraction, and takes the stale first open's file and payload out of its
stopped commit invariant (`cmtKc_take`, with `Close`'s witness and the body's record token, D9b's `dataBkROpen_tok`).
An abort (or a commit with no effect) puts them back (`cmtKc_untake`) and the store unchanged. A commit that renamed mints
`db`'s old-or-new promise and (D10 R1, H7-D10e 2026-12-09) takes the payload at the pair `(Dl', Dn')` the stale open's
commits left (its tie: the open's floor below both, `Dn'` live; the file durable at `Dn'`), resyncs it to `(Dn', Dn')`
(the commit invariant's `kbSyncI`), moves it to `(Dn', Ds)` (`dataKBRen`, form B, at `idx Dn' ≤ idx Ds`) with `γdb` whole
at the pair and `γdt` whole, the abstract state to the rename in flight from the current data
(`dataRenPend { d with db := some Dn' } Ds`), and the body to `ren j` at the image's file `is` (`dbLive Ds`, `hDs`);
code gets `dataQrJ` (the client's view at `(.ren j, J, is)`). (T+B1, H7-D10e 2026-12-09) `idx Dn' ≤ idx Ds`, the
current data's tie to the image (`hTie`): `Close` recorded the data `D0` (`recClosedAt`, agreeing with the take's
`Dn'`), whose stored index is below `j` (`hD0`, `RecoverSnapshotBackend`'s comparison at `backend.go:111`), and the
image's index is `j` (`hidx`); the premise `hIM` (the client's index reader is the meta bucket's `consistent_index`; at the member `dataClAt` with `metaIdxOf_encMeta`) reads the index. -/
theorem dataRen_step (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data) (γo : GName) (γB : BNames) (P0 : BParams)
    (W0 Pk0 : IProp GF) (IC0 : backend.Data → backend.Data → IProp GF) (Out0 : backend.Data → IProp GF)
    (gic0 gout0 : GName) (b j : w64) (hb : j = b) (Ds : backend.Data) (dsn src : GoString)
    (hdst : dataBkPath cfg = child dsn go!"db") (hdb : d.db = some D)
    (hDs : dbLive Ds) (hidx : cl.idx Ds = uint.nat j)
    (hIM : ∀ (D' : backend.Data) (m : MetaCI), metaIs D' m → cl.idx D' = uint.nat m.1) (D0 : backend.Data)
    (hD0 : ∃ m : MetaCI, metaIs D0 m ∧ uint.Z m.1 < uint.Z j) :
    dataROpenWS c cl g γt d J i0 D γo g.o ∗ cmtInvKc γB P0 W0 Pk0 i0 (dataKB g.o cl) (dataICw g.o IC0) (dataOutw g.o Out0) gic0 gout0 γo ∗
      recClosedAt γB D0 ∗ dataKBRen cl Ds ⊢
    renStep src (dataBkPath cfg) γB.db none (some srvRowShare) J (fun i => onFs (bbolt.fileHoldsMDurS i Ds))
      (dataQrJ c cl g γt d J b j Ds) := by
  rcases hfs : theFs GF with _ | cf
  · iintro -
    unfold renStep
    ileft; ipureintro; exact hfs
  haveI hne : FsNoErrAll := fsNoErrOf hfs
  have hfs' : ∃ c, theFs GF = some c := ⟨_, hfs⟩
  have hdbn : NameOk go!"db" := by unfold NameOk; decide
  have hsr : srvRowShare = (1 : Qp).half := rfl
  unfold renStep
  simp only [onFs_eq, fracPlus, srvRowShare]
  iintro ⟨HW, #Hci, #HrcA, #Hmv⟩
  ihave #Hrc := recClosed_of_at γB D0 $$ HrcA
  iright
  iunfold dataROpenWS at HW
  icases HW with ⟨HW, #Hsh0⟩
  iunfold dataROpenW at HW
  icases HW with ⟨#Hs, #Hborn, Ha, Hv, #Hpin, %hpend⟩
  ihave #Hsh := Hsh0
  iintro %R %dd %bs %bt %is %i0' %h %h' %l1 %l2 %hp #_ H1 H2 HF
  obtain ⟨-, hdst', -, hbt, -, -⟩ := hp
  have hbdb : bt = go!"db" := by
    have h1 := congrArg baseOf (hdst'.symm.trans hdst)
    rwa [Fs.baseOf_child' _ _ hbt, Fs.baseOf_child' _ _ hdbn] at h1
  subst hbdb
  iapply Fs.osAUnc_coiter _ _ _ iprop((Fs.osNames J (.only [bs]) (DFrac.own l1) h ∗
      Fs.osNames J (.only [go!"db"]) (DFrac.own l2) h') ∗ bbolt.fileHoldsMDurS is Ds ∗
      ghostVar g.γa (1 : Qp).half d ∗ dataView g (.ropen γo g.o, J, i0))
    $$ [] [$H1 $H2 $HF $Ha $Hv]
  iintro !> ⟨⟨H1, H2⟩, HF, Ha, Hv⟩
  unfold Fs.osAUncPre
  iintro Hnc
  iunfold isDataStore at Hs
  icases Hs with ⟨#Hinv, #HH⟩
  imod inv_acc dataN_sub_osAuMask $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcrd, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcrd
  iunfold dataRep at Hrep
  icases Hrep with ⟨%d', Hw, %ph, Hbody⟩
  icases ghostVar_agree g.γa _ _ _ _ $$ Ha Hw with %hd
  subst hd
  icases dataBody_view c cl g _ ph $$ Hbody with ⟨%bv, %hph, Hbv, Hbk⟩
  icases dataView_agree g _ bv $$ Hv Hbv with %hv
  subst hv
  ihave Hbody := Hbk $$ Hbv
  simp only at hph
  subst hph
  isimp only [dataBodyAt] at Hbody
  icases Hbody with ⟨%jd, %J', %i1, %Dl, %Dc, %x, %htie, #Hborn', Hx, Hsp, Hdn, Hbk, Hγ, Hsn, Hlv⟩
  iunfold dataDbNameV at Hdn
  icases Hdn with ⟨Hdn, Hv2⟩
  icases dataView_agree g _ _ $$ Hv Hv2 with %hv2
  simp only [Prod.mk.injEq] at hv2
  obtain ⟨-, rfl, rfl⟩ := hv2
  have hDl : Dl = D := by
    have h1 := htie.1.1
    rw [hdb] at h1
    exact (Option.some.inj h1).symm
  subst hDl
  have hDc : Dc = Dl := by
    rcases htie.1.2 with ⟨-, h1⟩ | h1
    · exact h1
    · rcases hpend with h2 | h2
      · rw [h2] at h1; cases h1
      · rw [h2, hdb] at h1; exact (Option.some.inj h1).symm
  subst hDc
  obtain ⟨-, hR, hx1, -, hl1, -⟩ := htie
  -- the body's record token (D9b)
  ihave ⟨Hv, Ht, Hbkk⟩ := dataBkROpen_tok g J i0 Dc γo $$ [Hv Hpin Hbk]
  · iframe Hv Hpin Hbk
  -- the body's half of `db`'s claim joins code's lent fraction
  iunfold dataDbName at Hdn
  icases Hdn with ⟨%hfs'', %h0, Hn0, #Hc0⟩
  icases Fs.osNames_agree J (.only [go!"db"]) _ _ h0 h' $$ Hn0 H2 with %hh
  subst hh
  ihave H2 := (Fs.osNames_frac J (.only [go!"db"]) l2 (1 : Qp).half h0).2 $$ [H2 Hn0]
  · iframe H2 Hn0
  -- the stale open's file and payload taken
  imod cmtKc_take γB P0 W0 Pk0 i0 (dataKB g.o cl) (dataICw g.o IC0) (dataOutw g.o Out0) gic0 gout0 γo (Fs.osAuMask \ ↑dataN)
      (fun Dl Dn => dataKB_timeless g.o cl Dl Dn) cmtN_sub_auData $$ [$Hci $Hrc $Ht $Hnc]
    with ⟨Hnc, #Hst, %Dl', %Dn', Hfd, HK, #Hra⟩
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ Fs.osAuMask \ ↑dataN from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [H1 H2]
  · iframe H1 H2
  iframe Hnc
  isplit
  · -- abort: the file and payload back, the store unchanged
    iintro ⟨H1, H2⟩
    imod Hmcl with -
    icases (Fs.osNames_frac J (.only [go!"db"]) l2 (1 : Qp).half h0).1 $$ H2 with ⟨H2, Hn0⟩
    imod cmtKc_untake γB P0 W0 Pk0 i0 (dataKB g.o cl) (dataICw g.o IC0) (dataOutw g.o Out0) gic0 gout0 γo (Fs.osAuMask \ ↑dataN) Dl' Dn'
      cmtN_sub_auData hfs' $$ [$Hci $Hst $Hra $Hfd $HK] with Ht
    ihave Hbk := Hbkk $$ Ht
    imod Hclose $$ [Hw Hx Hsp Hn0 Hv2 Hbk Hγ Hsn Hlv] with -
    · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists (DataPh.ropen γo g.o)
      isimp only [dataBodyAt]
      iexists jd, J, i0, Dc, Dc, x
      isplitr
      · ipureintro
        refine ⟨⟨hdb, ?_⟩, hR, hx1, hx1, hl1, hl1⟩
        rcases hpend with h2 | h2
        · exact Or.inl ⟨h2, rfl⟩
        · exact Or.inr (h2.trans hdb)
      iframe Hborn Hx Hsp Hbk Hγ Hsn Hlv
      iunfold dataDbNameV; iunfold dataDbName
      iframe Hv2
      isplitr; · ipureintro; exact hfs''
      iexists h0; iframe Hn0 Hc0
    imodintro
    try dsimp only
    iframe H1 H2 HF Ha Hv
  · -- commit
    iintro %o Hβ
    imod Hmcl with -
    rcases o with _ | ⟨x', s⟩
    · -- no effect: as the abort
      isimp only [renFileOut, Fs.logOut, Fs.claimOut] at Hβ
      isimp only [renFileOut, Fs.logOut, Fs.claimOut]
      icases Hβ with ⟨-, H1, H2⟩
      icases (Fs.osNames_frac J (.only [go!"db"]) l2 (1 : Qp).half h0).1 $$ H2 with ⟨H2, Hn0⟩
      imod cmtKc_untake γB P0 W0 Pk0 i0 (dataKB g.o cl) (dataICw g.o IC0) (dataOutw g.o Out0) gic0 gout0 γo (Fs.osAuMask \ ↑dataN) Dl' Dn'
        cmtN_sub_auData hfs' $$ [$Hci $Hst $Hra $Hfd $HK] with Ht
      ihave Hbk := Hbkk $$ Ht
      imod Hclose $$ [Hw Hx Hsp Hn0 Hv2 Hbk Hγ Hsn Hlv] with -
      · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists (DataPh.ropen γo g.o)
        isimp only [dataBodyAt]
        iexists jd, J, i0, Dc, Dc, x
        isplitr
        · ipureintro
          refine ⟨⟨hdb, ?_⟩, hR, hx1, hx1, hl1, hl1⟩
          rcases hpend with h2 | h2
          · exact Or.inl ⟨h2, rfl⟩
          · exact Or.inr (h2.trans hdb)
        iframe Hborn Hx Hsp Hbk Hγ Hsn Hlv
        iunfold dataDbNameV; iunfold dataDbName
        iframe Hv2
        isplitr; · ipureintro; exact hfs''
        iexists h0; iframe Hn0 Hc0
      imodintro
      iframe H1 H2
      iintro %hs
      cases hs
    · -- renamed: the body to `ren j`
      isimp only [renFileOut, Fs.logOut, Fs.claimOut] at Hβ
      isimp only [renFileOut, Fs.logOut, Fs.claimOut]
      icases Hβ with ⟨Hlog, H1, H2⟩
      icases (Fs.osNames_frac J (.only [go!"db"]) l2 (1 : Qp).half _).1 $$ H2 with ⟨H2, Hn0⟩
      have hwd : (renFileEnt J bs J go!"db" is h0 s).op.Writes J go!"db" := by
        unfold renFileEnt
        exact Or.inl (by simp [Fs.MetaOp.slots])
      have hcd : (<[go!"db" := Fs.Node.file is]> h0.cur) !! go!"db" = some (Fs.Node.file is) :=
        GMap.lookup_insert _ _ _
      ihave #Hc1 := nameCrash_rename (hd := h0) (i0 := i0) (x := x') hwd hcd $$ Hc0
      ihave Hfs := bbolt.fileHoldsMDurS_C _ _ (dbLive_ne hDs) $$ HF
      iunfold dbFileDurC at Hfd
      isimp only [onFs_eq] at Hfd
      -- (D10 R1) the payload resynced to the file's data `(Dn', Dn')`, its tie at the open's constants
      ihave #Hsync := cmtInvKc_sync γB P0 W0 Pk0 i0 (dataKB g.o cl) (dataICw g.o IC0) (dataOutw g.o Out0) gic0 gout0 γo $$ Hci
      iunfold kbSyncI at Hsync
      imod Hsync $$ %Dl' %Dn' HK with ⟨HK, -⟩
      icases Hlv with ⟨Hlv, Hco⟩
      icases dataKB_live g.o cl Dn' Dn' $$ [$Hlv $HK] with ⟨Hlv, Hg, HK, HT⟩
      iunfold dataKBTie at HT
      icases HT with ⟨%w, Hdt, %hw⟩
      icases ghostVar_agree g.γdt _ _ _ _ $$ Hγ Hdt with %hw'
      subst hw'
      have hxn : x ≤ cl.idx Dn' := hw.1
      have hlN : dbLive Dn' := (hw.2.2 hl1).1
      -- (T+B1) the current data is the data `Close` recorded (`recClosedAt` agrees), its stored index below the
      -- snapshot's (`RecoverSnapshotBackend`'s tie), the image's index `j` (`hidx`)
      ihave %hD0n := recClosedAt_agree γB D0 Dn' $$ [$HrcA $Hra]
      have hTie : cl.idx Dn' ≤ cl.idx Ds := by
        obtain ⟨m, hm, hlt⟩ := hD0
        rw [← hD0n, hIM D0 m hm, hidx]
        word
      ihave Hdt := (ghostVar_split_half g.γdt (1 : Qp) (x, Dc)).2 $$ [Hγ Hdt]
      · iframe Hγ Hdt
      imod ghostVar_update (Dn', Ds) g.γdb (Dn', Dn') $$ Hg with Hdb
      iunfold dataKBRen at Hmv
      iunfold kbRenB at Hmv
      imod Hmv $$ %Dn' %Dn' %hTie HK with HK
      isimp only [ite_self] at HK
      imod ghostVar_update_halves (dataRenPend { d with db := some Dn' } Ds) g.γa _ _ $$ Ha Hw with ⟨Ha, Hw⟩
      imod dataView_update g _ _ (DataPh.ren j, J, is) $$ Hv Hv2 with ⟨Hv, Hv2⟩
      -- (M′ C2) the recovery's own rename commits no lent record: the floor's committed state stays empty
      ihave Hx := dataFloorT_mono c cl g x noRec
        (dataRenRec c cl g j is Ds x' (renFileEnt J bs J go!"db" is h0 s))
        (fun _ _ => by unfold noRec; iintro H; iexfalso; iexact H) $$ Hx
      imod Hclose $$ [Hw Hx Hsp Hn0 Hv2 Hfd Hfs HK Hsn Hdb Hdt Hlv Hco] with -
      · inext; ileft; iunfold dataRep; iexists (dataRenPend { d with db := some Dn' } Ds); iframe Hw
        iexists (DataPh.ren j)
        isimp only [dataBodyAt]
        iexists jd, J, i0, is, Dn', Ds, Dn', Ds, x, x', (renFileEnt J bs J go!"db" is h0 s)
        isplitr
        · ipureintro
          exact ⟨by simp [dataRenPend], by simp [dataRenPend], hR, hxn, Nat.le_trans hxn hTie,
            Or.inl rfl, Or.inr rfl, hlN, hDs⟩
        iframe Hborn Hx Hsp Hfd Hfs HK
        isplitl [Hn0 Hv2]
        · iunfold dataRenNameV; iunfold dataRenName
          iframe Hv2
          isplitr; · ipureintro; exact hfs''
          iexists _; iframe Hn0 Hc1
          -- (M′ C2 step 3) the pair promise: the history before the rename, `db`'s promise there
          iexists h0, _
          iframe Hc0
          ipureintro; exact ⟨rfl, hcd, hwd⟩
        isplitl [Hsn]
        · iexact Hsn
        isplitr [Hco]
        · iframe Hdb; iexists (x, Dc); iframe Hdt Hlv
        iunfold dataCoW; iexists g.o; iexact Hco
      imodintro
      iframe Hlog H1 H2
      iintro -
      iunfold dataQrJ
      iframe Hborn Hsh Hv
      isplitr
      · iunfold isDataStore; iframe Hinv HH
      isplitl [Ha]
      · iexists Dn'
        iexact Ha
      iunfold dataRevIn; ileft; ipureintro; exact hb

/-- (#92 d4 M′ C2 step 2, 2026-12-10, ledger "#92 d4 M′ C2/C3") **The revival's rename, lent** (`dataRen_step` at the
revival's take: `s1 = some ½`, the store's half of the source's claim added): as `dataRen_step`, but the source
`<j>.snap.db` is the lent file. The opening finds the floor lent at `j` (`dataFloorT_takeLend`: the take's mark, the
opened data below `j`) and adds the lend record's half of the source's claim to code's lent fraction; the file the
rename moves is the record's (`F`, code's, is not needed: the source's claim names it), the image's data `Ds` (the
take's mark is at `Ds`, and the lend record at the mark's data: D26 (b) D3, #92 7609291060, 2026-12-11). An abort, or a commit with no effect, puts the lend record back; a rename moves it into the floor's
committed state (`dataRenRec`: the source's half at the rename's history, the rename's entry, the image), which
`dataRen_done` turns into the done state. (T+B1, liveinst 2026-12-10) `idx Dn' ≤ idx Ds`, the current data's tie to the
image (`hTie`), as `dataRen_step`'s: `Close` recorded `D0` (`recClosedAt`, agreeing with the take's `Dn'`), its stored
index below `j` (`hD0`, the recovery's comparison), and the revived image's index reaches `j` (`hjD`). -/
theorem dataRen_stepL (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data) (γo : GName) (γB : BNames) (P0 : BParams)
    (W0 Pk0 : IProp GF) (IC0 : backend.Data → backend.Data → IProp GF) (Out0 : backend.Data → IProp GF)
    (gic0 gout0 : GName) (b j : w64) (Ds : backend.Data) (dsn : GoString) (F : Fs.Ino → IProp GF) (x0 : Nat)
    (hdst : dataBkPath cfg = child dsn go!"db") (hdb : d.db = some D)
    (hDs : dbLive Ds) (hjD : uint.nat j ≤ cl.idx Ds) (hDj : cl.idx D < uint.nat j)
    (hIM : ∀ (D' : backend.Data) (m : MetaCI), metaIs D' m → cl.idx D' = uint.nat m.1) (D0 : backend.Data)
    (hD0 : ∃ m : MetaCI, metaIs D0 m ∧ uint.Z m.1 < uint.Z j) :
    dataROpenWS c cl g γt d J i0 D γo g.o ∗ cmtInvKc γB P0 W0 Pk0 i0 (dataKB g.o cl) (dataICw g.o IC0) (dataOutw g.o Out0) gic0 gout0 γo ∗
      recClosedAt γB D0 ∗ dataKBRen cl Ds ∗ dataTakeRev g x0 j J Ds ⊢
    renStep (snap.snapDBPath (config.snapDirOf c.dd) j) (dataBkPath cfg) γB.db (some (1 : Qp).half)
      (some srvRowShare) J F (dataQrJ c cl g γt d J b j Ds) := by
  rcases hfs : theFs GF with _ | cf
  · iintro -
    unfold renStep
    ileft; ipureintro; exact hfs
  haveI hne : FsNoErrAll := fsNoErrOf hfs
  have hfs' : ∃ c, theFs GF = some c := ⟨_, hfs⟩
  have hdbn : NameOk go!"db" := by unfold NameOk; decide
  have hsr : srvRowShare = (1 : Qp).half := rfl
  unfold renStep
  simp only [onFs_eq, fracPlus, srvRowShare]
  iintro ⟨HW, #Hci, #HrcA, #Hmv, Hmk⟩
  ihave #Hrc := recClosed_of_at γB D0 $$ HrcA
  iright
  iunfold dataROpenWS at HW
  icases HW with ⟨HW, #Hsh0⟩
  iunfold dataROpenW at HW
  icases HW with ⟨#Hs, #Hborn, Ha, Hv, #Hpin, %hpend⟩
  ihave #Hsh := Hsh0
  iintro %R %dd %bs %bt %is %i0' %h %h' %l1 %l2 %hp #_ H1 H2 -
  obtain ⟨hsrc', hdst', hbs, hbt, hcs, -⟩ := hp
  have hbdb : bt = go!"db" := by
    have h1 := congrArg baseOf (hdst'.symm.trans hdst)
    rwa [Fs.baseOf_child' _ _ hbt, Fs.baseOf_child' _ _ hdbn] at h1
  subst hbdb
  iapply Fs.osAUnc_coiter _ _ _ iprop((Fs.osNames J (.only [bs]) (DFrac.own l1) h ∗
      Fs.osNames J (.only [go!"db"]) (DFrac.own l2) h') ∗
      ghostVar g.γa (1 : Qp).half d ∗ dataView g (.ropen γo g.o, J, i0) ∗ dataTakeRev g x0 j J Ds)
    $$ [] [$H1 $H2 $Ha $Hv $Hmk]
  iintro !> ⟨⟨H1, H2⟩, Ha, Hv, Hmk⟩
  unfold Fs.osAUncPre
  iintro Hnc
  iunfold isDataStore at Hs
  icases Hs with ⟨#Hinv, #HH⟩
  imod inv_acc dataN_sub_osAuMask $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcrd, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcrd
  iunfold dataRep at Hrep
  icases Hrep with ⟨%d', Hw, %ph, Hbody⟩
  icases ghostVar_agree g.γa _ _ _ _ $$ Ha Hw with %hd
  subst hd
  icases dataBody_view c cl g _ ph $$ Hbody with ⟨%bv, %hph, Hbv, Hbk⟩
  icases dataView_agree g _ bv $$ Hv Hbv with %hv
  subst hv
  ihave Hbody := Hbk $$ Hbv
  simp only at hph
  subst hph
  isimp only [dataBodyAt] at Hbody
  icases Hbody with ⟨%jd, %J', %i1, %Dl, %Dc, %x, %htie, #Hborn', Hx, Hsp, Hdn, Hbk, Hγ, Hsn, Hlv⟩
  iunfold dataDbNameV at Hdn
  icases Hdn with ⟨Hdn, Hv2⟩
  icases dataView_agree g _ _ $$ Hv Hv2 with %hv2
  simp only [Prod.mk.injEq] at hv2
  obtain ⟨-, rfl, rfl⟩ := hv2
  have hDl : Dl = D := by
    have h1 := htie.1.1
    rw [hdb] at h1
    exact (Option.some.inj h1).symm
  subst hDl
  have hDc : Dc = Dl := by
    rcases htie.1.2 with ⟨-, h1⟩ | h1
    · exact h1
    · rcases hpend with h2 | h2
      · rw [h2] at h1; cases h1
      · rw [h2, hdb] at h1; exact (Option.some.inj h1).symm
  subst hDc
  obtain ⟨-, hR, hx1, -, hl1, -⟩ := htie
  -- (M′ C2 step 2) the floor lent at the take's index (`x ≤ idx D < j`): its lend record, the source's half claim
  icases dataFloorT_revOpen c cl g x x0 j J Ds (by omega) $$ [Hx Hmk] with ⟨Hix, ⟨%n, Hn, %hn, Hreg, Hfr⟩, Hl, Hmk⟩
  · iframe Hx Hmk
  iunfold dataLend at Hl
  icases Hl with ⟨-, %b, %hb, %ib, %hpb, #Hpth, Hsn1, #Hcb, Hfb, #Himg⟩
  have hbb : bs = b := by
    have h1 := congrArg baseOf (hsrc'.symm.trans hpb.1)
    rwa [Fs.baseOf_child' _ _ hbs, Fs.baseOf_child' _ _ hpb.2.1] at h1
  subst b
  icases Fs.osNames_agree J (.only [bs]) _ _ hb h $$ Hsn1 H1 with %hhb
  subst hb
  have hib : ib = is := by
    have h2 := hpb.2.2.symm.trans hcs
    simp only [Option.some.injEq, Fs.Node.file.injEq] at h2
    exact h2
  subst ib
  ihave H1 := (Fs.osNames_frac J (.only [bs]) l1 (1 : Qp).half h).2 $$ [H1 Hsn1]
  · iframe H1 Hsn1
  -- the body's record token (D9b)
  ihave ⟨Hv, Ht, Hbkk⟩ := dataBkROpen_tok g J i0 Dc γo $$ [Hv Hpin Hbk]
  · iframe Hv Hpin Hbk
  -- the body's half of `db`'s claim joins code's lent fraction
  iunfold dataDbName at Hdn
  icases Hdn with ⟨%hfs'', %h0, Hn0, #Hc0⟩
  icases Fs.osNames_agree J (.only [go!"db"]) _ _ h0 h' $$ Hn0 H2 with %hh
  subst hh
  ihave H2 := (Fs.osNames_frac J (.only [go!"db"]) l2 (1 : Qp).half h0).2 $$ [H2 Hn0]
  · iframe H2 Hn0
  -- the stale open's file and payload taken
  imod cmtKc_take γB P0 W0 Pk0 i0 (dataKB g.o cl) (dataICw g.o IC0) (dataOutw g.o Out0) gic0 gout0 γo (Fs.osAuMask \ ↑dataN)
      (fun Dl Dn => dataKB_timeless g.o cl Dl Dn) cmtN_sub_auData $$ [$Hci $Hrc $Ht $Hnc]
    with ⟨Hnc, #Hst, %Dl', %Dn', Hfd, HK, #Hra⟩
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ Fs.osAuMask \ ↑dataN from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [H1 H2]
  · iframe H1 H2
  iframe Hnc
  isplit
  · -- abort: the file and payload back, the lend record back, the store unchanged
    iintro ⟨H1, H2⟩
    imod Hmcl with -
    icases (Fs.osNames_frac J (.only [go!"db"]) l2 (1 : Qp).half h0).1 $$ H2 with ⟨H2, Hn0⟩
    icases (Fs.osNames_frac J (.only [bs]) l1 (1 : Qp).half h).1 $$ H1 with ⟨H1, Hsn1⟩
    ihave Hx := dataFloorT_revLend c cl g x n x0 noRec j J Ds hn $$ [Hix Hn Hfr Hreg Hsn1 Hfb]
    · iframe Hix Hn Hfr Hreg
      iunfold dataLend
      isplitr; · ipureintro; exact hfs'
      iexists bs, h, is
      iframe Hpth Hsn1 Hcb Hfb Himg
      ipureintro; exact hpb
    imod cmtKc_untake γB P0 W0 Pk0 i0 (dataKB g.o cl) (dataICw g.o IC0) (dataOutw g.o Out0) gic0 gout0 γo (Fs.osAuMask \ ↑dataN) Dl' Dn'
      cmtN_sub_auData hfs' $$ [$Hci $Hst $Hra $Hfd $HK] with Ht
    ihave Hbk := Hbkk $$ Ht
    imod Hclose $$ [Hw Hx Hsp Hn0 Hv2 Hbk Hγ Hsn Hlv] with -
    · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists (DataPh.ropen γo g.o)
      isimp only [dataBodyAt]
      iexists jd, J, i0, Dc, Dc, x
      isplitr
      · ipureintro
        refine ⟨⟨hdb, ?_⟩, hR, hx1, hx1, hl1, hl1⟩
        rcases hpend with h2 | h2
        · exact Or.inl ⟨h2, rfl⟩
        · exact Or.inr (h2.trans hdb)
      iframe Hborn Hx Hsp Hbk Hγ Hsn Hlv
      iunfold dataDbNameV; iunfold dataDbName
      iframe Hv2
      isplitr; · ipureintro; exact hfs''
      iexists h0; iframe Hn0 Hc0
    imodintro
    try dsimp only
    iframe H1 H2 Ha Hv Hmk
  · -- commit
    iintro %o Hβ
    imod Hmcl with -
    rcases o with _ | ⟨x', s⟩
    · -- no effect: as the abort
      isimp only [renFileOut, Fs.logOut, Fs.claimOut] at Hβ
      isimp only [renFileOut, Fs.logOut, Fs.claimOut]
      icases Hβ with ⟨-, H1, H2⟩
      icases (Fs.osNames_frac J (.only [go!"db"]) l2 (1 : Qp).half h0).1 $$ H2 with ⟨H2, Hn0⟩
      icases (Fs.osNames_frac J (.only [bs]) l1 (1 : Qp).half h).1 $$ H1 with ⟨H1, Hsn1⟩
      ihave Hx := dataFloorT_revLend c cl g x n x0 noRec j J Ds hn $$ [Hix Hn Hfr Hreg Hsn1 Hfb]
      · iframe Hix Hn Hfr Hreg
        iunfold dataLend
        isplitr; · ipureintro; exact hfs'
        iexists bs, h, is
        iframe Hpth Hsn1 Hcb Hfb Himg
        ipureintro; exact hpb
      imod cmtKc_untake γB P0 W0 Pk0 i0 (dataKB g.o cl) (dataICw g.o IC0) (dataOutw g.o Out0) gic0 gout0 γo (Fs.osAuMask \ ↑dataN) Dl' Dn'
        cmtN_sub_auData hfs' $$ [$Hci $Hst $Hra $Hfd $HK] with Ht
      ihave Hbk := Hbkk $$ Ht
      imod Hclose $$ [Hw Hx Hsp Hn0 Hv2 Hbk Hγ Hsn Hlv] with -
      · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists (DataPh.ropen γo g.o)
        isimp only [dataBodyAt]
        iexists jd, J, i0, Dc, Dc, x
        isplitr
        · ipureintro
          refine ⟨⟨hdb, ?_⟩, hR, hx1, hx1, hl1, hl1⟩
          rcases hpend with h2 | h2
          · exact Or.inl ⟨h2, rfl⟩
          · exact Or.inr (h2.trans hdb)
        iframe Hborn Hx Hsp Hbk Hγ Hsn Hlv
        iunfold dataDbNameV; iunfold dataDbName
        iframe Hv2
        isplitr; · ipureintro; exact hfs''
        iexists h0; iframe Hn0 Hc0
      imodintro
      iframe H1 H2
      iintro %hs
      cases hs
    · -- renamed: the body to `ren j`
      isimp only [renFileOut, Fs.logOut, Fs.claimOut] at Hβ
      isimp only [renFileOut, Fs.logOut, Fs.claimOut]
      icases Hβ with ⟨Hlog, H1, H2⟩
      icases (Fs.osNames_frac J (.only [go!"db"]) l2 (1 : Qp).half _).1 $$ H2 with ⟨H2, Hn0⟩
      icases (Fs.osNames_frac J (.only [bs]) l1 (1 : Qp).half _).1 $$ H1 with ⟨H1, Hsn1⟩
      have hws : (renFileEnt J bs J go!"db" is h0 s).op.Writes J bs := by
        unfold renFileEnt
        simp [Fs.MetaOp.Writes, Fs.MetaOp.slots]
      have hwd : (renFileEnt J bs J go!"db" is h0 s).op.Writes J go!"db" := by
        unfold renFileEnt
        exact Or.inl (by simp [Fs.MetaOp.slots])
      have hcd : (<[go!"db" := Fs.Node.file is]> h0.cur) !! go!"db" = some (Fs.Node.file is) :=
        GMap.lookup_insert _ _ _
      ihave #Hc1 := nameCrash_rename (hd := h0) (i0 := i0) (x := x') hwd hcd $$ Hc0
      ihave Hfs := bbolt.fileHoldsMDurS_C _ _ (dbLive_ne hDs) $$ Hfb
      iunfold dbFileDurC at Hfd
      isimp only [onFs_eq] at Hfd
      -- (D10 R1) the payload resynced to the file's data `(Dn', Dn')`, its tie at the open's constants
      ihave #Hsync := cmtInvKc_sync γB P0 W0 Pk0 i0 (dataKB g.o cl) (dataICw g.o IC0) (dataOutw g.o Out0) gic0 gout0 γo $$ Hci
      iunfold kbSyncI at Hsync
      imod Hsync $$ %Dl' %Dn' HK with ⟨HK, -⟩
      icases Hlv with ⟨Hlv, Hco⟩
      icases dataKB_live g.o cl Dn' Dn' $$ [$Hlv $HK] with ⟨Hlv, Hg, HK, HT⟩
      iunfold dataKBTie at HT
      icases HT with ⟨%w, Hdt, %hw⟩
      icases ghostVar_agree g.γdt _ _ _ _ $$ Hγ Hdt with %hw'
      subst hw'
      have hxn : x ≤ cl.idx Dn' := hw.1
      have hlN : dbLive Dn' := (hw.2.2 hl1).1
      -- (T+B1) the current data is the data `Close` recorded (`recClosedAt` agrees), its stored index below the
      -- snapshot's (`RecoverSnapshotBackend`'s tie), and the revived image's index reaches `j` (`hjD`)
      ihave %hD0n := recClosedAt_agree γB D0 Dn' $$ [$HrcA $Hra]
      have hTie : cl.idx Dn' ≤ cl.idx Ds := by
        obtain ⟨m, hm, hlt⟩ := hD0
        rw [← hD0n, hIM D0 m hm]
        have hmj : uint.nat m.1 < uint.nat j := by word
        omega
      ihave Hdt := (ghostVar_split_half g.γdt (1 : Qp) (x, Dc)).2 $$ [Hγ Hdt]
      · iframe Hγ Hdt
      imod ghostVar_update (Dn', Ds) g.γdb (Dn', Dn') $$ Hg with Hdb
      iunfold dataKBRen at Hmv
      iunfold kbRenB at Hmv
      imod Hmv $$ %Dn' %Dn' %hTie HK with HK
      isimp only [ite_self] at HK
      imod ghostVar_update_halves (dataRenPend { d with db := some Dn' } Ds) g.γa _ _ $$ Ha Hw with ⟨Ha, Hw⟩
      imod dataView_update g _ _ (DataPh.ren j, J, is) $$ Hv Hv2 with ⟨Hv, Hv2⟩
      -- (M′ C2 step 2) the lent rename committed: the record (the source's half at the rename's history, its promise
      -- before it, the image) is the floor's committed state
      ihave Hx := dataFloorT_revCommit c cl g x n x0 (dataRenRec c cl g j is Ds x' (renFileEnt J bs J go!"db" is h0 s))
        j J Ds hn $$ [Hix Hn Hfr Hreg Hsn1]
      · iframe Hix Hn Hfr Hreg
        iunfold dataRenRec
        isplitr; · ipureintro; exact hfs'
        isplitr; · ipureintro; exact ⟨rfl, hjD⟩
        iexists bs, h
        isplitr; · ipureintro; exact ⟨hpb.1, hpb.2.1, hpb.2.2, hws⟩
        iframe Hpth Hsn1 Hcb Himg
      imod Hclose $$ [Hw Hx Hsp Hn0 Hv2 Hfd Hfs HK Hsn Hdb Hdt Hlv Hco] with -
      · inext; ileft; iunfold dataRep; iexists (dataRenPend { d with db := some Dn' } Ds); iframe Hw
        iexists (DataPh.ren j)
        isimp only [dataBodyAt]
        iexists jd, J, i0, is, Dn', Ds, Dn', Ds, x, x', (renFileEnt J bs J go!"db" is h0 s)
        isplitr
        · ipureintro
          exact ⟨by simp [dataRenPend], by simp [dataRenPend], hR, hxn, Nat.le_trans hxn hTie,
            Or.inl rfl, Or.inr rfl, hlN, hDs⟩
        iframe Hborn Hx Hsp Hfd Hfs HK
        isplitl [Hn0 Hv2]
        · iunfold dataRenNameV; iunfold dataRenName
          iframe Hv2
          isplitr; · ipureintro; exact hfs''
          iexists _; iframe Hn0 Hc1
          -- (M′ C2 step 3) the pair promise: the history before the rename, `db`'s promise there
          iexists h0, _
          iframe Hc0
          ipureintro; exact ⟨rfl, hcd, hwd⟩
        isplitl [Hsn]
        · iexact Hsn
        isplitr [Hco]
        · iframe Hdb; iexists (x, Dc); iframe Hdt Hlv
        iunfold dataCoW; iexists g.o; iexact Hco
      imodintro
      iframe Hlog H1 H2
      iintro -
      iunfold dataQrJ
      iframe Hborn Hsh Hv
      isplitr
      · iunfold isDataStore; iframe Hinv HH
      isplitl [Ha]
      · iexists Dn'
        iexact Ha
      -- (Option U) the revival's ticket rides in the rename's output, for `dataRen_done` to free the token
      iunfold dataRevIn; iright
      isplitl [Hmk]
      · iexists x0, J, Ds; iexact Hmk
      ipureintro; exact hjD

/-- **The second open's file input after the rename** (n2os's `ren j → ropen`; `crashK.srvOpen1Lent`'s analogue):
`OpenSnapshotBackend`'s continuation (the renamed name durable at code's half, `fileAtID`, with the rename's output
`dataQrJ`) and the second open's inputs give `newFileM` in the mode `dataMd … γo1`. The update's first opening moves the
store `ren j → run false` at the recovered state (`dataRen_done`, with code's promise on the agreed history), then is the
first open's glue (`dataOpenGlueG`) at `(dataRecD d Ds, J, is, Ds, γo1)`. -/
theorem dataRecOpen (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J : Fs.Ino) (IC1 : backend.Data → backend.Data → IProp GF)
    (Out1 : backend.Data → IProp GF) (gic1 gout1 γo1 : GName) (b j : w64) (Ds : backend.Data) (dsn : GoString)
    (hnf : cfg.UnsafeNoFsync' = false) (hdst : dataBkPath cfg = child dsn go!"db")
    (is : Fs.Ino) :
    fileAtID (dataBkPath cfg) srvRowShare is J (dataQrJ c cl g γt d J b j Ds) ∗ dataKp g cl IC1 Out1 gic1 gout1 γo1 ⊢
      ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' Ds (dataQuJ c cl g γt d J γo1 b j)
          (dataQcJ cfg c cl g γt d J γo1 b j)
          P W Pk (dataMd g cl IC1 Out1 gic1 gout1 γo1) := by
  rcases hfs : theFs GF with _ | cf
  · simp only [fileAtID, onFs_none hfs]
    iintro ⟨Hf, -⟩
    iexfalso; iexact Hf
  haveI hne : FsNoErrAll := fsNoErrOf hfs
  have hdbn : NameOk go!"db" := by unfold NameOk; decide
  have hrd : (dataRecD d Ds).db = some Ds := by simp [dataRecD_eq]
  iintro ⟨Hf, Hkp⟩
  isimp only [fileAtID, onFs_eq] at Hf
  icases Hf with ⟨Hn, Hq⟩
  iunfold dataQrJ at Hq
  icases Hq with ⟨#Hs, #Hb, #Huks, ⟨%Dq, Ha⟩, Hv, Hri⟩
  iunfold dataKp at Hkp
  icases Hkp with ⟨Hin, -⟩
  iunfold dataOpenIn at Hin
  icases Hin with ⟨Ht, Hlc, #Hstep, #Hsync, #Hsv, #Hso⟩
  iunfold nameAtFQJD at Hn
  icases Hn with ⟨%R, %dr, %b, %dq, %qc, %h, %hp, #Hoi, #Hsh, Hp, Hc, Hn, #Hcr⟩
  have hbdb : b = go!"db" := by
    have h1 := congrArg baseOf (hp.1.symm.trans hdst)
    rwa [Fs.baseOf_child' _ _ hp.2.1, Fs.baseOf_child' _ _ hdbn] at h1
  subst hbdb
  iapply dataOpen0G cfg g cl J is Ds IC1 Out1 gic1 gout1 γo1 dsn hnf hdst
    iprop((∃ Ds' : backend.Data, dataROpenWS c cl g γt (dataRecD d Ds') J is Ds' γo1 g.o) ∗ dataRevOut g b j) _ _
    (fun x hx => by
      rcases x with ⟨o, i⟩
      simp only at hx
      subst hx
      unfold dataQuJ dataQuJ0
      iintro ⟨⟨%Ds', HW, Hq⟩, Hro⟩
      iframe Hq Hro
      iexists Ds'
      iframe HW)
    (fun x hx => by
      rcases x with ⟨o, i⟩
      simp only at hx
      subst hx
      unfold dataQcJ
      iintro ⟨⟨⟨%Ds', HW⟩, Hro⟩, Hn⟩
      iframe Hro
      iexists Ds'
      iframe HW Hn)
    (fun h => nameCrash h J go!"db" (durNamed is))
  iframe Hstep Hsync Hsv Hso
  isplitl [Hp Hc Hn]
  · isimp only [onFs_eq]
    iexists R, dr, go!"db", dq, qc, h
    iframe Hoi Hsh Hp Hc Hn
    isplitr
    · ipureintro; exact hp
    iexact Hcr
  simp only [dataOpenUpdG, onFs_eq]
  iintro %h' %P %W %Pk %hi #HPn Hq
  iapply osAUnc_preStep _ _ _ _ iprop(ghostVar g.γa (1 : Qp).half (dataRecD d Ds) ∗ dataView g (.run false, J, is) ∗
      Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) h' ∗ dataRevOut g b j) $$ [Ha Hv Hq Hri] [Ht Hlc]
  · iintro Hnc
    iapply dataRen_done c cl g γt d Dq J is b j Ds Qp.quarter h' _ (dataN_sub_openMask _) $$ Hs Huks Hri Ha Hv Hq HPn
      Hnc
  iintro ⟨Ha, Hv, Hq, Hro⟩
  ihave Hupd := dataOpenGlueG cfg c cl g γt (dataRecD d Ds) J is Ds IC1 Out1 gic1 gout1 γo1 hrd ⟨cf, hfs⟩
    (dataQuJ0 c cl g γt d J γo1)
    (fun x hx => by
      rcases x with ⟨o, i⟩
      simp only at hx
      subst hx
      unfold dataQu0 dataQuJ0
      iintro ⟨HW, Hq⟩
      iexists Ds
      iframe HW Hq)
    (fun h => nameCrash h J go!"db" (durNamed is)) $$ [Ha Hv Ht Hlc]
  · iframe Hs Ha Hb Hv Ht Hlc
    iright
    iexact Huks
  isimp only [dataOpenUpdG, onFs_eq] at Hupd
  ihave Hau := Hupd $$ %h' %P %W %Pk %hi HPn Hq
  -- (Option U) the take's row out framed into the update's output
  iapply osAUnc_frameD _ _ (dataQuJ0 c cl g γt d J γo1) (dataQuJ c cl g γt d J γo1 b j) _ (dataRevOut g b j)
    $$ [] Hro Hau
  iintro !> %o ⟨HQ, Hro⟩
  unfold dataQuJ
  iframe HQ Hro

/-- **The recovery's bundle at a received image `(j, Ds)`** (law (L3); `specRestartAtM`'s `□` recovery law at the WAL
snapshot's pair, and the revival's take's continuation at a revived pair; `crashK.srvRecLawK`'s analogue): from `Kp`,
the old backend's inode tag and the stopped open's output (`openOutM … (fun _ => Qs) i0 md0`), `bkRecParts` at code's
half (`c2 = s2 = srvRowShare`), the new open's mode `dataMd … γo1`, its frames `dataQuJ`/`dataQcJ` and the rename's
output `dataQrJ`: the record's path row from the tag and code's half (`dataBPathQ`), the rename's update
`dataRen_step` (`ropen → ren j`), the continuation `dataRecOpen` (`ren j → run false → ropen`). Premises: the image is
live (`hDs`, the image certificate's), its index is `j` (`hidx`; T+B1 2026-12-09) and the client's payload move
`dataKBRen` (from the image's certificate). (D10 R1,
H7-D10e 2026-12-09: no `hidx : idx D ≤ idx Ds` at the open's data any more; the bound the move needs is at the
payload's current data, `dataRen_step`'s `hTie`.) -/
theorem dataRecLaw (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data) (IC0 IC1 : backend.Data → backend.Data → IProp GF)
    (Out0 Out1 : backend.Data → IProp GF) (gic0 gout0 γo gic1 gout1 γo1 : GName) (b j : w64) (hb : j = b)
    (Ds : backend.Data)
    (dsn : GoString) (hnf : cfg.UnsafeNoFsync' = false) (hdst : dataBkPath cfg = child dsn go!"db")
    (hdb : d.db = some D) (hDs : dbLive Ds) (hidx : cl.idx Ds = uint.nat j)
    (hIM : ∀ (D' : backend.Data) (m : MetaCI), metaIs D' m → cl.idx D' = uint.nat m.1) :
    dataKBRen cl Ds ⊢ □ (∀ (γB : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF),
        dataKp g cl IC1 Out1 gic1 gout1 γo1 -∗
        tagIno γB.db ((dataMd g cl IC0 Out0 gic0 gout0 γo).at i0).tagOf -∗
        openOutM (dataBkPath cfg) γB P0 W0 Pk0 cfg.UnsafeNoFsync' (fun _ => dataQc0 cfg c cl g γt d J i0 D γo) i0
          (dataMd g cl IC0 Out0 gic0 gout0 γo) -∗
        bkRecParts cfg j Ds γB ((dataMd g cl IC0 Out0 gic0 gout0 γo).at i0).tagOf srvRowShare (some srvRowShare)
          (fun _ => dataMd g cl IC1 Out1 gic1 gout1 γo1) (dataQuJ c cl g γt d J γo1 b j)
          (dataQcJ cfg c cl g γt d J γo1 b j) (dataQrJ c cl g γt d J b j Ds) P W Pk) := by
  iintro #Hmv !> %γB %P0 %W0 %Pk0 %P %W %Pk Hkp #Htag Ho
  simp only [dataMd, dataMdO, BModeF.at, BMode.tagOf, openOutM, bkRecParts, bkRecPartsQ, recClosedAtM]
  icases Ho with ⟨#Hci, ⟨%oc, Hq⟩, -⟩
  iunfold dataQc0 at Hq
  icases Hq with ⟨HW, Hn⟩
  iintro %_
  iexists J
  isplitl [Hn]
  · iapply dataBPathQ
    iframe Htag Hn
  isplitl [HW]
  · iintro %D0 #Hrc %hD0 %_
    iapply dataRen_step cfg c cl g γt d J i0 D γo γB P0 (W0 γB) (Pk0 γB) IC0 Out0 gic0 gout0 b j hb Ds dsn _ hdst hdb
      hDs hidx hIM D0 hD0
    iframe HW Hci Hrc Hmv
  iintro %is Hf -
  have hR := dataRecOpen cfg c cl g γt d J IC1 Out1 gic1 gout1 γo1 b j Ds dsn hnf hdst is
  simp only [dataMd, dataMdO] at hR
  ihave H := hR $$ [Hf Hkp]
  · iframe Hf Hkp
  iapply H

/-- (#92 d4 M′ C2 step 2, 2026-12-10, ledger "#92 d4 M′ C2/C3") **The recovery's bundle at the revival's lent take**
(`dataRecLaw` at the take's token: `bkRecPartsQ` at the store's share `s1 = some ½` of the source's claim, code's
directory `js` and lent part `F`): the rename's update is the lent one (`dataRen_stepL`, given `js = J` by
`bkRecPartsQ`), with the take's mark at `js`; the continuation is `dataRecOpen`. Premises beyond `dataRecLaw`'s: the
member's data directory is the store's (`hdd`), the image's index reaches `j` (`hjD`) and the opened data is below it
(`hDj`). (T+B1, liveinst 2026-12-10) The update's closed data `D0` and its tie go to `dataRen_stepL`'s `hTie`. -/
theorem dataRecLawL (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data) (IC0 IC1 : backend.Data → backend.Data → IProp GF)
    (Out0 Out1 : backend.Data → IProp GF) (gic0 gout0 γo gic1 gout1 γo1 : GName) (b j : w64) (Ds : backend.Data)
    (dsn : GoString) (js : Fs.Ino) (F : Fs.Ino → IProp GF) (x0 : Nat) (hnf : cfg.UnsafeNoFsync' = false)
    (hdst : dataBkPath cfg = child dsn go!"db") (hdd : cfg.DataDir' = c.dd)
    (hdb : d.db = some D) (hDs : dbLive Ds) (hjD : uint.nat j ≤ cl.idx Ds) (hDj : cl.idx D < uint.nat j)
    (hIM : ∀ (D' : backend.Data) (m : MetaCI), metaIs D' m → cl.idx D' = uint.nat m.1) :
    dataKBRen cl Ds ∗ dataTakeRev g x0 j js Ds ⊢ ∀ (γB : BNames) (P0 : BParams)
        (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF),
        dataKp g cl IC1 Out1 gic1 gout1 γo1 -∗
        tagIno γB.db ((dataMd g cl IC0 Out0 gic0 gout0 γo).at i0).tagOf -∗
        openOutM (dataBkPath cfg) γB P0 W0 Pk0 cfg.UnsafeNoFsync' (fun _ => dataQc0 cfg c cl g γt d J i0 D γo) i0
          (dataMd g cl IC0 Out0 gic0 gout0 γo) -∗
        bkRecPartsQ cfg j Ds γB ((dataMd g cl IC0 Out0 gic0 gout0 γo).at i0).tagOf (some (1 : Qp).half) js F
          srvRowShare (some srvRowShare) (fun _ => dataMd g cl IC1 Out1 gic1 gout1 γo1) (dataQuJ c cl g γt d J γo1 b j)
          (dataQcJ cfg c cl g γt d J γo1 b j) (dataQrJ c cl g γt d J b j Ds) P W Pk := by
  iintro ⟨#Hmv, Hmk⟩ %γB %P0 %W0 %Pk0 %P %W %Pk Hkp #Htag Ho
  simp only [dataMd, dataMdO, BModeF.at, BMode.tagOf, openOutM, bkRecPartsQ, recClosedAtM]
  icases Ho with ⟨#Hci, ⟨%oc, Hq⟩, -⟩
  iunfold dataQc0 at Hq
  icases Hq with ⟨HW, Hn⟩
  iexists J
  isplitl [Hn]
  · iapply dataBPathQ
    iframe Htag Hn
  isplitl [HW Hmk]
  · iintro %D0 #Hrc %hD0 %hjs
    subst hjs
    have hsd : config.snapDirOf cfg.DataDir' = config.snapDirOf c.dd := by rw [hdd]
    rw [hsd]
    iapply dataRen_stepL cfg c cl g γt d js i0 D γo γB P0 (W0 γB) (Pk0 γB) IC0 Out0 gic0 gout0 b j Ds dsn F x0 hdst hdb
      hDs hjD hDj hIM D0 hD0
    iframe HW Hci Hrc Hmv Hmk
  iintro %is Hf -
  have hR := dataRecOpen cfg c cl g γt d J IC1 Out1 gic1 gout1 γo1 b j Ds dsn hnf hdst is
  simp only [dataMd, dataMdO] at hR
  ihave H := hR $$ [Hf Hkp]
  · iframe Hf Hkp
  iapply H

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
  simp only [dataMd, dataMdO, BModeF.at, BMode.tagOf, openOutM, dataPathRow]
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
  iexists γB, P, W γB, Pk γB, dataICw g.o IC, dataOutw g.o Out, gic, gout
  iexact Hci

/-- **The path law at the recovered open** (CORE's `∀ is i1, bootPathLaw cfg (QcJ j) i1 (bmJ j Ds is) Qk` at
`Qk := dataRecK`). -/
theorem dataPathLawJ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J : Fs.Ino) (IC1 : backend.Data → backend.Data → IProp GF)
    (Out1 : backend.Data → IProp GF) (gic1 gout1 γo1 : GName) (b j : w64) (i1 : Fs.Ino) :
    ⊢ dataPathLaw cfg (dataQcJ cfg c cl g γt d J γo1 b j) i1 (dataMd g cl IC1 Out1 gic1 gout1 γo1)
        (dataRecK c cl g γt d J γo1 j) := by
  iunfold dataPathLaw
  iintro !> %γB %P %W %Pk Ho #Ht
  simp only [dataMd, dataMdO, BModeF.at, BMode.tagOf, openOutM, dataPathRow]
  icases Ho with ⟨#Hci, ⟨%oc, Hq⟩, -⟩
  iunfold dataQcJ at Hq
  icases Hq with ⟨⟨%Ds, Hw, Hn⟩, -⟩
  imodintro
  isplitl [Hn]
  · iexists J
    iapply dataBPathQ
    iframe Ht Hn
  iunfold dataRecK
  iexists i1, Ds
  iunfold dataKeptK
  iframe Hw
  iunfold bkHandle
  iexists γB, P, W γB, Pk γB, dataICw g.o IC1, dataOutw g.o Out1, gic1, gout1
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
  iunfold dataROpenWS at HW
  icases HW with ⟨HW, #Hsh0⟩
  iunfold dataROpenW at HW
  icases HW with ⟨#Hs, #Hborn, Ha, Hv, -⟩
  ihave #HH : dataH c cl g $$ [Hs]
  · iunfold isDataStore at Hs
    icases Hs with ⟨-, HH⟩
    iexact HH
  imod dataPin_addPk c cl g (γo, i0, g.o) $$ Hl1 HH Hbk with #Hpin
  -- (D9b) the record's token is the body's: the view `(.ropen γo, J, i0)` names it
  imod dataStore_viewStep c cl g γt d (DataPh.ropen γo g.o, J, i0) (DataPh.run true, J, i0)
    iprop(dataPinK g.γpk (γo, i0, g.o) ∗ £ 1) (dataCurOwn g g.o)
    (dataBody_ropen_run c cl g d J i0 γo) $$ Hs Hv Ha [Hl2] Hnc with ⟨Hnc, Hv, Ha, Hco⟩
  · iframe Hpin Hl2
  imodintro
  iframe Hnc
  iunfold dataRunC
  iframe Hs Hborn Ha Hv Hpin Hco

/-- The recovered arm's post: `dataPostRun` at the renamed inode. -/
theorem dataPostRec (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (γo1 : GName) (j : w64) :
    ⊢ dataRecK c cl g γt d J γo1 j -∗ £ 2 -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      ∃ (i1 : Fs.Ino) (Ds : backend.Data), dataRunC c cl g γt (dataRecD d Ds) J i1 γo1 := by
  iintro HK Hlc Hnc
  iunfold dataRecK at HK
  icases HK with ⟨%i1, %Ds, HK⟩
  imod dataPostRun c cl g γt (dataRecD d Ds) J i1 Ds γo1 $$ HK Hlc Hnc with ⟨Hnc, Hr⟩
  imodintro
  iframe Hnc
  iexists i1, Ds
  iexact Hr

/-! ## The bundle -/

/-- **What `specRestartAtM` takes of the backend at the data store** (its pre's backend conjuncts, at `Fx := dataFx`,
`md0 := dataMd … γo`, `Qu0 := dataQu0`, `Qc0 = Qs := dataQc0`, `Kp := dataKp`, `c2 := srvRowShare`, `s2 := some
srvRowShare`, `bmJ := fun _ _ _ => dataMd … γo1`, `QuJ := dataQuJ`, `QcJ := dataQcJ`, `QrJ := dataQrJ` at the WAL
snapshot's pair `j`), in the order of the pre. The revival's take's continuation is `dataRecLaw` at the revived pair. -/
def dataRestartModes (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (clr : Cluster)
    (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data)
    (IC0 IC1 : backend.Data → backend.Data → IProp GF) (Out0 Out1 : backend.Data → IProp GF)
    (gic0 gout0 γo gic1 gout1 γo1 : GName) (b j : w64) (Ds : backend.Data) : IProp GF :=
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
          (fun _ => dataMd g cl IC1 Out1 gic1 gout1 γo1) (dataQuJ c cl g γt d J γo1 b j)
          (dataQcJ cfg c cl g γt d J γo1 b j) (dataQrJ c cl g γt d J b j Ds) P W Pk))

theorem srvRowShare_fracRest : fracRest srvRowShare (some srvRowShare) := by
  simp only [fracRest, srvRowShare]
  exact Qp.half_add_half 1

/-- **The bundle from the client's side** (the instance's assembly): the client's side, the two opens' inputs, the
client's certificate laws over `cl.KBc` and two credits give `dataRestartModes`, at the WAL snapshot's received image
`(j, Ds)` and the store's backend data `D`. -/
theorem dataRestartModes_of (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (clr : Cluster)
    (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data)
    (IC0 IC1 : backend.Data → backend.Data → IProp GF) (Out0 Out1 : backend.Data → IProp GF)
    (gic0 gout0 γo gic1 gout1 γo1 : GName) (b j : w64) (hb : j = b) (Ds : backend.Data)
    (dsn : GoString) (hnf : cfg.UnsafeNoFsync' = false) (hdst : dataBkPath cfg = child dsn go!"db")
    (hdb : d.db = some D) (hDs : dbLive Ds) (hidx : cl.idx Ds = uint.nat j)
    (hIM : ∀ (D' : backend.Data) (m : MetaCI), metaIs D' m → cl.idx D' = uint.nat m.1) :
    dataClientR cfg c cl g γt d J i0 ∗ dataOpenIn g cl IC0 Out0 gic0 gout0 γo ∗
      dataKp g cl IC1 Out1 gic1 gout1 γo1 ∗ dataKBRen cl Ds ∗
      (□ ∀ i : Fs.Ino, bootIcLaw clr (bootP (storage.openLimit cfg)) (.crash i cl.KBc IC0 Out0 gic0 gout0 γo rfl cl.hKBt)) ∗
      (□ ∀ i : Fs.Ino, bootIcLaw clr (bootP (storage.openLimit cfg)) (.crash i cl.KBc IC1 Out1 gic1 gout1 γo1 rfl cl.hKBt)) ∗
      dataUkIn cfg cl g D ⊢
    dataRestartModes cfg clr c cl g γt d J i0 D IC0 IC1 Out0 Out1 gic0 gout0 γo gic1 gout1 γo1 b j Ds := by
  iintro ⟨Hc, Hin, Hkp, #Hmv, #Hl0, #Hl1, Huk⟩
  iunfold dataRestartModes
  ihave #HI0 := dataIcLaw clr (bootP (storage.openLimit cfg)) g cl IC0 Out0 gic0 gout0 γo $$ Hl0
  ihave #HI1 := dataIcLaw clr (bootP (storage.openLimit cfg)) g cl IC1 Out1 gic1 gout1 γo1 $$ Hl1
  ihave #Hst := dataStop cfg c cl g γt d J i0 D γo
  ihave #Hrec := dataRecLaw cfg c cl g γt d J i0 D IC0 IC1 Out0 Out1 gic0 gout0 γo gic1 gout1 γo1 b j hb Ds dsn hnf hdst
    hdb hDs hidx hIM $$ Hmv
  iframe Hkp Hst Hrec HI0
  isplitl [Hc Hin]
  · iunfold dataFx; iframe Hc Hin
  isplitl [Huk]
  · iintro Hfx
    iapply dataOpen0 cfg c cl g γt d J i0 D IC0 Out0 gic0 gout0 γo dsn hnf hdst hdb $$ [Hfx Huk]
    iframe Hfx Huk
  iintro !> %j' %Dj %is %i
  iapply HI1

/-- (D13 (3), n2os, 2026-12-09; approved by the coordinator via the H7 lead, narrowed: no `dataKBRen`) **The client's
image certificate gives the recovery's facts at the image**: a received image at a nonzero index `j` is live and its
data's consistent index is `j` (`dataRecLaw`'s `hDs` and, with the caller's `idx D ≤ j`, its `hidx`). `j ≠ 0`: the
revival's `j` is above the WAL snapshot's index (`bootRevTake`'s `j > i`), and the image at `0` stores no index key
(`encMeta 0 = none`). `dataKBRen` is not the image's to give: the member-level caller builds it with its own floor
(`srvBkRow_renameStep`, `KBStep.lean`:211-234). Witness at dist: `dataImgRec_srvImageM` (`CompLaws.lean`). -/
abbrev dataImgRec.law (cl : DataCl GF) : Prop :=
  ∀ (j : w64) (Dj : backend.Data), j ≠ W64 0 → cl.imgC j Dj ⊢ ⌜dbLive Dj ∧ cl.idx Dj = uint.nat j⌝

/-! ## D13 (2): the revival's take over the data store's snapshot handle -/

/-- (D13 (2), n2os, 2026-12-09) **The data side of a received image's projection**: the client's certificate.
(D26 (b) D3/D4, #92 7609291060, 2026-12-11) The registry fragment `dataRegAt` is gone with the registry `γs`. -/
theorem dataImgG_parts (c : DataN) (cl : DataCl GF) (g : DataG) (j : w64) (D : backend.Data) :
    dataImgG c cl g j D ⊢ cl.imgC j D := by
  iintro Hg
  iunfold dataImgG at Hg
  iexact Hg

/-- ((β′), H7-restcrash 2026-12-09) **A born body's floor, lent out** with a continuation that takes it back (the
pre-birth arms refute the birth certificate `dataBorn`: their lifecycle half is `dataFresh`). (liveinst T1, D-T1.4′,
2026-12-10) With code's half of the take token, given back: the `live j false` arm, whose floor is a live take in
flight (`dataFloorLR`), disagrees with it. -/
theorem dataBody_floor (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) (ph : DataPh) (x0 : Nat) :
    dataBorn c.γf ∗ dataBodyAt c cl g d ph ∗ dataTakeFree g x0 ⊢
      (∃ (x : Nat) (Rc : w64 → Ino → IProp GF), dataFloorT c cl g x Rc ∗
        (dataFloorT c cl g x Rc -∗ dataBodyAt c cl g d ph)) ∗ dataTakeFree g x0 := by
  cases ph with
  | first =>
    simp only [dataBodyAt]
    iintro ⟨Hbo, ⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %w, %h, Hf, -⟩, -⟩
    iunfold dataFresh at Hf
    iunfold dataBorn at Hbo
    icases dghostVar_agree c.γf _ _ _ _ $$ Hf Hbo with %hc
    simp at hc
  | opened =>
    simp only [dataBodyAt]
    iintro ⟨Hbo, ⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, %b, %x, %h, Hf, -⟩, -⟩
    iunfold dataFresh at Hf
    iunfold dataBorn at Hbo
    icases dghostVar_agree c.γf _ _ _ _ $$ Hf Hbo with %hc
    simp at hc
  | moved =>
    simp only [dataBodyAt]
    iintro ⟨Hbo, ⟨%blank, %jd, %cd, %ms, %n, %Dd, %J, %i0, %Dl, %Dc, %b, %x, %h, Hf, -⟩, -⟩
    iunfold dataFresh at Hf
    iunfold dataBorn at Hbo
    icases dghostVar_agree c.γf _ _ _ _ $$ Hf Hbo with %hc
    simp at hc
  | run o =>
    simp only [dataBodyAt]
    iintro ⟨-, ⟨%jd, %J, %i0, %Dl, %Dc, %x, %no, %h, H1, Hx, Hrest⟩, Ht⟩
    isplitr [Ht]
    · iexists x, noRec
      iframe Hx
      iintro Hx
      iexists jd, J, i0, Dl, Dc, x, no
      isplitr; · ipureintro; exact h
      iframe H1 Hx
      iexact Hrest
    iexact Ht
  | ropen γo nn =>
    simp only [dataBodyAt]
    iintro ⟨-, ⟨%jd, %J, %i0, %Dl, %Dc, %x, %h, H1, Hx, Hrest⟩, Ht⟩
    isplitr [Ht]
    · iexists x, noRec
      iframe Hx
      iintro Hx
      iexists jd, J, i0, Dl, Dc, x
      isplitr; · ipureintro; exact h
      iframe H1 Hx
      iexact Hrest
    iexact Ht
  | ren j =>
    simp only [dataBodyAt]
    iintro ⟨-, ⟨%jd, %J, %i0, %is, %Ka, %Kb, %Dn, %Ds, %x, %xr, %er, %h, H1, Hx, Hrest⟩, Ht⟩
    isplitr [Ht]
    · iexists x, (dataRenRec c cl g j is Ds xr er)
      iframe Hx
      iintro Hx
      iexists jd, J, i0, is, Ka, Kb, Dn, Ds, x, xr, er
      isplitr; · ipureintro; exact h
      iframe H1 Hx
      iexact Hrest
    iexact Ht
  | live j dur m =>
    cases dur
    · simp only [dataBodyAt]
      iintro ⟨-, ⟨%jd, %J, %i0, %is, %Dl, %Dc, %Ds, %x, %xs, %xr, %er, %nn, %h, H1, Hx, Hrest⟩, Ht⟩
      iunfold dataFloorLR at Hx
      icases Hx with ⟨-, %n, %x1, %Js, -, -, Hlv, -⟩
      iunfold dataTakeLive at Hlv
      iunfold dataTakeFree at Ht
      icases dghostVar_agree g.γtk _ _ _ _ $$ Hlv Ht with %hag
      simp at hag
    · simp only [dataBodyAt]
      iintro ⟨-, ⟨%jd, %J, %is, %Ds, %x, %h, H1, Hx, Hrest⟩, Ht⟩
      isplitr [Ht]
      · iexists x, noRec
        iframe Hx
        iintro Hx
        iexists jd, J, is, Ds, x
        isplitr; · ipureintro; exact h
        iframe H1 Hx
        iexact Hrest
      iexact Ht

/-- (#92 d4 M′ C2, 2026-12-10) **A born body's durable spine `member/snap`** (persistent, the body kept): the born arms'
root `(c.dd, jd) ∈ c.R` and their spine to the snapshot directory `J` (the pre-birth arms refute `dataBorn`). The take
marks `J`, and A4's `lendRoots_js_eq` gives code's directory `js = J`. -/
theorem dataBody_spine (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) (ph : DataPh) :
    dataBorn c.γf ∗ dataBodyAt c cl g d ph ⊢
      (□ ∃ (jd J : Ino), ⌜(c.dd, jd) ∈ c.R⌝ ∗ osSpineDur jd [go!"member", go!"snap"] J) ∗ dataBodyAt c cl g d ph := by
  cases ph with
  | first =>
    simp only [dataBodyAt]
    iintro ⟨Hbo, ⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %w, %h, Hf, -⟩⟩
    iunfold dataFresh at Hf
    iunfold dataBorn at Hbo
    icases dghostVar_agree c.γf _ _ _ _ $$ Hf Hbo with %hc
    simp at hc
  | opened =>
    simp only [dataBodyAt]
    iintro ⟨Hbo, ⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, %b, %x, %h, Hf, -⟩⟩
    iunfold dataFresh at Hf
    iunfold dataBorn at Hbo
    icases dghostVar_agree c.γf _ _ _ _ $$ Hf Hbo with %hc
    simp at hc
  | moved =>
    simp only [dataBodyAt]
    iintro ⟨Hbo, ⟨%blank, %jd, %cd, %ms, %n, %Dd, %J, %i0, %Dl, %Dc, %b, %x, %h, Hf, -⟩⟩
    iunfold dataFresh at Hf
    iunfold dataBorn at Hbo
    icases dghostVar_agree c.γf _ _ _ _ $$ Hf Hbo with %hc
    simp at hc
  | run o =>
    simp only [dataBodyAt]
    iintro ⟨-, ⟨%jd, %J, %i0, %Dl, %Dc, %x, %no, %h, H1, Hx, #Hsp, Hrest⟩⟩
    isplitr
    · iintro !>; iexists jd, J; iframe Hsp; ipureintro; exact h.2.1
    iexists jd, J, i0, Dl, Dc, x, no
    isplitr; · ipureintro; exact h
    iframe H1 Hx Hsp Hrest
  | ropen γo nn =>
    simp only [dataBodyAt]
    iintro ⟨-, ⟨%jd, %J, %i0, %Dl, %Dc, %x, %h, H1, Hx, #Hsp, Hrest⟩⟩
    isplitr
    · iintro !>; iexists jd, J; iframe Hsp; ipureintro; exact h.2.1
    iexists jd, J, i0, Dl, Dc, x
    isplitr; · ipureintro; exact h
    iframe H1 Hx Hsp Hrest
  | ren j =>
    simp only [dataBodyAt]
    iintro ⟨-, ⟨%jd, %J, %i0, %is, %Ka, %Kb, %Dn, %Ds, %x, %xr, %er, %h, H1, Hx, #Hsp, Hrest⟩⟩
    isplitr
    · iintro !>; iexists jd, J; iframe Hsp; ipureintro; exact h.2.2.1
    iexists jd, J, i0, is, Ka, Kb, Dn, Ds, x, xr, er
    isplitr; · ipureintro; exact h
    iframe H1 Hx Hsp Hrest
  | live j dur m =>
    cases dur
    · simp only [dataBodyAt]
      iintro ⟨-, ⟨%jd, %J, %i0, %is, %Dl, %Dc, %Ds, %x, %xs, %xr, %er, %nn, %h, H1, Hx, #Hsp, Hrest⟩⟩
      isplitr
      · iintro !>; iexists jd, J; iframe Hsp; ipureintro; exact h.2.2.1
      iexists jd, J, i0, is, Dl, Dc, Ds, x, xs, xr, er, nn
      isplitr; · ipureintro; exact h
      iframe H1 Hx Hsp Hrest
    · simp only [dataBodyAt]
      iintro ⟨-, ⟨%jd, %J, %is, %Ds, %x, %h, H1, Hx, #Hsp, Hrest⟩⟩
      isplitr
      · iintro !>; iexists jd, J; iframe Hsp; ipureintro; exact h.2.2.1
      iexists jd, J, is, Ds, x
      isplitr; · ipureintro; exact h
      iframe H1 Hx Hsp Hrest

private theorem snapDirN_sub_noData : (↑snapDirN : CoPset) ⊆ (⊤ : CoPset) \ ↑dataN := by
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => dataN_snapDirN q ⟨hn, hq⟩⟩

private theorem osShN_sub_noData : (↑osShN : CoPset) ⊆ (⊤ : CoPset) \ ↑dataN := by
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => dataN_osShN q ⟨hn, hq⟩⟩

/-- (D13 (2); (β′), H7-restcrash 2026-12-09, ledger "(β′) the take token pins the boot floor"; M′'s lend, #92 d4 C2
2026-12-10, ledger "M′ C2/C3") **The revival's take inside the data store, lent**: a saved image at `j` above the boot
floor `x0` taken from the store's own snapshot directory (`config.snapDirOf c.dd`, `c.γd`), lent: code gets half of the
name's claim with the file's inode only (`snapHeldQ … ½ js (· = i) True`), the store's floor keeps the rest
(`dataLend`). The store's invariant is opened (a born body, `dataBorn`), its spine read (`dataBody_spine`), its floor lent
(`dataBody_floor`) and opened with code's half of the take token (`dataFloorT_open`: the removal counter at most
`x0 + 1 ≤ j`, refuting `j`'s removal); the take (`snapDir_takeQ_mask`, at `⊤ ∖ ↑dataN`) mints the mark at the store's
directory `J` (both halves of the take token updated, one discarded), which is the removal fact `dataRmG c g j`; the
token lent (`snapHeld_lend`); the record's roots are the store's (A4: `osSharedInv_roots`, `osRoots_agree`) and its
directory `js` the store's `J` (`lendRoots_js_eq`, the store's root a clean path: `snapDirOf_joinPath_root`); the floor
closed lent (`dataFloorT_lend`). The image's facts: `dataImgG_parts`. -/
theorem dataSnapTake (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (j : w64) (x0 : Nat)
    (hj : x0 < uint.nat j) :
    ⊢ £ 1 -∗ isDataStore c cl g γt -∗ dataBorn c.γf -∗ walBornG g.γbn -∗
      snapDirInvB (config.snapDirOf c.dd) c.γd (dataImgG c cl g) (dataRmG c g) -∗ snapSaved c.γd j -∗
      dataTakeFree g x0 -∗
      |NC={⊤}=> ∃ (Dj : backend.Data) (js i : Ino), dataTakeRev g x0 j js Dj ∗
        storage.snapHeldQ (snap.snapDBPath (config.snapDirOf c.dd) j) (1 : Qp).half js (fun i' => iprop(⌜i' = i⌝))
          iprop(True) ∗ □ dataImgG c cl g j Dj := by
  iintro Hlc2 #Hst #Hbo #Hbn #Hsb #Hsv Htf Hnc
  iunfold isDataStore at Hst
  icases Hst with ⟨#Hinv, #HH⟩
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  icases Hi with (Hrep | ⟨Hc, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hc
  iunfold dataRep at Hrep
  icases Hrep with ⟨%d, Ha, %ph, Hb⟩
  icases dataBody_spine c cl g d ph $$ [Hb] with ⟨#Hsp, Hb⟩
  · iframe Hbo; iexact Hb
  icases Hsp with ⟨%jd, %J, %hjd, #Hsp⟩
  icases dataBody_floor c cl g d ph x0 $$ [Hb Htf] with ⟨⟨%x, %Rc, Hx, Hback⟩, Htf⟩
  · isplitr [Hb Htf]; · iexact Hbo
    isplitl [Hb]; · iexact Hb
    iexact Htf
  icases dataFloorT_open c cl g x x0 Rc $$ [Hx Htf] with ⟨Hix, %hx, ⟨%n, Hn, %hn, Hreg⟩, Ht1, Ht2⟩
  · iframe Hx Htf
  -- the take, its update minting the mark at the store's directory `J`
  imod snapDir_takeQ_mask ((⊤ : CoPset) \ ↑dataN) snapDirN_sub_noData (config.snapDirOf c.dd) c.γd
      (dataImgG c cl g) (dataRmG c g) j
      iprop(monoNatAuthOwn c.γrm 1 n ∗ dataLiveReg g n none ∗ dataTakeFree g x0 ∗ dataTakeFree g x0)
      iprop(True) (fun D => iprop(monoNatAuthOwn c.γrm 1 n ∗ dataLiveReg g n (some j) ∗ dataTakeRev g x0 j J D ∗
        dataTakeRev g x0 j J D))
      $$ Hlc2 Hsb Hsv [Hn Hreg Ht1 Ht2] [] [] Hnc with ⟨Hnc, %Dj, ⟨Hn, Hreg, Hfr, Hmk⟩, Hheld, #Himg⟩
  · iframe Hn Hreg Ht1 Ht2
  · iintro ⟨Hn, Hreg, Ht1, -⟩ Hrm
    iunfold dataRmG at Hrm
    icases Hrm with ⟨-, (Hrm | ⟨%Js, %Dm, Hm⟩ | #Hl)⟩
    rotate_right
    · -- an earlier live take's mark at `j`: the registry has the counter past it, above the floor's bound
      icases dataLiveReg_mark g n none j $$ [Hreg Hl] with ⟨-, %hr⟩
      · isplitl [Hreg]
        · iexact Hreg
        · iexact Hl
      rcases hr with hr | hr
      · cases hr
      · exfalso; omega
    · icases monoNatLbOwn_valid c.γrm 1 n (uint.nat j + 1) $$ Hn Hrm with %hv
      exfalso; omega
    · iunfold dataTakeMark at Hm
      icases Hm with ⟨%x1, Hm⟩
      iunfold dataTakeFree at Ht1
      icases dghostVar_agree g.γtk _ _ _ _ $$ Hm Ht1 with %hag
      simp at hag
  · iintro %D ⟨Hn, Hreg, Ht1, Ht2⟩ #Himg
    -- (Option U) the revival's take registered (its removal fact is the live-take mark) and the token at the take's
    -- value in two owned halves, the revival's ticket
    imod dataLiveReg_insert g n j (by omega) $$ Hreg with ⟨Hreg, #Hlm⟩
    iunfold dataTakeFree at Ht1 Ht2
    imod dghostVar_update_halves ((some (uint.nat j, J, D), x0, none) : DataTk) g.γtk _ _ $$ Ht1 Ht2
      with ⟨Ht1, Ht2⟩
    imodintro
    isplitr; · itrivial
    iframe Hn Hreg
    isplitl [Ht1 Ht2]; · iunfold dataTakeRev; iframe Ht1 Ht2
    iintro !>
    iunfold dataRmG
    iframe Hbn
    iright; iright; iexact Hlm
  -- the token lent: code's half, the store's record
  imod storage.snapHeld_lend _ _ _ $$ Hheld with ⟨%js, %i, Hcode, Hrec⟩
  rcases hfs : theFs GF with _ | cf
  · isimp only [onFs_none hfs] at Hrec
    iexfalso; iexact Hrec
  haveI hne : FsNoErrAll := fsNoErrOf hfs
  isimp only [onFs_eq] at Hrec
  icases Hrec with ⟨%R, %dr, %b, %h, %hp, #Hsi, #Hp, Hnm, #Hnc0, Hf⟩
  obtain ⟨hpd, hb, hhb⟩ := hp
  rw [bootSnap.snapDBPath_child] at hpd
  obtain ⟨rfl, rfl⟩ := snapCrash.child_inj hb (snap.snapDBName_nameOk j) hpd.symm
  -- the record's roots are the store's (A4), its directory the store's `J`
  iunfold dataH at HH
  icases HH with ⟨#Hsc, -⟩
  imod osSharedInv_roots R ((⊤ : CoPset) \ ↑dataN) osShN_sub_noData $$ Hsi with #Hr
  imod osSharedInv_roots c.R ((⊤ : CoPset) \ ↑dataN) osShN_sub_noData $$ Hsc with #Hrc
  icases osRoots_agree R c.R $$ Hr Hrc with %hR
  subst hR
  imod osSharedInv_rootsOk c.R osShN_sub_noData $$ Hsc with %hRok
  have hsdj := snapDirOf_joinPath_root hRok hjd
  ihave #Hp' : iprop(osPathS c.R (joinPath c.dd [go!"member", go!"snap"]) DFrac.discard js) $$ []
  · rw [← hsdj]; iexact Hp
  have hcs : ∀ x ∈ [go!"member", go!"snap"], NameOk x := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  ihave %hjs := lendRoots_js_eq c.R c.R c.dd [go!"member", go!"snap"] DFrac.discard jd js J hRok hjd hcs
    $$ Hrc Hp' Hrc Hsp
  subst hjs
  -- the record, the floor closed lent
  ihave Hl : iprop(dataLend c cl g j js Dj) $$ [Hnm Hf]
  · iunfold dataLend
    isplitr; · ipureintro; exact ⟨_, hfs⟩
    iexists snap.snapDBName j, h, i
    isplitr; · ipureintro; exact ⟨bootSnap.snapDBPath_child _ _, hb, hhb⟩
    iframe Hp Hnm Hnc0 Hf Himg
  ihave Hx := dataFloorT_revLend c cl g x n x0 Rc j js Dj hn $$ [Hix Hn Hfr Hreg Hl]
  · iframe Hix Hn Hfr Hreg Hl
  imod Hclose $$ [Ha Hx Hback] with -
  · inext
    ileft
    iunfold dataRep
    iexists d
    iframe Ha
    iexists ph
    iapply Hback $$ Hx
  imodintro
  iframe Hnc
  iexists Dj, js, i
  iframe Hmk Hcode Himg

end modes

end Robust
end EtcdGrove
end Perennial
