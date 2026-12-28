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

/-- **The client's witness of an open in flight**: the store, the abstract state's half, the view's half at
`(.ropen γo n, J, i0)` (D9, D9b), the open's record pinned at `(i0, D, γo, n)`. (liveinst T1) At the open's names `n`:
a restart's opens at the generation's `g.o`, a live install's at its new open's. -/
def dataROpenW (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data)
    (γo : GName) (n : DataO) : IProp GF :=
  iprop(isDataStore c cl g γt ∗ dataBorn c.γf ∗ ghostVar g.γa (1 : Qp).half d ∗ dataView g (.ropen γo n, J, i0) ∗
    dataPinK g.γpr (i0, D, γo, n) ∗ ⌜d.pend = none ∨ d.pend = d.db⌝)

/-- **The recovery's caller resource** (`specRestartAtM`'s `Kp`): the second open's inputs (its token `γo1`, credits,
laws, saved predicates), and two credits for the rename's step into `ren j`. -/
def dataKp (g : DataG) (cl : DataCl GF) (IC1 : backend.Data → backend.Data → IProp GF)
    (Out1 : backend.Data → IProp GF) (gic1 gout1 γo1 : GName) : IProp GF :=
  iprop(dataOpenIn g cl IC1 Out1 gic1 gout1 γo1 ∗ £ 2)

/-- **The recovery's abstract state** after the rename of `<j>.snap.db` at the image's data `Ds` (`dataRecoverAbs`). -/
def dataRecD (d : DataAbs) (Ds : backend.Data) : DataAbs := dataRecoverAbs d Ds

/-- **What the path law leaves beside the path row, the kept open** (CORE's `bootPathLaw`'s `Qk` at the first open):
the witness of the open in flight and the open's commit invariant as the registry's handle (`bkHandle`, from
`openOutM`'s `cmtInvKc`, persistent), for the post's step to `run true`. -/
def dataKeptK (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data)
    (γo : GName) : IProp GF :=
  iprop(dataROpenW c cl g γt d J i0 D γo g.o ∗ bkHandle c cl g (γo, i0, g.o))

/-- **`dataKeptK` for the recovered open** (`Qk` at the snapshot open: fixed before the renamed inode `i1` is known, so
`i1` and the image's data are bound). -/
def dataRecK (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J : Fs.Ino) (γo1 : GName) (j : w64) :
    IProp GF :=
  iprop(∃ (i1 : Fs.Ino) (Ds : backend.Data), dataKeptK c cl g γt (dataRecD d Ds) J i1 Ds γo1)

/-! ## The sketch's steps (n2os's sketch, #92 7560340064, over D8/D9's view) -/

/-! ## The laws -/

/-- **`dataKBStep.law`**: the payload's step and sync laws over `dataKB`, from the client's over `cl.KBc`. (D10,
H7-D10e 2026-12-09, ledger "D10") A theorem, `dataKBStep_holds`: `dataKB` holds `γdb` whole (the body none while an
open is current), and its tie to the open's constants (`dataKBTie`) is re-proved at the new pair from the client's
order `cl.KBord`. Was a gap (D9) while the body held half of `γdb`. -/
abbrev dataKBStep.law (o : DataO) (cl : DataCl GF) (IC : backend.Data → backend.Data → IProp GF)
    (Out : backend.Data → IProp GF) : Prop :=
  kbStepI (GF := GF) cl.KBc IC ∗ kbSyncI cl.KBc Out ⊢
    kbStepI (dataKB o cl) (dataICw o IC) ∗ kbSyncI (dataKB o cl) (dataOutw o Out)

theorem threeQuarters_half' : Qp.threeQuarters = (1 : Qp).half + Qp.quarter :=
  Subtype.ext (by simp only [Qp.val_half, Qp.val_one, Qp.val_add, Qp.val_quarter, Qp.val_threeQuarters]; grind)

/-- The path side's half of the generation's inode (the crash-mode open's output, `openOutM`) and code's half of the
claim give the record's path row (`crashK.srvBPathQ_of_open0`; the other quarter of the inode, the store's share's, is
left). -/
theorem dataBPathQ (γd : VDB) (path : GoString) (i0 J : Fs.Ino) :
    inoCur (GF := GF) γd (1 : Qp).half.half i0 ∗ onFs (nameAtFQJ path srvRowShare i0 J) ⊢
      bPathQ γd path srvRowShare J := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [bPathQ, onFs_none hfs]
    iintro ⟨-, H⟩
    iexact H
  simp only [bPathQ, onFs_some hfs]
  iintro ⟨Hi, Hn⟩
  iexists i0
  iframe Hn
  rw [show srvRowShare = (1 : Qp).half from rfl]
  iexact Hi

/-! ## The recovery (`ropen → ren j → run false → ropen`) -/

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

/-! ## The bundle -/

theorem srvRowShare_fracRest : fracRest srvRowShare (some srvRowShare) := by
  simp only [fracRest, srvRowShare]
  exact Qp.half_add_half 1

/-- (D13 (3), n2os, 2026-12-09; approved by the coordinator via the H7 lead, narrowed: no `dataKBRen`) **The client's
image certificate gives the recovery's facts at the image**: a received image at a nonzero index `j` is live and its
data's consistent index is `j` (`dataRecLaw`'s `hDs` and, with the caller's `idx D ≤ j`, its `hidx`). `j ≠ 0`: the
revival's `j` is above the WAL snapshot's index (`bootRevTake`'s `j > i`), and the image at `0` stores no index key
(`encMeta 0 = none`). `dataKBRen` is not the image's to give: the member-level caller builds it with its own floor
(`srvBkRow_renameStep`, `KBStep.lean`:211-234). Witness at dist: `dataImgRec_srvImageM` (`CompLaws.lean`). -/
abbrev dataImgRec.law (cl : DataCl GF) : Prop :=
  ∀ (j : w64) (Dj : backend.Data), j ≠ W64 0 → cl.imgC j Dj ⊢ ⌜dbLive Dj ∧ cl.idx Dj = uint.nat j⌝

/-! ## D13 (2): the revival's take over the data store's snapshot handle -/

end modes

end Robust
end EtcdGrove
end Perennial
