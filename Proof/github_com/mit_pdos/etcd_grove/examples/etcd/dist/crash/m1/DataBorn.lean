/- Lean-first (no Rocq counterpart).

**The born data store: its sub-states' arms and the code's handle at a restart** (K3 rows D1, D8-D10; I-B, I-L, I-S,
I-F; the (a) step of D1's plan, kveq HANDOFF "2026-12-12 (late)"). The representation `ImgR.Specs.dataOpen` gives at an
image (`DS`, `tokD`, `CodeD`), which `bootstrapBackend(cfg, true)` (D1, `bootstrap.go:322-381` with `recoverSnapshot`,
`:525-583`) steps through and whose crash law (`ImgR.dataCrash`, `dataStoreA_crash.spec`) holds at every sub-state.
Built from the skeleton's primitives only (crash-dev v2: no overlay ghost -- no lifecycle, floor tokens, payload pair or
tie constants of `Robust.dataBodyAt`):

* `RestDB` (`DataURestD.lean`): the directory at rest, the body's content before the open;
* the crash-mode open's record `bkRecAt` (`backend/InvNew.lean`), from `newFileM`'s commit to the open's return
  (`bkRecAt_crash`);
* the rename's name state `Robust.dataRenName` (the name `db`, the old file or the image after a crash, `durOldNew`) and
  its source's committed record `bornRenSrc` (`dataRenRec` without the overlay);
* `dataRunB` (`DataURunBCrash.lean`): the open backend's commit invariant (`runB_crash`).

The arms (`BornPh`):
* `rest` -- `RestDB` at the provenance `d.prov` and the payload at the durable data `(D, D)` (what the crash-mode
  `Open`'s update takes from the store with the file, `newFileM`);
* `ropen` -- `RestDB`'s rows with the file lent to the open's record (`bkRecAt` at the payload, its crashed side's token,
  two later credits): `OpenBackend` in flight (`bootstrap.go:330`, `storage/backend.go:52`), and the second open after
  the recovery's rename (`storage/backend.go:77`);
* `ren j` -- the recovery's rename of `<j>.snap.db` onto `db` (`RecoverSnapshotBackend` → `OpenSnapshotBackend`,
  `storage/backend.go:62-77`): the old backend closed (`oldbe.Close()`, `:68`) with its durable file, the image's file,
  the rename's pair promise on `db` and its source's record, both data's payloads;
* `run` -- `dataRunB` at the payload: the open backend's commit invariant.

The payload `dsKBF` (I-L, I-S) is D10's `dsKB` with the **backend's durable-index floor** `γf`: the authority of the
floor whose lower bounds are the snapshot records' certificates `ImgR.SD L γd γf` (the instance `realSD`,
`srvSnapSd γd γf`'s second disjunct), at most the stored index of both data. The crash law turns a record's
certificate into `dbOK` (`MOk`'s), so the authority must be where a crash finds it beside the data it bounds: in the
payload (as the server's `srvKB`, `BackendKeep.lean`), not in code's handle.

The store's invariant `dataStoreB` (`DS`) holds the abstract state's half (`dataAbsU γd ½`, the member invariant holds
the other), the view's half at the sub-state (`g.γv`, code holds the other in `CodeDB`), and the body; its crashed side
takes the token `g.γt` (`tokD`). Its names `g` are carried by `γf` (`gnAtB`, as `DataGU`'s by `γd`): `dataOpen`
allocates the floor at a name that encodes them, so `DS` and `CodeD`, indexed by `γd γf`, agree on them.

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURunBCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.DataStoreKB

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend

/-! ## The sub-states and the names -/

/-- **The born store's sub-states** (I-B; see the module docstring). -/
inductive BornPh where
  | rest
  | ropen
  | ren (j : Nat)
  | run

/-- The sub-state's code (`ren j` at the odd numbers). -/
def BornPh.code : BornPh → Nat
  | .rest => 0
  | .ropen => 2
  | .run => 4
  | .ren j => 2 * j + 1

theorem BornPh.code_inj {p q : BornPh} (h : p.code = q.code) : p = q := by
  cases p <;> cases q <;> simp only [BornPh.code] at h <;> first | rfl | omega | (congr 1; omega)

noncomputable instance BornPh.countable : Pos.Countable BornPh :=
  .ofInjective (fun p => Pos.Countable.encode p.code) (fun _ _ h => BornPh.code_inj (Pos.encode_inj h))

/-- **A born store generation's ghost names** (I-B): the store invariant's crashed-side token `γt` (`tokD`) and the
view `γv` (a `BornPh`, halves: the body's and code's, so a code step knows the body's sub-state). -/
structure DataGB where
  γt : GName
  γv : GName

/-- The names' code (a natural number, injective). -/
def DataGB.code (g : DataGB) : Nat := (Pos.Countable.encode [g.γt, g.γv]).toNat

theorem DataGB.code_inj {g g' : DataGB} (h : g.code = g'.code) : g = g' := by
  have h' := Pos.encode_inj (Pos.Pos_toNat_inj h)
  cases g; cases g'; simp_all

/-- **`γf` carries the born generation's names `g`** (as `gnAt` for `DataGU` at `γd`). -/
def gnAtB (g : DataGB) (γf : GName) : Prop := ∃ k, γf = gnEnc g.code k

theorem gnAtB_agree {g g' : DataGB} {γf : GName} (h : gnAtB g γf) (h' : gnAtB g' γf) : g = g' := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨k', hk⟩ := h'
  exact DataGB.code_inj (gnEnc_inj k k' _ _ hk).2

theorem gnAtB_infinite (g : DataGB) : PredInfinite (gnAtB g) := by
  intro xs
  refine ⟨gnEnc g.code (xs.foldr max 0 + 1), ⟨_, rfl⟩, fun hm => ?_⟩
  have h1 := foldr_max_ge xs _ hm
  have h2 := gnEnc_ge g.code (xs.foldr max 0 + 1)
  omega

/-- The born store invariant's namespace. -/
def dataBN : Namespace := nroot .@ "etcd_data_born"

/-! ## The payload -/

section payload
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The backend's durable-index floor** (I-S; the records' certificates' second disjunct, `srvSnapSd`'s
`monoNatLbOwn γf j`): its authority at `f`, at most the stored index of `Dl` and of `Dn`. -/
def bornFloor (γf : GName) (Dl Dn : backend.Data) : IProp GF :=
  iprop(∃ f : Nat, monoNatAuthOwn γf 1 f ∗ ⌜f ≤ uint.nat (metaIdx Dl) ∧ f ≤ uint.nat (metaIdx Dn)⌝)

instance bornFloor_timeless (γf : GName) (Dl Dn : backend.Data) : Timeless (bornFloor (GF := GF) γf Dl Dn) := by
  unfold bornFloor; infer_instance

/-- **The born store's payload** (I-L, I-S): D10's `dsKB` (the data images of a committed bound, the stored index not
decreasing, their certificates at the provenance `r`) with the floor `γf` (see the module docstring). -/
def dsKBF (c : DataNU) (γf : GName) (r : Option Nat) (Dl Dn : backend.Data) : IProp GF :=
  iprop(dsKB (Conf := c.Conf) (confAt := c.confAt) c.γ r c.confOf Dl Dn ∗ bornFloor γf Dl Dn)

/-- **The payload's data are past the first start's boot window** (I-L; `dataRunB`'s law, ledger 2026-12-12
c8397ab880): both data's certificates strict (`dbCertS`). -/
def dsKBStrict (c : DataNU) (KB : backend.Data → backend.Data → IProp GF) (r : Option Nat) : IProp GF :=
  iprop(□ (∀ (Dl Dn : backend.Data), KB Dl Dn -∗ KB Dl Dn ∗ dbCertS c.γ r Dl ∗ dbCertS c.γ r Dn))

end payload

/-! ## The arms -/

section arms
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The rename's source, committed** (I-S; `os.Rename(<j>.snap.db, db)`, `storage/backend.go:70`): `dataRenRec`
without the overlay. The source's name `b` of the snapshot directory `js` named the image's file `is`; the rename's
entry `er`, logged at `xr`, deletes it. The body holds half of the source's claim at the rename's history (the rename's
caller the other), and the source's crash promise before it (`durNamed is`): with `Robust.dataRenName`'s pair promise
on `db` (the same `xr`, `er`), a crash keeps or loses the rename whole. -/
def bornRenSrc (c : DataNU) (L : GooseLocalGS GF) (j : Nat) (js is : Ino) (xr : Nat) (er : Fs.LogEntry) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∃ (k : w64) (b : GoString) (h : NamesH),
    ⌜uint.nat k = j ∧ snap.snapDBPath (config.snapDirOf c.dd) k = child (config.snapDirOf c.dd) b ∧ NameOk b ∧
      h.cur !! b = some (.file is) ∧ er.op.Writes js b⌝ ∗
    osNames js (.only [b]) (DFrac.own (1 : Qp).half) (h.log xr er (GMap.delete b h.cur)) ∗
    nameCrash h js b (durNamed is))

/-- **The born store's body at the abstract state `d`, in the sub-state `ph`** (I-B, I-L, I-S, I-F; see the module
docstring). In `ropen` and `run`, `d` is the state at the open (S2): the backend's commits move only the payload, in
the record or the commit invariant. The payload is at the provenance `d.prov` (`WDOk`'s; ledger route (i)). -/
def dataBodyB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γf : GName) (d : DA) : BornPh → IProp GF
  | .rest => iprop(RestDB c img eqD d.prov L d ∗
      ∃ D : backend.Data, ⌜d.db = some D⌝ ∗ (letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; dsKBF c γf d.prov D D))
  | .ropen =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
      iprop(⌜d.pend = .none ∧ d.ren = .none⌝ ∗
        (∃ (R : Roots) (jd jm js i0 : Ino) (hd hm hs : NamesH) (D : backend.Data) (M : GMap w64 backend.Data)
            (E : GMap w64 Unit) (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF)
            (gic gout γo : GName) (P : BParams) (W Pk : BNames → IProp GF),
          ⌜(c.dd, jd) ∈ R ∧ namesSettled jd hd ∧ namesSettled jm hm ∧ namesSettled js hs ∧ dataLeftNamesU jd jm hd hm ∧
            d.db = some D ∧ hs.cur !! go!"db" = some (.file i0) ∧
            (∀ (j : Nat) (D' : backend.Data), d.snaps !! j = some D' →
              ∃ (k : w64) (D'' : backend.Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D') ∧
            ∀ k : w64, E !! k ≠ none → M !! k ≠ none → d.snaps !! uint.nat k ≠ none⌝ ∗
          osSpineDur jd [go!"member"] jm ∗ osSpineDur jm [go!"snap"] js ∗ osSpineDur jd [go!"member", go!"snap"] js ∗
          osNames (L := Robust.atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd ∗ touchLeft hd ∗
          osNames (L := Robust.atCtxD L) jm (.except [go!"snap"]) (DFrac.own 1) hm ∗ touchLeft hm ∗
          Robust.dataSnapCall L (c.toN R) ∗
          osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own 1) hs ∗
          bkRecAt i0 D (dsKBF c γf d.prov) IC Out gic gout γo P W Pk ∗ token γo ∗ £ 1 ∗ £ 1 ∗
          □ (∀ D0 : backend.Data, ⌜d.db = some D0⌝ → monoNatLbOwn γf (uint.nat (metaIdx D0))) ∗
          dsKBStrict c (dsKBF c γf d.prov) d.prov ∗
          snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd (img L) (bornRmD d) M E ∗
          dataRootU c L R) ∗
        idPfxInv c.gen c.pfx)
  | .ren j =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
      iprop(∃ (Dn Ds : backend.Data), ⌜d.pend = .none ∧ d.ren = some j ∧ d.db = some Dn ∧ d.snaps !! j = some Ds ∧
          uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx Ds)⌝ ∗
        (∃ (R : Roots) (jd jm js i0 is : Ino) (hd hm : NamesH) (xr : Nat) (er : Fs.LogEntry)
            (M : GMap w64 backend.Data) (E : GMap w64 Unit) (Dl : backend.Data),
          ⌜(c.dd, jd) ∈ R ∧ namesSettled jd hd ∧ namesSettled jm hm ∧ dataLeftNamesU jd jm hd hm ∧
            (∀ (k : w64), uint.nat k = j → M !! k = none) ∧
            (∀ (j' : Nat) (D' : backend.Data), j' ≠ j → d.snaps !! j' = some D' →
              ∃ (k : w64) (D'' : backend.Data), uint.nat k = j' ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D') ∧
            ∀ k : w64, E !! k ≠ none → M !! k ≠ none → d.snaps !! uint.nat k ≠ none⌝ ∗
          osSpineDur jd [go!"member"] jm ∗ osSpineDur jm [go!"snap"] js ∗ osSpineDur jd [go!"member", go!"snap"] js ∗
          osNames (L := Robust.atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd ∗ touchLeft hd ∗
          osNames (L := Robust.atCtxD L) jm (.except [go!"snap"]) (DFrac.own 1) hm ∗ touchLeft hm ∗
          Robust.dataSnapCall L (c.toN R) ∗
          Robust.dataRenName js i0 is xr er ∗ bornRenSrc c L j js is xr er ∗
          bbolt.fileHoldsMDurC i0 Dn ∗ bbolt.fileHoldsMDurC is Ds ∗
          dsKBF c γf d.prov Dl Dn ∗ dbCertS c.γ d.prov Dn ∗
          dsKB (Conf := c.Conf) (confAt := c.confAt) c.γ (some j) c.confOf Ds Ds ∗ dbCertS c.γ (some j) Ds ∗
          (∃ k : w64, ⌜uint.nat k = j⌝ ∗ □ img L k Ds) ∗
          snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd (img L) (bornRmD d) M E ∗
          dataRootU c L R) ∗
        idPfxInv c.gen c.pfx)
  | .run => iprop(∃ (Rm : w64 → IProp GF) (U : IProp GF),
      dataRunB c img d.prov L d (letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; dsKBF c γf d.prov) Rm U ∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
        iprop(□ (∀ D0 : backend.Data, ⌜d.db = some D0⌝ → monoNatLbOwn γf (uint.nat (metaIdx D0))))))

/-- **The born store's representation** (I-B): the abstract state's half at `γd` (the member invariant holds the
other), the view's half at the sub-state, and the body there. -/
def dataRepB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∃ d : DA, dataAbsU γd (1 : Qp).half d ∗ ∃ ph : BornPh, ghostVar g.γv (1 : Qp).half ph ∗
    dataBodyB c img eqD L γf d ph)

/-- **The born store's invariant** (`ImgR.Specs.dataOpen`'s `DS`; persistent; I-B): the representation, or the crashed
side with the token `g.γt` (`tokD`; the crash law spends it closing the invariant); the names carried by the floor's name
(`gnAtB`); the file system's configuration and the data directory's length bound (the crash lemmas' `hfs`, `hdf`: the
deployment's, as `dataStoreInvU`'s). -/
def dataStoreB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(inv dataBN iprop(dataRepB c img eqD L g γd γf ∨
      (crashed (hC := (Robust.atCtxD L).goose_crashGS) ∗ token g.γt)) ∗
    ⌜gnAtB g γf ∧ (∃ cx, theFs GF = some cx) ∧ DirFits c.dd⌝)

instance dataStoreB_persistent (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName) :
    Persistent (dataStoreB (G := G) c img eqD L g γd γf) := by
  unfold dataStoreB; infer_instance

/-- **The store's token** (`ImgR.Specs.dataOpen`'s `tokD`; I-B): the invariant's crashed side's. -/
def dataTokB (L : GooseLocalGS GF) (g : DataGB) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  token g.γt

/-- **`CodeD` at a restart** (codeDR; I-B; `ImgR.CodeD L γd γf`, what `bootstrapBackend(cfg, true)` takes, D1): the
born store at the names `γf` carries, and code's half of the view at `rest`. The data directory at rest is the body's
(`rest`'s `RestDB`): the crash law reaches it there, and the crash-mode `Open` takes the file from it through the
invariant at its commit point (`newFileM`'s update; `os.OpenFile`'s `osCrOwn … none`: the whole claim the update's). The
abstract state's other half is the member invariant's (`memberInvU`), not code's. -/
def CodeDB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∃ g : DataGB, dataStoreB c img eqD L g γd γf ∗ ghostVar g.γv (1 : Qp).half BornPh.rest)

end arms

end Skel
end etcd_dist
end EtcdGrove
end Perennial
