/- Lean-first (no Rocq counterpart).

**The born data store: its sub-states' arms and the code's handle at a restart** (K3 rows D1, D8-D10; I-B, I-L, I-S,
I-F; the (a) step of D1's plan, kveq HANDOFF "2026-12-12 (late)"). The representation `ImgR.Specs.dataOpen` gives at an
image (`DS`, `tokD`, `CodeD`), which `bootstrapBackend(cfg, true)` (D1, `bootstrap.go:322-381` with `recoverSnapshot`,
`:525-583`) steps through and whose crash law (`ImgR.dataCrash`, `dataStoreA_crash.spec`) holds at every sub-state.
Built from the skeleton's primitives only (crash-dev v2: no overlay ghost -- no lifecycle, floor tokens, payload pair or
tie constants of `Robust.dataBodyAt`):

* `RestDB` (`DataURestW.lean`: `RestDBR` at the removal law `rmLawW w d` beside the WAL `w`): the directory at rest, the
  body's content before the open (where the removal row takes its live form `rmLiveB γf WLb`);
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

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornStage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRawSaved
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalPinF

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
  | rest (v : Option (Ino × NamesH × NamesH)) (p : Option ProbeW) (k : Option LinkW := none)
      (s : Option (Ino × NamesH) := none) (hard : Bool := false)
  | ropen (js : Ino) (γo γc : GName) (odb : Option backend.Data) (owner : Option GName := none)
  | ren (j : Nat)
  /-- (ledger "the live install's lend", data-r5 lead 4; I-S, I-F/I-B) at the live install in flight `x` (the image a
  live take lent, `none` when none) and the member-directory probe `probe` (codex-1's W06): one arm, its install row
  (`lendBB`) and the taken-index row (`takeRowB`) indexed by `x`, its member row (`runMemberRest`) by `probe`; (ledger
  "P2", data-r5 lead 6; I-S) the take's ceiling `u`, the floor at most `u` (`floorCeilB`), and below the install in
  flight (`x = some j → u < j`): code's half names it, so a take of `j` with `u < j` (code's `appliedi < j`) keeps the
  floor below `j` until the rename's durable completion raises it to `j`. (Ledger "the running backend's pin in the
  view", data-r5 lead 8; I-S, I-B) the running backend's pin `r = (γt, i0, prov, γc)`: the arm's registry entry is at
  `r`, so code's half names the backend whose commit invariant its ticket reads (`bornRunCode`'s `runHB … r`) and whose
  cap the arm's floor row moves (`floorCeilB γf r.2.2.2 u`). The logged bit agrees with the journal at the taken index. The optional owner identifies the timer's live right. -/
  | running (x : Option w64) (probe : Option (Ino × NamesH)) (u : Nat) (r : GName × Ino × Option Nat × GName)
      (logged : Bool := false) (owner : Option GName := none) (mode : Option GName := none)

/-- I-F/I-B/I-S. The ordinary running view at the ceiling `u` and the running backend's pin `r`: no install in flight,
outside a member-directory probe. -/
abbrev BornPh.run (u : Nat) (r : GName × Ino × Option Nat × GName) : BornPh := .running none none u r

/-- The sub-state's code (odd for rename, disjoint even progressions for rest, open and run). -/
def BornPh.code : BornPh → Nat
  | .rest v p k s hd => 4 * (1 + (Pos.Countable.encode (v, p, k, s, hd)).toNat)
  | .ropen js γo γc odb owner => 2 + 8 * (Pos.Countable.encode (js, γo, γc, odb, owner)).toNat
  | .running x p u r logged owner mode => 6 + 8 * (Pos.Countable.encode (x, p, u, r, logged, owner, mode)).toNat
  | .ren j => 2 * j + 1

theorem BornPh.code_inj {p q : BornPh} (h : p.code = q.code) : p = q := by
  cases p <;> cases q <;> simp only [BornPh.code] at h
  case rest.rest v p k s hd v' p' k' s' hd' =>
    have e : (Pos.Countable.encode (v, p, k, s, hd)).toNat = (Pos.Countable.encode (v', p', k', s', hd')).toNat := by omega
    have h := Pos.encode_inj (Pos.Pos_toNat_inj e)
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; rfl
  case ropen.ropen x p u r o x' p' u' r' o' =>
    have e : (Pos.Countable.encode (x, p, u, r, o)).toNat = (Pos.Countable.encode (x', p', u', r', o')).toNat := by omega
    have h := Pos.encode_inj (Pos.Pos_toNat_inj e)
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; rfl
  case running.running x p u r z o m x' p' u' r' z' o' m' =>
    have e : (Pos.Countable.encode (x, p, u, r, z, o, m)).toNat = (Pos.Countable.encode (x', p', u', r', z', o', m')).toNat := by omega
    have h := Pos.encode_inj (Pos.Pos_toNat_inj e)
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; rfl
  all_goals first | rfl | omega | (congr 1; omega)

noncomputable instance BornPh.countable : Pos.Countable BornPh :=
  .ofInjective (fun p => Pos.Countable.encode p.code) (fun _ _ h => BornPh.code_inj (Pos.encode_inj h))

/-- (ledger "the live install's lend", data-r5 lead 4; I-S) **The live install in flight at a sub-state**: `run x`'s
`x`, none elsewhere. -/
def BornPh.inst : BornPh → Option w64
  | .running x _ _ _ _ _ _ => x
  | _ => none

/-- **A born store generation's ghost names** (I-B): the store invariant's crashed-side token `γt` (`tokD`), the
view `γv` (a `BornPh`, halves: the body's and code's, so a code step knows the body's sub-state), and (β, ledger
dcfe8e551e) the handles' names: the pins of the machine's roots `γR` and of the snapshot files at the open `γM` (their
handles in `restHB`), and the registries of the image certificates `γI`, the crash-mode opens' records `γO` and the
running backends' handles `γK` (`dataHBB`), and (G5 shape (B), ledger 3c2c6399c1c, step 2) the boot pin's ghost
variable `γB` (`walBootPin`, `skel/WalBootPin.lean`: the at-rest WAL `dataOpen` found), and (ledger 42423a0f48c) the
data's one-way boot-window bit `γb` (`bootClosed`, `skel/DbCert.lean`; its authority in `dataRepB`), and (Data/K1 step
4, ledger fdcd861410f; I-F) the `Finalize` token `γpf` (`preFinB`: the born instance of the facade's `preFinU`). -/
structure DataGB where
  γt : GName
  γv : GName
  γR : GName
  γM : GName
  γI : GName
  γO : GName
  γK : GName
  γB : GName
  γb : GName
  γpf : GName
  /-- (I-S; ledger 87151a29347) the store's recorded-receipt map (`recRowB`; the receipts `snapRecF`). -/
  γrc : GName
  /-- (I-S; ledger 303b2db0e62, ruling 2 option (i), on 97b96341d27) the generation's registry of the snapshot
  directory's names `(γk, γl, γh)` (`dirHB`: its invariant at the removal facts `rmTB γf WLb`, ledger d5730d0312c, with the open
  handle), kept across a live install while the running backend's pin `γK` changes. -/
  γS : GName
  /-- (I-S; ledger d5730d0312c) the generation's taken-index map (`takeRowB`, in `dataRepB`; pins `takenB`): the images
  a live install took out of the snapshot directory's invariant, the take's removal fact (`rmTB`'s second disjunct). -/
  γT : GName
  /-- (I-F, I-S, I-B; ledger 461fb703ef8, decision (A'), and Data/K1 lead 40: the pair) the open's view: `ghostVar γpv ½
  (d.prov, d.db)` in `dataRepB` (every
  sub-state, one place), the other half code's (`CodeDB`, `isDataStoreUB`), so that the open reads the provenance `r` it
  passes to `bootstrapBackend` from code's half and the representation's half gives `r = d.prov` at the commit. -/
  γpv : GName

/-- The names' code (a natural number, injective), `γB` first (`gnPair`), so that a `γf` carrying the names carries the
boot pin's name in `walBootPin`'s form, and (ledger 87151a29347) the receipt map's `γrc` second, in `rcAtF`'s form. -/
def DataGB.code (g : DataGB) : Nat :=
  gnPair g.γB (gnPair g.γrc (Pos.Countable.encode [g.γt, g.γv, g.γR, g.γM, g.γI, g.γO, g.γK, g.γb, g.γpf, g.γS, g.γT, g.γpv]).toNat)

theorem DataGB.code_inj {g g' : DataGB} (h : g.code = g'.code) : g = g' := by
  obtain ⟨hB, hl⟩ := gnPair_inj h
  obtain ⟨hrc, hl⟩ := gnPair_inj hl
  have h' := Pos.encode_inj (Pos.Pos_toNat_inj hl)
  cases g; cases g'; simp_all

/-- **`γf` carries the born generation's names `g`** (as `gnAt` for `DataGU` at `γd`). -/
def gnAtB (g : DataGB) (γf : GName) : Prop := ∃ k, γf = gnEnc g.code k

theorem gnAtB_agree {g g' : DataGB} {γf : GName} (h : gnAtB g γf) (h' : gnAtB g' γf) : g = g' := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨k', hk⟩ := h'
  exact DataGB.code_inj (gnEnc_inj k k' _ _ hk).2

/-- (I-S) `γf` carrying the names `g` carries their receipt map's name (`rcAtF`). -/
theorem gnAtB_rcAtF {g : DataGB} {γf : GName} (h : gnAtB g γf) : rcAtF γf g.γrc := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨g.γB, _, k, rfl⟩

theorem gnAtB_infinite (g : DataGB) : PredInfinite (gnAtB g) := by
  intro xs
  refine ⟨gnEnc g.code (xs.foldr max 0 + 1), ⟨_, rfl⟩, fun hm => ?_⟩
  have h1 := foldr_max_ge xs _ hm
  have h2 := gnEnc_ge g.code (xs.foldr max 0 + 1)
  omega

/-- The born store invariant's namespace. -/
def dataBN : Namespace := nroot .@ "etcd_data_born"

/-- (β) The born store's handle registry's namespace. -/
def dataHNB : Namespace := nroot .@ "etcd_data_born_h"

theorem dataBN_dataHNB : (↑dataBN : CoPset) ## ↑dataHNB := by
  unfold dataBN dataHNB; exact ndot_ne_disjoint nroot (by decide)

/-! ## The payload -/

section inodeId
variable {GF : BundledGFunctors} [AllG GF]

/-- The four names needed to interpret a crash in a closed swap.
Their values may change on each defrag. The names stay fixed until
the next backend installation. -/
abbrev RunNamesB := GName × GName × GName × GName

def runNamesB (γB : BNames) : RunNamesB :=
  (γB.db.ino, γB.opn, γB.db.cur, γB.db.swp)

/-- Everything needed to return the borrowed backend shares. The four
names identify the shares even if the full backend records differ. -/
abbrev RunLoanB := RunNamesB × Ino × Ino × Data × Gen × Qp × Qp × Qp

def runLoanIdB (γB : BNames) (J cur : Ino) (Dc : Data) (gd : Gen) (qo qg qs : Qp) : RunLoanB :=
  (runNamesB γB, J, cur, Dc, gd, qo, qg, qs)

/-- Use the member's floor name across backend replacements. The slot
name encodes the permission name, independently of the slot's contents. -/
def runPermPartB (γf : GName) (q : Qp) (a : Option RunLoanB) : IProp GF :=
  iprop(∃ p : GName, ⌜pinAtF γf p⌝ ∗ ghostVar (gqOf p) q a)

def runPermitB (γf : GName) : IProp GF := runPermPartB γf 1 none

def runReceiptB (γf : GName) (a : RunLoanB) : IProp GF :=
  runPermPartB γf (1 : Qp).half (some a)

instance runPermPartB_timeless (γf : GName) (q : Qp) (a : Option RunLoanB) :
    Timeless (runPermPartB (GF := GF) γf q a) := by
  unfold runPermPartB; infer_instance

instance runReceiptB_timeless (γf : GName) (a : RunLoanB) :
    Timeless (runReceiptB (GF := GF) γf a) := by
  unfold runReceiptB; infer_instance

/-- At rest the member and the server cell each hold one half of the
permission allocated at open. Neither side alone can start a loan.
The cell's half rules out a pending rename, and a borrower's receipt
rules out a settled member when the borrower comes back at sync. -/
def runIdleB (γf : GName) : IProp GF :=
  runPermPartB γf (1 : Qp).half none

instance runIdleB_timeless (γf : GName) : Timeless (runIdleB (GF := GF) γf) := by
  unfold runIdleB; infer_instance

def runSwapIdB (γt : GName) (ns : RunNamesB) : IProp GF :=
  dghostVar (gqOf (gqOf γt)) DFrac.discard (some ns : Option RunNamesB)

instance runSwapIdB_persistent (γt : GName) (ns : RunNamesB) :
    Persistent (runSwapIdB (GF := GF) γt ns) := by
  unfold runSwapIdB; infer_instance

instance runSwapIdB_timeless (γt : GName) (ns : RunNamesB) :
    Timeless (runSwapIdB (GF := GF) γt ns) := by
  unfold runSwapIdB; infer_instance

theorem runSwapIdB_agree (γt : GName) (ns ns' : RunNamesB) :
    runSwapIdB (GF := GF) γt ns ∗ runSwapIdB γt ns' ⊢ ⌜ns = ns'⌝ := by
  unfold runSwapIdB
  iintro ⟨#Hi, #Hj⟩
  ihave %he := dghostVar_agree (gqOf (gqOf γt)) _ _ _ _ $$ Hi Hj
  ipureintro; exact Option.some.inj he

/-- The settled row only needs the name of the inode share. -/
def runInoIdB (γt γi : GName) : IProp GF :=
  iprop(∃ rest : GName × GName × GName, runSwapIdB γt (γi, rest))

instance runInoIdB_persistent (γt γi : GName) : Persistent (runInoIdB (GF := GF) γt γi) := by
  unfold runInoIdB; infer_instance

instance runInoIdB_timeless (γt γi : GName) : Timeless (runInoIdB (GF := GF) γt γi) := by
  unfold runInoIdB; infer_instance

theorem runSwapIdB_ino (γt : GName) (γB : BNames) :
    runSwapIdB (GF := GF) γt (runNamesB γB) ⊢ runInoIdB γt γB.db.ino := by
  unfold runInoIdB runNamesB
  iintro #H
  iexists (γB.opn, γB.db.cur, γB.db.swp); iexact H

/-- Reserve the binding before opening the database. The ordinary open
receives its usual pair of tokens. The caller keeps the one-shot setter
until New returns the backend's actual ghost name. -/
theorem tokQ_alloc_for_move : ⊢ |==> ∃ γt : GName, tokQ (GF := GF) γt ∗
    (∀ ns : RunNamesB, |==> runSwapIdB γt ns) := by
  iintro
  imod dghostVar_alloc (GF := GF) (none : Option RunNamesB) with ⟨%γp, Hp⟩
  imod token_alloc_strong (GF := GF) (fun γ => ∃ k, γ = gnEnc γp k) (gnEnc_infinite γp) with ⟨%gq, %hq, Hq⟩
  imod token_alloc_strong (GF := GF) (fun γ => ∃ k, γ = gnEnc gq k) (gnEnc_infinite gq) with ⟨%γt, %ht, Ht⟩
  obtain ⟨k, rfl⟩ := ht
  obtain ⟨j, rfl⟩ := hq
  imodintro
  iexists gnEnc (gnEnc γp j) k
  unfold tokQ runSwapIdB
  rw [gqOf_gnEnc, gqOf_gnEnc]
  iframe Ht Hq
  iintro %ns
  imod dghostVar_update (some ns : Option RunNamesB) γp _ $$ Hp with Hp
  iapply dghostVar_persist γp 1 (some ns : Option RunNamesB) $$ Hp

end inodeId

section payload
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-! ### The image pins (β) -/

/-- (β) **A snapshot file's image certificate, pinned** (timeless; the certificate `□ img` is not): one of the
snapshot files at the open, pinned at `g.γM` (their certificates are the handle `restHB`'s), or registered in the image
registry `g.γI` (`dataHBB`, by the code step that brought the file in, with its later credit). -/
def imgPinB (g : DataGB) (k : w64) (D : backend.Data) : IProp GF :=
  iprop((∃ M0 : GMap w64 backend.Data, Robust.dataPin g.γM M0 ∗ ⌜M0 !! k = some D⌝) ∨ Robust.dataPinK g.γI (k, D))

instance imgPinB_persistent (g : DataGB) (k : w64) (D : backend.Data) : Persistent (imgPinB (GF := GF) g k D) := by
  unfold imgPinB Robust.dataPin; infer_instance

instance imgPinB_timeless (g : DataGB) (k : w64) (D : backend.Data) : Timeless (imgPinB (GF := GF) g k D) := by
  unfold imgPinB Robust.dataPin Robust.dataPinK; infer_instance

/-- Two pins at one name agree. -/
theorem dataPin_agreeB {A : Type} [Pos.Countable A] (γ : GName) (x y : A) :
    ⊢ Robust.dataPin (GF := GF) γ x -∗ Robust.dataPin γ y -∗ ⌜x = y⌝ := by
  unfold Robust.dataPin
  iintro H1 H2
  ihave %h := dghostVar_agree γ (some x) DFrac.discard (some y) DFrac.discard $$ H1 H2
  ipureintro; exact Option.some.inj h

/-- A fresh pin. -/
theorem dataPin_allocB {A : Type} [Pos.Countable A] (x : A) : ⊢ |==> ∃ γ, Robust.dataPin (GF := GF) γ x := by
  unfold Robust.dataPin
  iintro
  imod dghostVar_alloc (GF := GF) (some x) with ⟨%γ, H⟩
  imod dghostVar_persist γ 1 (some x) $$ H with H
  imodintro
  iexists γ; iexact H

/-- A separating frame threaded through a map's elements (an element's step may use and give back `F`, as a
registry's authority read against its pins). -/
theorem bigSepM_frameB {K V : Type} [DecidableEq K] (F : IProp GF) (Φ Ψ : K → V → IProp GF)
    (h : ∀ k v, F ∗ Φ k v ⊢ F ∗ Ψ k v) (m : GMap K V) :
    F ∗ ([∗map] k ↦ v ∈ m, Φ k v) ⊢ F ∗ [∗map] k ↦ v ∈ m, Ψ k v := by
  refine GMap.map_ind (P := fun m => F ∗ ([∗map] k ↦ v ∈ m, Φ k v) ⊢ F ∗ [∗map] k ↦ v ∈ m, Ψ k v) ?_ ?_ m
  · iintro ⟨HF, -⟩
    iframe HF
    iapply BigSepM.bigSepM_empty.2
    iempintro
  · intro k v m hk IH
    iintro ⟨HF, Hm⟩
    icases (BigSepM.bigSepM_insert (Φ := Φ) (m := m) hk).1 $$ Hm with ⟨Hx, Hm⟩
    icases h k v $$ [HF Hx] with ⟨HF, Hy⟩
    · iframe HF Hx
    icases IH $$ [HF Hm] with ⟨HF, Hm⟩
    · iframe HF Hm
    iframe HF
    iapply (BigSepM.bigSepM_insert (Φ := Ψ) (m := m) hk).2
    iframe Hy Hm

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
    osNames (L := Robust.atCtxD L) js (.only [b]) (DFrac.own (1 : Qp).half) (h.log xr er (GMap.delete b h.cur)) ∗
    nameCrash h js b (durNamed is))

/-! ### The file system's primitives at the generation's context (instances at `G`, so that the search under a
binder does not meet `GooseGlobalGS ?hlc GF`) -/

instance osCallPerm_timelessB (L : GooseLocalGS GF) (r : GoString) (q : Qp) :
    Timeless (osCallPerm (GF := GF) (L := Robust.atCtxD L) r q) := inferInstance

instance rootPermW_timeless (L : GooseLocalGS GF) (R : Roots) (dd : GoString) (q : Option Qp) :
    Timeless (rootPermW (GF := GF) L R dd q) := by
  cases q <;> simp only [rootPermW] <;> infer_instance
instance osNames_timelessB (L : GooseLocalGS GF) (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH) :
    Timeless (osNames (GF := GF) (L := Robust.atCtxD L) j N dq h) := inferInstance
instance osCommitLb_timelessB (L : GooseLocalGS GF) (n : Nat) :
    Timeless (osCommitLb (GF := GF) (L := Robust.atCtxD L) n) := inferInstance
instance osMeta_timelessB (L : GooseLocalGS GF) (i : Ino) (dq : DFrac) (m : OsMeta) :
    Timeless (osMeta (GF := GF) (L := Robust.atCtxD L) i dq m) := inferInstance
instance osBytes_timelessB (L : GooseLocalGS GF) (i : Ino) (off : Nat) (dq : DFrac) (xs : List ByteG) :
    Timeless (osBytes (GF := GF) (L := Robust.atCtxD L) i off dq xs) := by
  unfold osBytes; infer_instance
instance osInv_persistentB (L : GooseLocalGS GF) : Persistent (osInv (GF := GF) (L := Robust.atCtxD L)) :=
  inferInstance
instance osAboveInv_persistentB (L : GooseLocalGS GF) : Persistent (osAboveInv (GF := GF) (L := Robust.atCtxD L)) :=
  inferInstance
instance osSharedInv_persistentB (L : GooseLocalGS GF) (R : Roots) :
    Persistent (osSharedInv (GF := GF) (L := Robust.atCtxD L) R) := inferInstance

/-! ### The handles (β, ledger dcfe8e551e)

What the body cannot hold, not being timeless (the file system's invariants, the request-id prefix's, the backend's
record and commit invariant, the snapshot directory's invariant, the image certificates): the handles fixed at the
open (`restHB`: the file system's invariants, the roots' and the open's snapshot files' pins with the shared invariant
and the files' certificates), and the registry `dataHBB` of the handles code steps make (each step with a later
credit, which it leaves in the arm for the crash law to read the registry with). -/

/-- (β) **An image certificate's handle** (the image registry `g.γI`'s). -/
def imgHB (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (L : GooseLocalGS GF) (x : w64 × backend.Data) :
    IProp GF :=
  iprop(□ img L x.1 x.2)

instance imgHB_persistent (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (L : GooseLocalGS GF)
    (x : w64 × backend.Data) : Persistent (imgHB img L x) := by
  unfold imgHB; infer_instance

/-- (β) **A crash-mode open's record at `(i0, D)`, its token `γo`, at the payload's provenance `r`** (the open
registry `g.γO`'s; `bkRecAt` at the payload `kbStageB c γf γs r` with the stage `γs`, and (Data/K1 P3) the certificate
the stage's access law `kbStageIC c γs`). -/
def recHB (c : DataNU) (L : GooseLocalGS GF) (γf γs : GName) (x : Ino × backend.Data × GName × Option Nat × GName) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∃ (Out : backend.Data → IProp GF) (gic gout : GName) (P : BParams) (W Pk : BNames → IProp GF),
    bkRecAt x.1 x.2.1 (kbStageB c x.2.2.2.2 γs x.2.2.2.1) (kbStageIC c γs) Out gic gout x.2.2.1 (gqOf x.2.2.1) P W Pk)

instance recHB_persistent (c : DataNU) (L : GooseLocalGS GF) (γf γs : GName)
    (x : Ino × backend.Data × GName × Option Nat × GName) : Persistent (recHB c L γf γs x) := by
  unfold recHB; infer_instance

/-- I-B, I-L. Plain records retain the original backend contract. A
live writer's record names the same retirement cell as its directory.
The registered payload may retain additional startup facts. Its projection
must recover the stage at the same durable and pending images. -/
def recSlotB (c : DataNU) (L : GooseLocalGS GF) (γf γs : GName)
    (x : Option GName × Ino × backend.Data × GName × Option Nat × GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  match x with
  | (none, y) => recHB c L γf γs y
  | (some ρ, i, D, γt, p, γc) =>
    iprop(∃ (A : IProp GF) (IC : backend.Data → backend.Data → IProp GF)
      (Out : backend.Data → IProp GF) (gic gout : GName) (P : BParams) (W Pk : BNames → IProp GF)
      (S : backend.Data → backend.Data → IProp GF),
      ⌜∀ Dl Dn, S Dl Dn ⊢ kbStageB c γc γs p Dl Dn⌝ ∗
      bkRecAt i D (fun Dl Dn => iprop(srvRetired ρ ∨ A ∗ S Dl Dn))
        IC Out gic gout γt (gqOf γt) P W Pk)

instance recSlotB_persistent (c : DataNU) (L : GooseLocalGS GF) (γf γs : GName)
    (x : Option GName × Ino × backend.Data × GName × Option Nat × GName) :
    Persistent (recSlotB c L γf γs x) := by
  rcases x with ⟨_ | ρ, i, D, γt, p, γc⟩ <;> simp only [recSlotB] <;> infer_instance

/-- (I-S; ledger 87151a29347) **The indices an open records**: the `w64` names of the held images `s` (the receipt
map `dataOpenB` allocates, so every held image's record has its receipt and the row holds). -/
@[irreducible] def rcOfSnaps (s : GMap Nat backend.Data) : GMap w64 Unit :=
  ⟨fun k => if (s.lookup (uint.nat k)).isSome then some () else none, by
    obtain ⟨l, hl⟩ := s.finite
    refine ⟨l.map (fun j : Nat => (BitVec.ofNat 64 j : w64)), fun k hk => ?_⟩
    have h : (s.lookup (uint.nat k)).isSome := by
      by_cases h : (s.lookup (uint.nat k)).isSome
      · exact h
      · simp [h] at hk
    exact List.mem_map.2 ⟨uint.nat k, hl _ h, by simp⟩⟩

theorem rcOfSnaps_lookup (s : GMap Nat backend.Data) (k : w64) :
    (rcOfSnaps s) !! k ≠ none ↔ s !! uint.nat k ≠ none := by
  unfold rcOfSnaps
  show (if (s.lookup (uint.nat k)).isSome then some () else none) ≠ none ↔ s.lookup (uint.nat k) ≠ none
  cases s.lookup (uint.nat k) <;> simp

theorem rcOfSnaps_get (s : GMap Nat backend.Data) (k : w64) (h : s !! uint.nat k ≠ none) :
    (rcOfSnaps s) !! k = some () := by
  have := (rcOfSnaps_lookup s k).2 h
  cases e : (rcOfSnaps s) !! k with
  | none => exact absurd e this
  | some u => rfl

/-- (I-S; ledger 87151a29347, the coordinator's decision on 47573c823ab) **The born store's recorded-receipt map and its
row**, at the abstract state `d`: the map's authority (`γrc`, the store's; its persistent fragments are the receipts the
WAL's snapshot hook reads, `snapRecF`), and every recorded index held (`d.snaps`) or removed (the removal law's live
form). One row in every sub-state (`dataRepB`); a saved file the store never recorded (an orphan of `ServeHTTP`'s
save before `Process`, or of a crash after it) carries no claim. -/
def recRowB (γrc γf : GName) (WLb : Nat → IProp GF) (d : DA) : IProp GF :=
  iprop(∃ rc : GMap w64 Unit, ghostMapAuth γrc 1 rc ∗
    -- (Data/K1 lead 15) every recorded index's receipt
    □ (∀ k : w64, ⌜rc !! k ≠ none⌝ -∗ ghostMapElem γrc k DFrac.discard ()) ∗
    □ (∀ k : w64, ⌜rc !! k ≠ none⌝ -∗ ⌜d.snaps !! uint.nat k ≠ none⌝ ∨ rmLiveB γf WLb k))

instance recRowB_timeless (γrc γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (d : DA) :
    Timeless (recRowB (GF := GF) γrc γf WLb d) := by
  haveI : ∀ k, Timeless (rmLiveB (GF := GF) γf WLb k) := fun k => rmLiveB_timeless γf WLb k
  unfold recRowB; infer_instance

/-- (I-S) **An open's receipt**: a held image's index is in the receipt map `rcOfSnaps` an open allocates, so its
persistent fragment is the receipt at `γf`. -/
theorem rcOfSnaps_rec (γrc γf : GName) (s : GMap Nat backend.Data) (k : w64) (hrc : rcAtF γf γrc)
    (h : s !! uint.nat k ≠ none) :
    ([∗map] k ↦ v ∈ rcOfSnaps s, ghostMapElem (GF := GF) γrc k DFrac.discard v) ⊢ bkImage.snapRecF γf k := by
  iintro #H
  iunfold bkImage.snapRecF
  iexists γrc
  isplitr; · ipureintro; exact hrc
  iapply (BigSepM.bigSepM_lookup (Φ := fun (k : w64) (v : Unit) =>
    ghostMapElem (GF := GF) γrc k DFrac.discard v) (rcOfSnaps_get s k h)) $$ H

/-- (I-S) The row reads only the held images: it crosses a step that keeps them (`removeBackendDurably`'s `DA.removed`). -/
theorem recRowB_snaps (γrc γf : GName) (WLb : Nat → IProp GF) {d d' : DA} (h : d'.snaps = d.snaps) :
    recRowB (GF := GF) γrc γf WLb d ⊢ recRowB γrc γf WLb d' := by
  unfold recRowB; rw [h]

/-- (I-S) **A receipt at `γf` names a recorded index**: held, or removed. -/
theorem recRowB_rec (γrc γf : GName) (WLb : Nat → IProp GF) (d : DA) (k : w64) (h : rcAtF γf γrc) :
    ⊢ recRowB (GF := GF) γrc γf WLb d -∗ bkImage.snapRecF γf k -∗
      recRowB γrc γf WLb d ∗ (⌜d.snaps !! uint.nat k ≠ none⌝ ∨ rmLiveB γf WLb k) := by
  iintro H Hr
  iunfold recRowB at H
  icases H with ⟨%rc, Ha, #Hf, #Hrow⟩
  iunfold bkImage.snapRecF at Hr
  icases Hr with ⟨%γ', %h', Hr⟩
  have e := rcAtF_agree h' h
  subst e
  ihave %hl := ghost_map_lookup $$ Ha Hr
  isplitl [Ha]
  · iunfold recRowB; iexists rc; iframe Ha Hf Hrow
  · iapply Hrow; ipureintro; simp [hl]

/-- (I-S; Data/K1 lead 15) **The receive step** (the snapshot track's, after `SaveDBFrom`): a step to `d'` that keeps
every held index and holds `j` records `j` (inserted when unrecorded) and gives its receipt `snapRecF γf j`, what the
WAL's `SaveSnap` of the received snapshot needs (`srvSnapSd`'s left disjunct). -/
theorem recRowB_record (γrc γf : GName) (WLb : Nat → IProp GF) (d d' : DA) (j : w64) (h : rcAtF γf γrc)
    (hkeep : ∀ k : Nat, d.snaps !! k ≠ none → d'.snaps !! k ≠ none) (hj : d'.snaps !! uint.nat j ≠ none) :
    ⊢ recRowB (GF := GF) γrc γf WLb d ==∗ recRowB γrc γf WLb d' ∗ bkImage.snapRecF γf j := by
  iintro H
  iunfold recRowB at H
  icases H with ⟨%rc, Ha, #Hf, #Hrow⟩
  have hrow' : ∀ k : w64, d.snaps !! uint.nat k ≠ none → d'.snaps !! uint.nat k ≠ none := fun k => hkeep _
  cases hl : rc.lookup j with
  | some u =>
    ihave #Hj := Hf $$ %j []
    · ipureintro; show rc.lookup j ≠ none; simp [hl]
    imodintro
    isplitl [Ha]
    · iunfold recRowB
      iexists rc
      iframe Ha Hf
      iintro !> %k %hk
      icases Hrow $$ %k %hk with (%hs | Hl)
      · ileft; ipureintro; exact hrow' k hs
      · iright; iexact Hl
    · iunfold bkImage.snapRecF
      iexists γrc
      isplitr; · ipureintro; exact h
      iexact Hj
  | none =>
    imod ghost_map_insert_persist j () hl $$ Ha with ⟨Ha, #Hj⟩
    imodintro
    isplitl [Ha]
    · iunfold recRowB
      iexists rc.insert j ()
      iframe Ha
      isplitr
      · iintro !> %k %hk
        by_cases e : k = j
        · subst e; iexact Hj
        · iapply Hf $$ %k []
          ipureintro
          have : (rc.insert j ()).lookup k = rc.lookup k := GMap.lookup_insert_ne rc () (Ne.symm e)
          show rc.lookup k ≠ none
          rw [← this]; exact hk
      · iintro !> %k %hk
        by_cases e : k = j
        · subst e; ileft; ipureintro; exact hj
        · have hk' : rc.lookup k ≠ none := by
            have : (rc.insert j ()).lookup k = rc.lookup k := GMap.lookup_insert_ne rc () (Ne.symm e)
            rw [← this]; exact hk
          icases Hrow $$ %k [] with (%hs | Hl)
          · ipureintro; exact hk'
          · ileft; ipureintro; exact hrow' k hs
          · iright; iexact Hl
    · iunfold bkImage.snapRecF
      iexists γrc
      isplitr; · ipureintro; exact h
      iexact Hj

/-- (I-S; Data/K1 lead 15) **The release step** (the rename's completion, `ReleaseSnapDBs`): a step to `d'` whose every
dropped held index `k` comes with the live removal fact `rmLiveB γf WLb k` keeps the row. -/
theorem recRowB_release (γrc γf : GName) (WLb : Nat → IProp GF) (d d' : DA) :
    ⊢ recRowB (GF := GF) γrc γf WLb d -∗
      □ (∀ k : w64, ⌜d.snaps !! uint.nat k ≠ none⌝ -∗ ⌜d'.snaps !! uint.nat k = none⌝ -∗ rmLiveB γf WLb k) -∗
      recRowB γrc γf WLb d' := by
  iintro H #Hrm
  iunfold recRowB at H
  icases H with ⟨%rc, Ha, #Hf, #Hrow⟩
  iunfold recRowB
  iexists rc
  iframe Ha Hf
  iintro !> %k %hk
  icases Hrow $$ %k %hk with (%hs | Hl)
  · by_cases e : d'.snaps !! uint.nat k = none
    · iright; iapply Hrm $$ %k %hs %e
    · ileft; ipureintro; exact e
  · iright; iexact Hl

/-- (β) **A running backend's handles at `(γt, i0, r)`** (the run registry `g.γK`'s): its commit invariant at the token
`γt`, the file `i0`, the payload's provenance `r` (`cmtInvKc` at `kbStageB c γf γs r` and, Data/K1 P3, the certificate
`kbStageIC c γs`). (Ledger 303b2db0e62) The snapshot directory's handles are the generation's (`dirHB`), not the
backend's. (Ledger "rmOpt's store side", data-r5 lead 7; I-S) Its sync output is the cap's receipt at the synced data
(`kbSyncI`: a sync raises the payload's cap `x.2.2.2` to the synced data's stored index), what the snapshot's floor raise
reads (`srvKVSyncedAt_cap`, `bornRunCode_rmSup`). -/
def runHB (c : DataNU) (L : GooseLocalGS GF) (γf γs : GName) (x : GName × Ino × Option Nat × GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∃ (γb : BNames) (P : BParams) (W Pk : IProp GF) (gic gout : GName)
      (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF),
    cmtInvKc γb P W Pk (kbStageB c x.2.2.2 γs x.2.2.1) (kbStageIC c γs)
      (fun D => monoNatLbOwn x.2.2.2 (uint.nat (metaIdx D))) gic gout x.1 Hk Pr ∗
    -- (#92 landing 2b-2 stage 1; 2b-3 step 0) the opener's quarter parked at the record's file, against the open's
    -- exchange token `gqOf x.1`
    backend.inoPark γb.db x.2.1 (gqOf x.1))

instance runHB_persistent (c : DataNU) (L : GooseLocalGS GF) (γf γs : GName) (x : GName × Ino × Option Nat × GName) :
    Persistent (runHB c L γf γs x) := by
  unfold runHB; infer_instance

/-- (I-B, I-S; ledger "The install ticket indexed by the backend's names", data-r5 lead 9) **`runHB` at the backend's
names `γb`**: the same commit invariant, its names given, as code's ticket holds it (`bornRunCode`), so that the server's
sync output at its backend `d.γB` (`bModeGout`) is this invariant's (`srvKVSyncedAt_cap`). -/
def runHBAt (c : DataNU) (L : GooseLocalGS GF) (γf γs : GName) (x : GName × Ino × Option Nat × GName) (γb : BNames) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∃ (P : BParams) (W Pk : IProp GF) (gic gout : GName)
      (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF),
    cmtInvKc γb P W Pk (kbStageB c x.2.2.2 γs x.2.2.1) (kbStageIC c γs)
      (fun D => monoNatLbOwn x.2.2.2 (uint.nat (metaIdx D))) gic gout x.1 Hk Pr ∗
    -- (#92 landing 2b-2 stage 1; 2b-3 step 0) the opener's quarter parked at the record's file, against the open's
    -- exchange token `gqOf x.1`
    backend.inoPark γb.db x.2.1 (gqOf x.1))

instance runHBAt_persistent (c : DataNU) (L : GooseLocalGS GF) (γf γs : GName) (x : GName × Ino × Option Nat × GName)
    (γb : BNames) : Persistent (runHBAt c L γf γs x γb) := by
  unfold runHBAt; infer_instance

/-- I-L. The take ticket keeps the installed handle at the same
retirement name as the running view, including the actual writer guard. -/
def runWriterB (c : DataNU) (L : GooseLocalGS GF) (γf γs : GName)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (owner : Option GName) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  match owner with
  | none => runHBAt c L γf γs r γB
  | some ρ =>
    iprop(∃ (P : BParams) (W Pk Pkh A : IProp GF) (Pr : GMap GoString BktData → IProp GF)
      (IC : Data → Data → IProp GF) (Hk : Data → IProp GF) (gic gout : GName),
      ⌜Timeless A⌝ ∗ cmtInvKcH γB P W Pk Pkh Pr
        (fun Dl Dn => iprop(srvRetired ρ ∨ A ∗ kbStageB c r.2.2.2 γs r.2.2.1 Dl Dn))
        IC (fun D => iprop(srvRetired ρ ∨ monoNatLbOwn r.2.2.2 (uint.nat (metaIdx D)))) gic gout r.1 Hk)

instance runWriterB_persistent (c : DataNU) (L : GooseLocalGS GF) (γf γs : GName)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (owner : Option GName) :
    Persistent (runWriterB c L γf γs r γB owner) := by
  cases owner <;> simp only [runWriterB] <;> infer_instance

/-- Once the first defrag has exchanged the token, the selected writer
carries the live commit invariant directly. Both fresh and restart writers
can forget their private guard here. The open record still names the
original file, so we never ask it for the current inode. -/
theorem runWriterB_crash (c : DataNU) (L : GooseLocalGS GF) (γf γs : GName)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (ρ : GName) (cur : Ino) :
    letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
    runWriterB c L γf γs r γB (some ρ) ∗ srvLive ρ ∗
      backend.inoHold γB.db r.2.1 (gqOf r.1) cur ⊢
      runCrashB L cur (kbStageB c r.2.2.2 γs r.2.2.1) r.1 := by
  letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  simp only [runWriterB, runCrashB]
  iintro ⟨⟨%P, %W, %Pk, %Pkh, %A, %Pr, %IC, %Hk, %gic, %gout, -, #Hci⟩, Hl, Hhold⟩
  ileft
  iexists γB, r.2.1, P, W, Pk, Pkh, IC,
    (fun D => iprop(srvRetired (GF := GF) ρ ∨ monoNatLbOwn r.2.2.2 (uint.nat (metaIdx D)))),
    gic, gout, Hk, Pr,
    (fun Dl Dn => iprop(srvRetired ρ ∨ A ∗ kbStageB c r.2.2.2 γs r.2.2.1 Dl Dn))
  iframe Hci Hhold
  iintro %Dl %Dn HK
  icases HK with (#Hr | ⟨-, HK⟩)
  · iunfold srvLive at Hl
    iunfold srvRetired at Hr
    ihave %he := dghostVar_agree ρ false _ true _ $$ Hl Hr
    exact absurd he (by decide)
  iexact HK

/-- The original handle and the selected writer share one append-only registry.
The latter's key includes the retirement name and the name of the current
inode share. The inode *value* changes on each swap and stays out of the key. -/
abbrev RunKeyB := (GName × Ino × Option Nat × GName) × Option (GName × GName)

def runOpenKeyB (r : GName × Ino × Option Nat × GName) : RunKeyB := (r, none)

def runSlotB (c : DataNU) (L : GooseLocalGS GF) (γf γs : GName) (x : RunKeyB) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  match x.2 with
  | none => runHB c L γf γs x.1
  | some (ρ, γi) =>
    let r := x.1
    iprop(∃ γB : BNames, ⌜γi = γB.db.ino⌝ ∗ runSwapIdB r.1 (runNamesB γB) ∗
      backend.inoPark γB.db r.2.1 (gqOf r.1) ∗ runWriterB c L γf γs r γB (some ρ))

instance runSlotB_persistent (c : DataNU) (L : GooseLocalGS GF) (γf γs : GName) (x : RunKeyB) :
    Persistent (runSlotB c L γf γs x) := by
  rcases x with ⟨r, _ | ⟨ρ, γi⟩⟩ <;> simp only [runSlotB] <;> infer_instance

/-- The running row after the exchange. Only the actual quarter moves.
The crash token for the commit invariant is independent of the exchange. -/
def runMovedPinB [HeapGS .hasLC GF] (g : DataGB) (r : GName × Ino × Option Nat × GName)
    (ρ γi : GName) (cur : Ino) : IProp GF :=
  iprop(Robust.dataPinK g.γK (r, some (ρ, γi)) ∗ ghostVar γi (1 : Qp).half.half cur ∗
    srvLive ρ ∗ token r.1)

instance runMovedPinB_timeless [HeapGS .hasLC GF] (g : DataGB) (r : GName × Ino × Option Nat × GName)
    (ρ γi : GName) (cur : Ino) : Timeless (runMovedPinB (GF := GF) g r ρ γi cur) := by
  unfold runMovedPinB; infer_instance

theorem runMovedPinB_read (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (ρ γi : GName) (cur : Ino) :
    letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
    Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗ runMovedPinB g r ρ γi cur ⊢
    Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗
      runCrashB L cur (kbStageB c r.2.2.2 g.γb r.2.2.1) r.1 ∗ token r.1 := by
  letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  unfold runMovedPinB
  iintro ⟨Hk, #Hp, Hi, Hl, Ht⟩
  ihave ⟨Hk, #Hrun⟩ := Robust.dataReg_lookup g.γK (runSlotB c L γf g.γb) (r, some (ρ, γi)) $$ [Hk]
  · iframe Hk Hp
  iframe Hk Ht
  isimp only [runSlotB] at Hrun
  icases Hrun with ⟨%γB, %he, -, #Hpark, #Hw⟩
  subst γi
  iapply runWriterB_crash c L γf g.γb r γB ρ cur $$ [Hl Hi]
  iframe Hw Hl
  iapply backend.inoHold_of_cur γB.db r.2.1 (gqOf r.1) cur $$ [Hi]
  iframe Hpark; iunfold backend.inoCur; iexact Hi

/-- I-B. The running directory retains the open record until the commit
handle is available. Only the open record needs a second crash credit. -/
def runPinB [HeapGS .hasLC GF] (g : DataGB) (γt : GName) (i : Ino) (p : Option Nat) (γc : GName)
    (owner : Option GName := none) : IProp GF :=
  match owner with
  | none => iprop(Robust.dataPinK g.γK (runOpenKeyB (γt, i, p, γc)) ∨
      ∃ D : backend.Data, Robust.dataPinK g.γO ((none : Option GName), i, D, γt, p, γc) ∗ £ 1)
  | some ρ => iprop(srvLive ρ ∗
      ∃ D : backend.Data, Robust.dataPinK g.γO (some ρ, i, D, γt, p, γc) ∗ £ 1)

instance runPinB_timeless [HeapGS .hasLC GF] (g : DataGB) (γt : GName) (i : Ino) (p : Option Nat)
    (γc : GName) (owner : Option GName) :
    Timeless (runPinB (GF := GF) g γt i p γc owner) := by
  cases owner <;> simp only [runPinB] <;> infer_instance

/-- I-B, I-L. The `ropen` arm's record pin (at `owner = none`, definitionally equal to the plain `dataPinK`
entry; at `owner = some ρ`, carries `srvLive ρ` beside the selected-owner `dataPinK`). -/
abbrev ropenPinB [HeapGS .hasLC GF] (g : DataGB) (i0 : Ino) (D : backend.Data) (γo : GName)
    (prov : Option Nat) (γc : GName) (owner : Option GName := none) : IProp GF :=
  match owner with
  | none => Robust.dataPinK g.γO ((none : Option GName), i0, D, γo, prov, γc)
  | some ρ => iprop(srvLive ρ ∗ Robust.dataPinK g.γO (some ρ, i0, D, γo, prov, γc))

instance ropenPinB_timeless [HeapGS .hasLC GF] (g : DataGB) (i0 : Ino) (D : backend.Data) (γo : GName)
    (prov : Option Nat) (γc : GName) (owner : Option GName) :
    Timeless (ropenPinB (GF := GF) g i0 D γo prov γc owner) := by
  cases owner <;> simp only [ropenPinB] <;> infer_instance

theorem runPinB_live [HeapGS .hasLC GF] (g : DataGB) (γt : GName) (i : Ino) (p : Option Nat)
    (γc ρ : GName) :
    runPinB (GF := GF) g γt i p γc (some ρ) ⊢
      srvLive ρ ∗ (srvLive ρ -∗ runPinB g γt i p γc (some ρ)) := by
  simp only [runPinB]
  iintro ⟨Hl, Hpin⟩
  iframe Hl
  iintro Hl
  iframe Hl Hpin

theorem runPinB_read (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (γt : GName) (i : Ino) (p : Option Nat) (γc : GName) (owner : Option GName) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    Robust.dataReg g.γO (recSlotB c L γf g.γb) ∗ Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗
      runPinB g γt i p γc owner ∗ tokQ γt ⊢
    Robust.dataReg g.γO (recSlotB c L γf g.γb) ∗ Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗
      runCrashB L i (kbStageB c γc g.γb p) γt ∗ token γt := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Ho, Hk, Hpin, Htok⟩
  iunfold tokQ at Htok
  icases Htok with ⟨Ht, Hq⟩
  iframe Ht
  iunfold runCrashB
  cases owner
  case some ρ =>
    isimp only [runPinB] at Hpin
    icases Hpin with ⟨Hl, %D, #Hopin, Hlc⟩
    ihave ⟨Ho, #Hrec⟩ := Robust.dataReg_lookup g.γO (recSlotB c L γf g.γb) (some ρ, i, D, γt, p, γc) $$ [Ho]
    · iframe Ho Hopin
    iframe Ho Hk
    iright
    isimp only [recSlotB] at Hrec
    icases Hrec with ⟨%A, %IC, %Out, %gic, %gout, %P, %W, %Pk, %S, %hS, #Hci⟩
    iexists D, IC, Out, gic, gout, P, W, Pk,
      (fun Dl Dn => iprop(srvRetired (GF := GF) ρ ∨ A ∗ S Dl Dn))
    iframe Hq Hlc Hci
    iintro %Dl %Dn HK
    icases HK with (#Hr | ⟨-, HK⟩)
    · iunfold srvLive at Hl
      iunfold srvRetired at Hr
      ihave %he := dghostVar_agree ρ false _ true _ $$ Hl Hr
      exact absurd he (by decide)
    iapply hS Dl Dn $$ HK
  isimp only [runPinB] at Hpin
  icases Hpin with (#Hkpin | ⟨%D, #Hopin, Hlc⟩)
  · ihave ⟨Hk, #Hrun⟩ := Robust.dataReg_lookup g.γK (runSlotB c L γf g.γb) (runOpenKeyB (γt, i, p, γc)) $$ [Hk]
    · iframe Hk Hkpin
    iframe Ho Hk
    ileft
    isimp only [runSlotB, runOpenKeyB, runHB] at Hrun
    icases Hrun with ⟨%γb, %P, %W, %Pk, %gic, %gout, %Hk', %Pr, #Hci⟩
    icases Hci with ⟨#Hci, #Hpark⟩
    iexists γb, i, P, W, Pk, Pk, kbStageIC c g.γb,
      (fun D => monoNatLbOwn (GF := GF) γc (uint.nat (metaIdx D))), gic, gout, Hk', Pr, kbStageB c γc g.γb p
    isplitr; · iExactEq Hci; rfl
    isplitl [Hq]
    · iapply backend.inoHold_init γb.db i (gqOf γt) $$ [$Hpark $Hq]
    iintro %Dl %Dn HK; iexact HK
  ihave ⟨Ho, #Hrec⟩ := Robust.dataReg_lookup g.γO (recSlotB c L γf g.γb) (none, i, D, γt, p, γc) $$ [Ho]
  · iframe Ho Hopin
  iframe Ho Hk
  iright
  isimp only [recSlotB] at Hrec
  iunfold recHB at Hrec
  icases Hrec with ⟨%Out, %gic, %gout, %P, %W, %Pk, #Hci⟩
  iexists D, kbStageIC c g.γb, Out, gic, gout, P, W, Pk, kbStageB c γc g.γb p
  iframe Hq Hlc Hci
  iintro %Dl %Dn HK; iexact HK

/-- Only selected writers can exchange the opening inode. The snapshot
ticket keeps the opening identity even when the directory has moved on. -/
def runOpenedB (owner : Option GName) (opened cur : Ino) : Ino :=
  match owner with
  | none => cur
  | some _ => opened

/-- The selected writer's commit token is needed by normal operations
and install. Its exchange token belongs only to the unexchanged case. -/
def runTokenB (γt : GName) (owner : Option GName) : IProp GF :=
  match owner with
  | none => tokQ γt
  | some _ => token γt

instance runTokenB_timeless (γt : GName) (owner : Option GName) :
    Timeless (runTokenB (GF := GF) γt owner) := by
  cases owner <;> simp only [runTokenB] <;> infer_instance

def runFileB [HeapGS .hasLC GF] (g : DataGB) (opened : Ino) (γt : GName) (cur : Ino)
    (p : Option Nat) (γc : GName) (owner : Option GName) : IProp GF :=
  match owner with
  | none => runPinB g γt cur p γc none
  | some ρ => iprop(srvLive ρ ∗
      ((⌜opened = cur⌝ ∗ token (gqOf γt) ∗
        ∃ D : backend.Data, Robust.dataPinK g.γO (some ρ, cur, D, γt, p, γc) ∗ £ 1) ∨
       ∃ γi : GName, runInoIdB γt γi ∗ Robust.dataPinK g.γK ((γt, opened, p, γc), some (ρ, γi)) ∗
         ghostVar γi (1 : Qp).half.half cur))

instance runFileB_timeless [HeapGS .hasLC GF] (g : DataGB) (opened : Ino) (γt : GName)
    (cur : Ino) (p : Option Nat) (γc : GName) (owner : Option GName) :
    Timeless (runFileB (GF := GF) g opened γt cur p γc owner) := by
  cases owner <;> simp only [runFileB] <;> infer_instance

theorem runFileB_init [HeapGS .hasLC GF] (g : DataGB) (γt : GName) (i : Ino)
    (p : Option Nat) (γc ρ : GName) :
    runPinB (GF := GF) g γt i p γc (some ρ) ∗ tokQ γt ⊢
      runFileB g i γt i p γc (some ρ) ∗ runTokenB γt (some ρ) := by
  simp only [runFileB, runTokenB, runPinB, tokQ]
  iintro ⟨⟨Hl, Hpin⟩, Ht, Hq⟩
  iframe Hl Ht
  ileft
  iframe Hq Hpin

theorem runFileB_read (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (opened : Ino) (γt : GName) (cur : Ino) (p : Option Nat) (γc : GName) (owner : Option GName) :
    letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
    Robust.dataReg g.γO (recSlotB c L γf g.γb) ∗ Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗
      runFileB g opened γt cur p γc owner ∗ runTokenB γt owner ⊢
    Robust.dataReg g.γO (recSlotB c L γf g.γb) ∗ Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗
      runCrashB L cur (kbStageB c γc g.γb p) γt ∗ token γt := by
  letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  cases owner with
  | none => exact runPinB_read c L γf g γt cur p γc none
  | some ρ =>
    simp only [runFileB, runTokenB]
    iintro ⟨Ho, Hk, ⟨Hl, Hpin⟩, Ht⟩
    icases Hpin with (⟨-, Hq, Hp⟩ | ⟨%γi, -, #Hp, Hi⟩)
    · iapply runPinB_read c L γf g γt cur p γc (some ρ)
      isimp only [runPinB, tokQ]
      iframe Ho Hk Hl Hp Hq Ht
    iframe Ho
    iapply runMovedPinB_read c L γf g (γt, opened, p, γc) ρ γi cur
    iunfold runMovedPinB
    iframe Hk Hp Hi Hl Ht

/-- (I-S; ledger d5730d0312c) **An image taken by a live install** (the generation's taken-index map `g.γT`'s pin,
persistent): the removal fact a live install's take stores in the snapshot directory's invariant (`snapDir_takeQ_mask`),
where the floor cannot reach the taken index yet. The ticket and file keep the exact image. Removal clients forget its value. -/
def takenB (g : DataGB) (k : w64) : IProp GF :=
  iprop(∃ D : backend.Data, ghostMapElem g.γT k DFrac.discard D)

instance takenB_persistent (g : DataGB) (k : w64) : Persistent (takenB (GF := GF) g k) := by
  unfold takenB; infer_instance

instance takenB_timeless (g : DataGB) (k : w64) : Timeless (takenB (GF := GF) g k) := by
  unfold takenB; infer_instance

/-- (I-S; ledger d5730d0312c) **The generation's removal facts**: the live removal law (`rmLiveB`: the floor and the
WAL's bound) or a live install's take (`takenB`, at the names `γf` carries, `gnAtB`). The snapshot directory's invariant
(`dirHB`) is at them, and so is the restart mode's `Rm` (`restartDMB`): indexed by `γf` alone. -/
def rmTB (γf : GName) (WLb : Nat → IProp GF) (k : w64) : IProp GF :=
  iprop(rmLiveB γf WLb k ∨ ∃ g : DataGB, ⌜gnAtB g γf⌝ ∗ takenB g k)

instance rmTB_persistent (γf : GName) (WLb : Nat → IProp GF) (k : w64) :
    Persistent (rmTB (GF := GF) γf WLb k) := by
  unfold rmTB; infer_instance

instance rmTB_timeless (γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (k : w64) :
    Timeless (rmTB (GF := GF) γf WLb k) := by
  haveI := fun k => rmLiveB_timeless (GF := GF) γf WLb k
  unfold rmTB; infer_instance

/-- (I-S; ledger d5730d0312c) **The taken-index row at the install in flight `x`**: the map's authority, every taken
index but `x` at the live removal law (a finished install's index has the floor past it and `WLb` at the provenance). -/
def takeRowB (g : DataGB) (γf : GName) (WLb : Nat → IProp GF) (x : Option w64) : IProp GF :=
  iprop(∃ T : GMap w64 backend.Data, ghostMapAuth g.γT 1 T ∗
    □ (∀ k : w64, ⌜T !! k ≠ none⌝ → ⌜x = some k⌝ ∨ rmLiveB γf WLb k))

instance takeRowB_timeless (g : DataGB) (γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (x : Option w64) : Timeless (takeRowB (GF := GF) g γf WLb x) := by
  haveI := fun k => rmLiveB_timeless (GF := GF) γf WLb k
  unfold takeRowB; infer_instance

/-- (I-S) **With no install in flight a removal fact is the live law**: the row's authority reads the take's pin. -/
theorem takeRowB_none_live (g : DataGB) (γf : GName) (WLb : Nat → IProp GF) (k : w64) (hg : gnAtB g γf) :
    ⊢ takeRowB (GF := GF) g γf WLb none -∗ rmTB γf WLb k -∗ takeRowB g γf WLb none ∗ rmLiveB γf WLb k := by
  iintro H Hr
  iunfold rmTB at Hr
  icases Hr with (#Hl | ⟨%g', %hg', #Ht⟩)
  · iframe H Hl
  obtain rfl := gnAtB_agree hg' hg
  iunfold takeRowB at H
  icases H with ⟨%T, Ha, #Hrow⟩
  iunfold takenB at Ht
  icases Ht with ⟨%Dtake, #Ht⟩
  ihave %hl := ghost_map_lookup $$ Ha Ht
  have hk : T !! k ≠ none := by simp [hl]
  icases Hrow $$ %k %hk with (%h | #Hl)
  · cases h
  isplitl [Ha]
  · iunfold takeRowB; iexists T; iframe Ha Hrow
  · iexact Hl

/-- (I-S; ledger "the live install's lend", data-r5 lead 4) **The removal facts weakened to the live law, away from the
install in flight**: the row's authority reads a take's pin (`snapCrash.kidx ko = x`, the index the lend record revives,
`runB_crash`'s `HW`). -/
theorem takeRowB_rmW (g : DataGB) (γf : GName) (WLb : Nat → IProp GF) (x : Option w64)
    (ko : Option (w64 × backend.Data)) (hg : gnAtB g γf) (hko : snapCrash.kidx ko = x) :
    ⊢ takeRowB (GF := GF) g γf WLb x -∗
      ∀ S : w64 → Prop, □ (∀ i, ⌜S i⌝ → rmTB γf WLb i) -∗
        □ (∀ i, ⌜S i ∧ snapCrash.kidx ko ≠ some i⌝ → rmLiveB γf WLb i) := by
  iintro H %S #HA %i
  iunfold takeRowB at H
  icases H with ⟨%T, Ha, #Hrow⟩
  by_cases hS : S i
  · ihave #Hi := HA $$ %i %hS
    iunfold rmTB at Hi
    icases Hi with (#Hl | ⟨%g', %hg', #Ht⟩)
    · iintro !> -; iexact Hl
    obtain rfl := gnAtB_agree hg' hg
    iunfold takenB at Ht
    icases Ht with ⟨%Dtake, #Ht⟩
    ihave %hl := ghost_map_lookup $$ Ha Ht
    have hk : T !! i ≠ none := by simp [hl]
    icases Hrow $$ %i %hk with (%h | #Hl)
    · iintro !> %hi
      exact absurd (hko.trans h) hi.2
    · iintro !> -; iexact Hl
  · iintro !> %h
    exact absurd h.1 hS

/-- (I-S; ledger "the live install's lend", data-r5 lead 4) **What the store keeps of an image a live install took**, at
the install in flight `x = some j` (nothing at `none`): the other half of the claim on `<j>.snap.db` in the snapshot
directory `js` (the take lent the first to code, `storage.snapHeld_lend`), the directory's path at the roots `R`, the
name's durable crash promise, the settled durable file and the image's pin. The run arm's install row; at a crash, the
revival kit (`lendBB_read`, then `runB_crash`'s `lendRB`). -/
def lendBB (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (R : Roots) : Option w64 → IProp GF
  | none => iprop(emp)
  | some j =>
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
    iprop(∃ (Dj : backend.Data) (js i : Ino) (h : NamesH), ⌜h.cur !! snap.snapDBName j = some (.file i)⌝ ∗
      osPathS (L := Robust.atCtxD L) R (config.snapDirOf c.dd) DFrac.discard js ∗
      osNames (L := Robust.atCtxD L) js (.only [snap.snapDBName j]) (DFrac.own (1 : Qp).half) h ∗
      nameCrash h js (snap.snapDBName j) (durNamed i) ∗ bbolt.fileHoldsMDurS i Dj ∗ imgPinB g j Dj ∗
      ghostMapElem g.γT j DFrac.discard Dj)

/-- (β, I-S; ledger 303b2db0e62, coordinator ruling 2 option (i)) **The generation's snapshot directory's handles at
`(γk, γl, γh)`** (the registry `g.γS`'s): its invariant at the generation's removal facts `rmTB γf WLb` (ledger
d5730d0312c: the live removal law, a saved index whose file is gone having the floor and the WAL's bound, a held image
protected only above the floor by `bornFloor`; or a live install's take) with the
crash token `γk` in the `run` arm. Code holds the prefix end in `snapDirInvH`. -/
def dirHB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (L : GooseLocalGS GF) (γf : GName)
    (WLb : Nat → IProp GF) (x : GName × GName × GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(inv (snapDirNh x.2.2) (snapDirInvK (config.snapDirOf c.dd) c.γsd x.1 x.2.1 x.2.2 (img L) (rmTB γf WLb)) ∗
    -- (row 6b-2, 2026-12-19) the keep's crash reader of the defragmentation names' home (`snapDirKeepR`)
    □ (snapDirOpen x.2.1 -∗ snapCrash.tmpAccess (Robust.atCtxD L) (config.snapDirOf c.dd)))

instance dirHB_persistent (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (L : GooseLocalGS GF)
    (γf : GName) (WLb : Nat → IProp GF) (x : GName × GName × GName) :
    Persistent (dirHB c img L γf WLb x) := by
  unfold dirHB; infer_instance

/-- (β) **The handles' registry** (in the invariant `dataHNB`): the image certificates, the crash-mode opens' records
the running backends' handles, and (ledger 303b2db0e62) the generation's snapshot directory's handles, a pin each
(`Robust.dataReg`). -/
def dataHBB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (L : GooseLocalGS GF) (γf : GName)
    (WLb : Nat → IProp GF) (g : DataGB) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(Robust.dataReg g.γI (imgHB img L) ∗ Robust.dataReg g.γO (recSlotB c L γf g.γb) ∗
    Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗ Robust.dataReg g.γS (dirHB c img L γf WLb))

/-- (β) **The handles fixed at the open** (persistent): the file system's invariant and its dispenser above the roots,
the request-id prefix's invariant, and, at the roots `R` pinned at `γR` and the snapshot files `M0` pinned at `γM`
(the directory at rest, `RestDB`'s), the shared invariant and the files' image certificates. -/
def restHB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (L : GooseLocalGS GF)
    (γR γM : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(osInv (L := Robust.atCtxD L) ∗ osAboveInv (L := Robust.atCtxD L) ∗ idPfxInv c.gen c.pfx ∗
    ∃ (R : Roots) (M0 : GMap w64 backend.Data), Robust.dataPin γR R ∗ Robust.dataPin γM M0 ∗
      osSharedInv (L := Robust.atCtxD L) R ∗ [∗map] k ↦ D ∈ M0, □ img L k D)

instance restHB_persistent (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (L : GooseLocalGS GF) (γR γM : GName) : Persistent (restHB c img L γR γM) := by
  unfold restHB Robust.dataPin; infer_instance

/-- (β) **The store's persistent handles** (`DS`'s part beside the invariant): the open's (`restHB`) and the
registry's invariant. -/
def dataHandB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (L : GooseLocalGS GF) (γf : GName)
    (WLb : Nat → IProp GF) (g : DataGB) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(restHB c img L g.γR g.γM ∗ inv dataHNB (dataHBB c img L γf WLb g))

instance dataHandB_persistent (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (L : GooseLocalGS GF) (γf : GName) (WLb : Nat → IProp GF) (g : DataGB) :
    Persistent (dataHandB c img L γf WLb g) := by
  unfold dataHandB; infer_instance

/-! ### The timeless cores of the rows -/

/-- (β) `Robust.dataSnapCall` without the file system's invariant (`restHB`'s). -/
def snapCallCB (L : GooseLocalGS GF) (cN : Robust.DataN) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(⌜RootsOk cN.R ∧ PathFits (config.backendPathOf cN.dd) ∧
      config.snapDirOf cN.dd = joinPath cN.dd [go!"member", go!"snap"]⌝ ∗
    ∃ qc : Qp, osCallPerm (L := Robust.atCtxD L) (callKey cN.R (config.snapDirOf cN.dd)) qc)

/-- (β) `dataRootU` without the file system's invariants (`restHB`'s). -/
def dataRootCB (c : DataNU) (L : GooseLocalGS GF) (R : Roots) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∃ jd : Ino, osPathS (L := Robust.atCtxD L) R c.dd (DFrac.own 1) jd ∗
    (osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) 1 ∨ ∃ js : Ino, osSpineDur jd [go!"member", go!"snap"] js))

theorem snapCallCB_join (L : GooseLocalGS GF) (cN : Robust.DataN) :
    snapCallCB L cN ∗ osInv (L := Robust.atCtxD L) ⊢ Robust.dataSnapCall L cN := by
  iintro ⟨H, #Hos⟩
  iunfold snapCallCB at H
  icases H with ⟨%h, %qc, Hc⟩
  iunfold Robust.dataSnapCall
  iframe Hos
  isplitr; · ipureintro; exact h
  iexists qc; iexact Hc

theorem snapCallCB_split (L : GooseLocalGS GF) (cN : Robust.DataN) :
    Robust.dataSnapCall L cN ⊢ snapCallCB L cN ∗ osInv (L := Robust.atCtxD L) := by
  iintro H
  iunfold Robust.dataSnapCall at H
  icases H with ⟨%h, #Hos, %qc, Hc⟩
  iframe Hos
  iunfold snapCallCB
  isplitr; · ipureintro; exact h
  iexists qc; iexact Hc

theorem dataRootCB_join (c : DataNU) (L : GooseLocalGS GF) (R : Roots) :
    dataRootCB c L R ∗ osInv (L := Robust.atCtxD L) ∗ osAboveInv (L := Robust.atCtxD L) ∗
      osSharedInv (L := Robust.atCtxD L) R ⊢ dataRootU c L R := by
  iintro ⟨H, #Hos, #Hab, #Hsh⟩
  iunfold dataRootCB at H
  icases H with ⟨%jd, Hp, Hc⟩
  iunfold dataRootU
  iframe Hos Hab Hsh
  iexists jd; iframe Hp Hc

theorem dataRootCB_split (c : DataNU) (L : GooseLocalGS GF) (R : Roots) :
    dataRootU c L R ⊢ dataRootCB c L R ∗ osInv (L := Robust.atCtxD L) ∗ osAboveInv (L := Robust.atCtxD L) ∗
      osSharedInv (L := Robust.atCtxD L) R := by
  iintro H
  iunfold dataRootU at H
  icases H with ⟨#Hos, #Hab, #Hsh, %jd, Hp, Hc⟩
  iframe Hos Hab Hsh
  iunfold dataRootCB
  iexists jd; iframe Hp Hc

/-- (β) `dataRootW` without the file system's invariants (`restHB`'s), at the snapshot directory `os`. -/
def dataRootCBw (c : DataNU) (L : GooseLocalGS GF) (R : Roots) (os : Option (Ino × NamesH)) (q : Option Qp := none)
    (pk : Bool := false) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∃ jd : Ino, osPathS (L := Robust.atCtxD L) R c.dd (lvlDq pk) jd ∗
    orow os (fun s => osSpineDur jd [go!"member", go!"snap"] s.1) (rootPermW L R c.dd q))

/-- (β; ledger 42423a0f48c) **`RestDBwP`'s timeless core** at the image row's guard `o`, the removal row `Rm`, the roots
pinned at `γR` and the snapshot files pinned at `γM`: `RestDBwP` less `restHB`'s handles (the snapshot directory at
the trivial certificate, `snapDirRawM_imgSplit`). One formula at every depth of the spine and every value of `d.db`,
with the removal window's value (`rmWinRow`) allowed at `W`. -/
def restCB (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop) (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF)
    (L : GooseLocalGS GF) (γR γM : GName) (d : DA) (P : Option ProbeW := none) (K : Option LinkW := none)
    (S : Option (Ino × NamesH) := none) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(⌜d.pend = .none ∧ d.ren = .none⌝ ∗
    (∃ (R : Roots) (jd : Ino) (hd : NamesH) (om os : Option (Ino × NamesH)) (M : GMap w64 backend.Data)
        (E : GMap w64 Unit),
      ⌜(c.dd, jd) ∈ R ∧ (om = none → os = none) ∧ ((d.db ≠ none ∨ d.snaps ≠ ∅) → os ≠ none) ∧
        (∀ (j : Nat) (D' : backend.Data), d.snaps !! j = some D' →
          ∃ (k : w64) (D'' : backend.Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D') ∧
        probeAgree P jd hd om os K⌝ ∗
      Robust.dataPin γR R ∗ Robust.dataPin γM M ∗
      lvlRow L jd hd go!"member" om (probeAt P false) (linkAt K false) true (some go!"snap") (memberKq os K) ∗
      orow om (fun m => lvlRow L m.1 m.2 go!"snap" (snapOf os K) (probeAt P true) (linkAt K true) false (snapGc K))
        iprop(emp) ∗
      orow os (fun s => iprop(∃ (u : Option NamesH) (n : Nat), ⌜W s u ∧ settledLb s.1 s.2 n⌝ ∗
          commitLbOr L n ∗ osSpineDur jd [go!"member", go!"snap"] s.1 ∗
          snapCallCB L (c.toN R) ∗
          rmWinRow L s.1 s.2 u ∗ dbRowP c o L s.2 d ∗
          snapCrash.rawRow S R (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True)) Rm M E))
        iprop(⌜M = ∅ ∧ E = ∅ ∧ ∀ s, W s none⌝ ∗ ghostMapAuth c.γsd 1 (∅ : GMap w64 Unit) ∗
          orow (linkNew K) (fun x => iprop(⌜x.2.cur !! go!"db" = none⌝ ∗
              osNames (L := Robust.atCtxD L) x.1 (.except []) (DFrac.own (1 : Qp).half) x.2))
            iprop(emp)) ∗
      dataRootCBw c L R os (winQ P K) (linkAt K false)))

/-- (I-F, I-B; Data/K1 step 4, lead 8) **The born store's removal window, as the view's value `v` sets it**: the
window value `u` of the claim on the snapshot directory's `db`, at the row `s = (js, hs0)` (its rest claim `hs0`), is the
view's (`none`, or `some (js, hs0, hw)` while `removeBackendDurably` runs: code holds the claim's other half at `hw`,
`hs0` what it lent from). (Ledger, ruling (a), Data/K1 lead 41) The window's value means "code holds half the `db`
claim": it may be open at any stage while the claim is the rest claim (`u = some s.2`: the born open's take, at a
restart too); a claim moved off the rest claim (the unlink's) needs the boot rest `n = 0`. The view's value is what
code knows of the window (its half of `g.γv`), as `ren j`'s index. -/
def bornWin (v : Option (Ino × NamesH × NamesH)) (n : Nat) (s : Ino × NamesH) (u : Option NamesH) : Prop :=
  u.map (fun hw => (s.1, s.2, hw)) = v ∧ (v ≠ none → n = 0 ∨ u = some s.2)

theorem bornWin_none (n : Nat) (s : Ino × NamesH) : bornWin none n s none := ⟨rfl, fun h => absurd rfl h⟩

theorem bornWin_open {v : Option (Ino × NamesH × NamesH)} {n : Nat} {s : Ino × NamesH} {u : Option NamesH}
    (h : bornWin v n s u)
    (hu : u ≠ none) : (v ≠ none ∧ n = 0) ∨ u = some s.2 := by
  obtain ⟨hw, hn⟩ := h
  have hv : v ≠ none := by
    cases u with
    | none => exact absurd rfl hu
    | some hw' => rw [← hw]; simp
  exact (hn hv).imp (fun h0 => ⟨hv, h0⟩) id

/-- (I-F, I-B; ledger "The born store's `ropen` arm: half the `db` claim, …", Data/K1 lead 44) **The `db` entry of the
snapshot directory's claim `hs` across a crash that keeps the entries below `nl`**: the file `oi` (`none`: no file),
or, when `lose`, gone. The born open's create is pending until `syncBackendDir`'s fsync, so a crash may lose it; the
`ropen` arm allows that only at the boot rest (`lose := n = 0`, ruling (D)), and a restart's open (no create) has
the file durable (`lose` unused). -/
def dbPendB (js : Ino) (hs : NamesH) (nl : Nat) (oi : Option Ino) (lose : Prop) : Prop :=
  ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ hs.ents → y < nl → K y) →
    hs.valAfter js K go!"db" = oi.map .file ∨ (lose ∧ hs.valAfter js K go!"db" = none)

theorem dbPendB_of_settled {js : Ino} {hs : NamesH} {oi : Option Ino} (h : namesSettled js hs)
    (hc : hs.cur !! go!"db" = oi.map .file) (nl : Nat) (lose : Prop) : dbPendB js hs nl oi lose :=
  fun K _ => .inl ((h K _).trans hc)

/-! ### The body (timeless) -/

/-- I-F/I-B. The running store keeps one half of the member claim at every step.
This row holds the other half and the probe file until code starts the probe. During
the call it ties both halves to the same member inode and name history. -/
def runMemberRest (L : GooseLocalGS GF) (j : Ino) (h : NamesH) :
    Option (Ino × NamesH) → IProp GF
  | none =>
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
    iprop(osNames (L := Robust.atCtxD L) j (.except [go!"snap"]) (DFrac.own (1 : Qp).half) h ∗ touchLeft h)
  | some x => iprop(⌜x = (j, h)⌝)

/-- I-S. The abstract image at the journaled rename, if any. -/
def renImageB (rn : Option Nat) (s : GMap Nat backend.Data) : Option backend.Data :=
  rn.bind (fun j => s !! j)

/-- I-S. Only the taken image can be in flight. It stays recorded until sync. -/
def runRenOk (x : Option w64) (rn : Option Nat) (V : Option backend.Data) : Prop :=
  match x with
  | none => rn = none
  | some k => rn = none ∨ rn = some (uint.nat k) ∧ V ≠ none

/-- I-F, I-B. The database claim follows the journal. Once the rename
is logged it includes both slots of that operation and the closed image.
Keep the first notification's WAL receipt here even if a restart
can carry a non-returning witness. The old commit invariant stays live. -/
def runDbB (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (R : Roots) (WLb : Nat → IProp GF)
    (js i0 : Ino) (hs : NamesH) (x : Option w64) (rn : Option Nat) (V : Option backend.Data) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  match x, rn with
  | some k, some _ =>
    iprop(∃ (Ds : backend.Data) (is : Ino) (xr : Nat) (er : Fs.LogEntry),
      ⌜V = some Ds ∧ uint.nat (metaIdx Ds) = uint.nat k⌝ ∗
      bornRenSrc c L (uint.nat k) js is xr er ∗ Robust.dataRenName js i0 is xr er ∗
      osPathS (L := Robust.atCtxD L) R (config.snapDirOf c.dd) DFrac.discard js ∗
      imgPinB g k Ds ∗ ghostMapElem g.γT k DFrac.discard Ds ∗ dbCertS c.γ (some (uint.nat k)) Ds ∗ □ WLb (uint.nat k) ∗ bbolt.fileHoldsMDurC is Ds)
  | _, _ => osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs

/-- I-S. The source is held under its original name only until rename. -/
def runLendB (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (R : Roots)
    (x : Option w64) (rn : Option Nat) : IProp GF :=
  match x, rn with
  | some _, some _ => iprop(emp)
  | _, _ => lendBB c L g R x

section defrag
open Perennial.EtcdGrove.Robust (atCtxD)

/-- The linear part of the member row between rename and sync. Keep the
directory history and the writer handle separate. In particular no
non-timeless commit invariant is placed in this row. -/
def runDefragB (L : GooseLocalGS GF) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (ρ : GName)
    (old cur : Ino) (Dc : Data) (gd : Gen) (qo qg qs : Qp) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iprop(runSwapIdB r.1 (runNamesB γB) ∗ runMovedPinB g r ρ γB.db.ino cur ∗ dghostVar γB.opn (DFrac.own qo) false ∗
    genCur γB.db qg none ∗ swpGen γB.db qs Dc gd true ∗ dbFileDurCI old Dc)

instance runDefragB_timeless (L : GooseLocalGS GF) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (ρ : GName)
    (old cur : Ino) (Dc : Data) (gd : Gen) (qo qg qs : Qp) :
    Timeless (runDefragB L g r γB ρ old cur Dc gd qo qg qs) := by
  unfold runDefragB genCur
  infer_instance

/-- After reading the registry, keep the exact writer together with its
shares. This is consumed outside the registry invariant, as runCrashB is
for the settled file. -/
def runDefragCrashB (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (ρ : GName)
    (old cur : Ino) (Dc : Data) (gd : Gen) (qo qg qs : Qp) : IProp GF :=
  iprop(∃ B : BNames, runWriterB c L γf g.γb r B (some ρ) ∗ runDefragB L g r B ρ old cur Dc gd qo qg qs)

/-- Read the writer registered when the opener first lent its share.
The registry uses the opening ticket and the retirement name. Agreement
on all four names transports the linear shares to that writer, without
assuming that two backend records with one common field are equal. -/
theorem runDefragB_lookup (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (ρ : GName)
    (old cur : Ino) (Dc : Data) (gd : Gen) (qo qg qs : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗ runDefragB L g r γB ρ old cur Dc gd qo qg qs ⊢
      Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗
      runDefragCrashB c L γf g r ρ old cur Dc gd qo qg qs := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold runDefragCrashB runDefragB runMovedPinB
  iintro ⟨Hk, #Hid, ⟨#Hp, Hi, Hl, Ht⟩, Ho, Hg, Hs, Hold⟩
  ihave ⟨Hk, #Hrun⟩ := Robust.dataReg_lookup g.γK (runSlotB c L γf g.γb) (r, some (ρ, γB.db.ino))
    $$ [$Hk $Hp]
  isimp only [runSlotB] at Hrun
  icases Hrun with ⟨%B, %hi, #Hid', -, #Hw⟩
  ihave %ha := runSwapIdB_agree r.1 (runNamesB γB) (runNamesB B) $$ [$Hid $Hid']
  simp only [runNamesB, Prod.mk.injEq] at ha
  iframe Hk
  iexists B
  iframe Hw Hid' Hl Ht Hold
  unfold genCur swpGen
  rw [← hi, ← ha.2.1, ← ha.2.2.1, ← ha.2.2.2]
  iframe Hp Hi Ho Hg Hs

/-- On a crash during the rename, the writer still belongs to the same
closed swap. The live generation and stopped cases are ruled out by
separate shares. Only the closed swap supplies the new file at exactly
the old file's data. The caller keeps the old file until directory sync. -/
theorem runDefragB_crash (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (ρ : GName)
    (cur : Ino) (Dc : Data) (gd : Gen) (qo qg qs : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    £ 1 ∗ crashed (hC := (atCtxD L).goose_crashGS) ∗
      runWriterB c L γf g.γb r γB (some ρ) ∗ runMovedPinB g r ρ γB.db.ino cur ∗
      dghostVar γB.opn (DFrac.own qo) false ∗ genCur γB.db qg none ∗ swpGen γB.db qs Dc gd true ⊢
      |={⊤}=> ∃ Dl : Data, kbStageB c r.2.2.2 g.γb r.2.2.1 Dl Dc ∗ dbFileDurCI cur Dc := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  simp only [runWriterB, runMovedPinB]
  iintro ⟨Hlc, #Hcr, ⟨%P, %W, %Pk, %Pkh, %A, %Pr, %IC, %Hk, %gic, %gout, -, #Hinv⟩,
    ⟨-, Hi, Hl, Htok⟩, Hopn, Hgen, Hsw⟩
  iunfold cmtInvKcH at Hinv
  icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastR at HlastInv
  icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
  iinv Hinv with Hb Hclose
  imod lc_fupd_elim_later $$ Hlc Hb with Hb
  icases Hb with (Hb | ⟨-, Ht⟩)
  rotate_left
  · iexfalso
    iapply token_exclusive r.1 $$ Htok Ht
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%D, %Dl, %i, -, Hk, -⟩ | Hswap | ⟨#Hstp, -⟩)
  · icases dbCrashKeep_split γB.db i Dl D $$ Hk with ⟨%gd', Hgen', -⟩
    ihave %he := genCur_agree γB.db _ _ _ _ $$ [$Hgen $Hgen']
    exact absurd he (by simp)
  rotate_right
  · unfold bStopped
    icombine Hopn Hstp gives %h
    exact absurd h.2 (by decide)
  iunfold cmtSwapL at Hswap
  icases Hswap with ⟨-, -, %D, %Dl, %i, %gd', Hi', Hrec, HK, -⟩
  iunfold inoCur at Hi'
  ihave %he := ghostVar_agree γB.db.ino _ _ _ _ $$ Hi Hi'
  subst i
  iunfold swpGen at Hsw
  icases Hrec with (⟨Hs, -⟩ | ⟨Hs, Hfile⟩)
  · iunfold swpGen at Hs
    ihave %he := ghostVar_agree γB.db.swp _ _ _ _ $$ Hsw Hs
    exact absurd he (by simp)
  iunfold swpGen at Hs
  ihave %hd := ghostVar_agree γB.db.swp _ _ _ _ $$ Hsw Hs
  have he : Dc = D := congrArg Prod.fst hd
  subst D
  icases HK with (#Hr | ⟨-, HK⟩)
  · iunfold srvLive at Hl
    iunfold srvRetired at Hr
    ihave %he := dghostVar_agree ρ false _ true _ $$ Hl Hr
    exact absurd he (by decide)
  imod Hclose $$ [Htok] with -
  · inext; iright; iframe Hcr Htok
  imodintro
  iexists Dl
  iframe HK Hfile

/-- Keep the exact copied image available on both sides of the rename.
Only the new file needs the commit invariant, after the registry closes. -/
theorem runDefragB_closed (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (ρ : GName)
    (old cur : Ino) (Dc : Data) (gd : Gen) (qo qg qs : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    runDefragCrashB c L γf g r ρ old cur Dc gd qo qg qs ⊢
      dbFileDurCI old Dc ∗
        (£ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) ={⊤}=∗
          ∃ Dl : Data, kbStageB c r.2.2.2 g.γb r.2.2.1 Dl Dc ∗ dbFileDurCI cur Dc) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold runDefragCrashB
  iintro ⟨%B, #Hw, Hrow⟩
  iunfold runDefragB at Hrow
  icases Hrow with ⟨-, Hpin, Ho, Hg, Hs, Hold⟩
  iframe Hold
  iintro Hlc #Hcr
  iapply runDefragB_crash c L γf g r B ρ cur Dc gd qo qg qs $$ [$Hlc $Hcr $Hw $Hpin $Ho $Hg $Hs]

/-- The inputs to dataRunB for a defrag in flight. Return the registry
immediately and leave the choice of inode to runB_crash's joint cut. -/
theorem runDefragB_crashRow (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (ρ : GName)
    (J old cur : Ino) (x : Nat) (e : Fs.LogEntry) (Dc : Data) (gd : Gen) (qo qg qs : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗ Robust.dataRenName J old cur x e ∗
      runDefragB L g r γB ρ old cur Dc gd qo qg qs ⊢
      Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗ ∃ (hs : NamesH) (nl : Nat),
        ⌜CrashLeaves hs J go!"db" (durOldNew old cur) nl ∧ hs.cur !! go!"db" = some (.file cur)⌝ ∗
        osNames (L := atCtxD L) J (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
        commitLbOr L nl ∗ runFilesB L old cur (kbStageB c r.2.2.2 g.γb r.2.2.1) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold Robust.dataRenName
  iintro ⟨Hk, ⟨-, %h, Hn, #Hboth, %h0, %cd, %hc, -⟩, Hrow⟩
  icases runDefragB_lookup c L γf g r γB ρ old cur Dc gd qo qg qs $$ [$Hk $Hrow] with ⟨Hk, Hread⟩
  iunfold nameCrash at Hboth
  icases Hboth with ⟨%nl, #Hlb, %hleaves⟩
  iframe Hk
  iexists h, nl
  iframe Hn
  isplitr
  · ipureintro; exact ⟨hleaves, by rw [hc.1]; exact hc.2.1⟩
  isplitr
  · iunfold commitLbOr; iright; iexact Hlb
  iunfold runFilesB
  iright
  iexists Dc
  iapply runDefragB_closed c L γf g r ρ old cur Dc gd qo qg qs $$ Hread

/-- Resources the member keeps between the rename and sync. The
previously settled inode is still the one recorded at the last sync.
No field of the snapshot ticket changes during this interval. -/
def runPendingB (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (ρ : GName) (J old : Ino) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (B : BNames) (cur : Ino) (x : Nat) (e : Fs.LogEntry) (D : Data) (gd : Gen) (qo qg qs : Qp),
    runReceiptB γf (runLoanIdB B J cur D gd qo qg qs) ∗ Robust.dataRenName J old cur x e ∗
    runDefragB L g r B ρ old cur D gd qo qg qs)

instance runPendingB_timeless (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (ρ : GName) (J old : Ino) :
    Timeless (runPendingB L γf g r ρ J old) := by
  unfold runPendingB Robust.dataRenName nameCrash; infer_instance

/-- Crash recovery needs only the member's half of the receipt. -/
theorem runPendingB_crash (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (ρ : GName) (J old : Ino) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗ runPendingB L γf g r ρ J old ⊢
      Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗ ∃ (cur : Ino) (hs : NamesH) (nl : Nat),
        ⌜CrashLeaves hs J go!"db" (durOldNew old cur) nl ∧ hs.cur !! go!"db" = some (.file cur)⌝ ∗
        osNames (L := atCtxD L) J (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
        commitLbOr L nl ∗ runFilesB L old cur (kbStageB c r.2.2.2 g.γb r.2.2.1) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold runPendingB
  iintro ⟨Hk, %B, %cur, %x, %e, %D, %gd, %qo, %qg, %qs, -, Hn, Hrow⟩
  icases runDefragB_crashRow c L γf g r B ρ J old cur x e D gd qo qg qs $$ [$Hk $Hn $Hrow] with ⟨Hk, Hr⟩
  iframe Hk
  iexists cur
  iexact Hr

/-- The three linear fields of a running member move together. A snapshot
can be taken while defrag is waiting for sync. Only the snapshot rename
changes rn and requires the cell's permission. -/
def runDbWindowB (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (R : Roots) (WLb : Nat → IProp GF) (J old : Ino) (hs : NamesH)
    (x : Option w64) (rn : Option Nat) (V : Option Data)
    (r : GName × Ino × Option Nat × GName) (owner : Option GName)
    (idle : IProp GF := runIdleB γf) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iprop((idle ∗ runDbB c L g R WLb J old hs x rn V ∗
          runFileB g r.2.1 r.1 old r.2.2.1 r.2.2.2 owner ∗ runTokenB r.1 owner) ∨
        ∃ ρ : GName, ⌜owner = some ρ ∧ rn = none⌝ ∗ runPendingB L γf g r ρ J old)

section window
variable (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (R : Roots) (WLb : Nat → IProp GF) (J old : Ino) (hs : NamesH)
    (x : Option w64) (rn : Option Nat) (V : Option Data)
    (r : GName × Ino × Option Nat × GName) (owner : Option GName)

/-- Both crash paths use the same registry opening. Only the settled
path uses the old name history. During a swap the rename supplies its
own history and commit bound, even if the caller never returns. -/
theorem runDbWindowB_read (nl : Nat) (hc : CrashLeaves hs J go!"db" (durNamed old) nl)
    (hcur : hs.cur !! go!"db" = some (.file old)) (idle : IProp GF := runIdleB γf) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    Robust.dataReg g.γO (recSlotB c L γf g.γb) ∗ Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗
      runDbWindowB c L γf g R WLb J old hs x none V r owner idle ∗ commitLbOr L nl ⊢
    Robust.dataReg g.γO (recSlotB c L γf g.γb) ∗ Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗
      ∃ (cur : Ino) (h : NamesH) (n : Nat),
        ⌜CrashLeaves h J go!"db" (durOldNew old cur) n ∧ h.cur !! go!"db" = some (.file cur)⌝ ∗
        osNames (L := atCtxD L) J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗
        commitLbOr L n ∗ runFilesB L old cur (kbStageB c r.2.2.2 g.γb r.2.2.1) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold runDbWindowB
  iintro ⟨Ho, Hk, Hw, Hlb⟩
  icases Hw with (⟨-, Hn, Hf, Ht⟩ | ⟨%ρ, -, Hp⟩)
  · icases runFileB_read c L γf g r.2.1 r.1 old r.2.2.1 r.2.2.2 owner
      $$ [$Ho $Hk $Hf $Ht] with ⟨Ho, Hk, Hci, Ht⟩
    iframe Ho Hk
    iexists old, hs, nl
    isplitr
    · ipureintro; exact ⟨crashLeaves_mono hc (fun _ hv => Or.inr hv), hcur⟩
    isplitl [Hn]
    · cases x <;> iExactEq Hn <;> rfl
    iframe Hlb
    iunfold runFilesB; ileft
    isplitr; · ipureintro; rfl
    iexists r.1; iframe Hci Ht
  iframe Ho
  iapply runPendingB_crash c L γf g r ρ J old $$ [$Hk $Hp]

end window
end defrag

/-- **The born store's body at the abstract state `d`, in the sub-state `ph`** (I-B, I-L, I-S, I-F; see the module
docstring; β, ledger dcfe8e551e: timeless, its handles `dataHandB`'s, tied by pins). In `ropen` and `run`, `d` is the
state at the open (S2): the backend's commits move only the payload, in the record or the commit invariant. The payload
is at the provenance `d.prov` (`WDOk`'s; ledger route (i)). (Ledger 42423a0f48c) The `rest` arm is the one formula
`RestDBwP`'s core (any depth of the spine, `d.db` possibly `none`, the floor's authority alone then) with its image row
at the guard `n < 3` (the data's stage `n` in the boot window, below `bootClosed`, `dataRepB`) and (Data/K1 step 4) `removeBackendDurably`'s
window, a value of the snapshot directory's row, only at the boot rest `n = 0`. The `rest` arm holds no later credit (a crash can follow the
open at once); the others, entered by code steps, hold one for the crash law to read the registry (`dataHBB`) besides
the crash lemmas' own. Each arm with its handles is the arm's full form (`bornRestF`, `bornROpenF`, `bornRenF`,
`bornRunF`: `bornRest_join`, `bornROpen_revive`, `bornRen_revive`, `bornRun_revive`). (Coordinator 2026-12-12, option
(A); I-S, I-W) An index saved whose `.snap.db` is gone meets the removal law's live form `rmLiveB γf WLb` (the WAL's
commit lower bound `WLb`, which the store keeps across the WAL's moves; `RestDB`'s `rmLawW w d` at the open,
`rmLiveB_of_law`, and back beside the crashed WAL at the crash, `rmLawW_of_live`). (I-B, I-W; ledger "The born store's
`ropen` arm", Data/K1 lead 44, item 5) The rest arm's pin row: the boot WAL `w0` without a record only at the boot rest,
and a data without a backend only beside such a WAL (`dataOpenB`'s `hdbw`, K1's `Node.born`), so a restart (stage 3)
always finds the backend. `ropen`'s pending fact `dbPendB` (ledger, same entry) allows the crash to lose the open's
create only at stage 0.

The running member is installed with `defrag = true` when the server
keeps the other half of the permit. An opener without a server cell
continues to hold only settled files. -/
def dataBodyB (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (WLb : Nat → IProp GF) (n : Nat) (d : DA) (ph : BornPh) (defrag : Bool := false) : IProp GF :=
  match ph with
  | .rest v p k s hd => iprop(restCB c eqD (n < 3) (bornWin v n) (rmLiveB γf WLb) L g.γR g.γM d p k s ∗
      orow d.db (fun D => letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; dsKBFZ c γf (n = 0) d.prov D D)
        (letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; iprop(∃ f : Nat, floorAuth γf f ∗ ⌜n = 0 → f = 0⌝)) ∗
      monoNatAuthOwn g.γb (1 : Qp).half n ∗
      ∃ w0 : Robust.WalAbs, walBootPin γf w0 ∗
        ⌜(noRecord w0 → n = 0 ∨ (n = 1 ∧ hd = true ∧ ∃ D, d.db = some D ∧ ¬ bkPreImageU D)) ∧
          (d.db = none → n = 0 ∧ noRecord w0) ∧
          (n = 1 → ∃ D, d.db = some D ∧ ¬ bkPreImageU D) ∧
          -- (I-W; WAL lead 79, codex-1 #92 7681107537) the pinned boot WAL at rest: a record is a synced record
          (¬ noRecord w0 → Skel.Model.walSyncedPos (walOf w0))⌝)
  | .ropen js0 γo0 γc0 odb owner =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
      iprop(⌜d.pend = .none ∧ d.ren = .none⌝ ∗
        (∃ (R : Roots) (jd jm js i0 : Ino) (hd hm hs : NamesH) (D : backend.Data) (M : GMap w64 backend.Data)
            (E : GMap w64 Unit) (γo γc : GName) (nl : Nat),
          ⌜(c.dd, jd) ∈ R ∧ lvlOwnP jd hd go!"member" true ∧ dbPendB js hs nl (some i0) (n = 0 ∧ odb = none) ∧
            d.db = some D ∧ hs.cur !! go!"db" = some (.file i0) ∧
            (∀ (j : Nat) (D' : backend.Data), d.snaps !! j = some D' →
              ∃ (k : w64) (D'' : backend.Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D') ∧
            js0 = js ∧ γo0 = γo ∧ γc0 = γc ∧ (n = 0 → metaIdx D = W64 0) ∧ (n = 1 → ¬ bkPreImageU D)⌝ ∗
          Robust.dataPin g.γR R ∗ ([∗map] k ↦ D' ∈ M, imgPinB g k D') ∗
          linkCopy L jd go!"member" (some go!"snap") (jm, hm) ∗
          osSpineDur jd [go!"member"] jm ∗ osSpineDur jm [go!"snap"] js ∗ osSpineDur jd [go!"member", go!"snap"] js ∗
          osNames (L := Robust.atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd ∗ touchLeft hd ∗
          osNames (L := Robust.atCtxD L) jm (.except [go!"snap"]) (DFrac.own 1) hm ∗ touchLeft hm ∗
          snapCallCB L (c.toN R) ∗
          osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗ commitLbOr L nl ∗
          ropenPinB g i0 D γo d.prov γc owner ∗ tokQ γo ∗ £ 1 ∗ £ 1 ∗ £ 1 ∗
          □ (∀ D0 : backend.Data, ⌜d.db = some D0⌝ → monoNatLbOwn γc (uint.nat (metaIdx D0))) ∗
          -- (I-S; codex-1 #92 7682113143, WAL lead 88) past the boot (`3 ≤ n`, a restart's open) the open raised the
          -- floor to the opened index: its receipt on `γf`, what a closed restart's run row takes
          □ (⌜3 ≤ n⌝ → ∀ D0 : backend.Data, ⌜d.db = some D0⌝ → monoNatLbOwn γf (uint.nat (metaIdx D0))) ∗
          snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True)) (rmLiveB γf WLb) M E ∗
          floorCeilB γf γc (uint.nat (metaIdx D)) ∗ dataRootCB c L R))
  | .ren j =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
      iprop(∃ (Dn Ds : backend.Data), ⌜d.pend = .none ∧ d.ren = some j ∧ d.db = some Dn ∧ d.snaps !! j = some Ds ∧
          uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx Ds) ∧ uint.nat (metaIdx Dn) ≤ j⌝ ∗
        (∃ (R : Roots) (jd jm js i0 is : Ino) (hd hm : NamesH) (xr : Nat) (er : Fs.LogEntry)
            (M : GMap w64 backend.Data) (E : GMap w64 Unit) (Dl : backend.Data) (k : w64) (dq : DFrac),
          ⌜(c.dd, jd) ∈ R ∧ lvlOwnP jd hd go!"member" true ∧
            (∀ (k : w64), uint.nat k = j → M !! k = none) ∧
            (∀ (j' : Nat) (D' : backend.Data), j' ≠ j → d.snaps !! j' = some D' →
              ∃ (k : w64) (D'' : backend.Data), uint.nat k = j' ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D') ∧
            uint.nat k = j⌝ ∗
          Robust.dataPin g.γR R ∗ ([∗map] k' ↦ D' ∈ M, imgPinB g k' D') ∗
          linkCopy L jd go!"member" (some go!"snap") (jm, hm) ∗
          osSpineDur jd [go!"member"] jm ∗ osSpineDur jm [go!"snap"] js ∗ osSpineDur jd [go!"member", go!"snap"] js ∗
          osNames (L := Robust.atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd ∗ touchLeft hd ∗
          osNames (L := Robust.atCtxD L) jm (.except [go!"snap"]) (DFrac.own 1) hm ∗ touchLeft hm ∗
          snapCallCB L (c.toN R) ∗
          osPathS (L := Robust.atCtxD L) R (config.snapDirOf c.dd) dq js ∗
          Robust.dataRenName js i0 is xr er ∗ bornRenSrc c L j js is xr er ∗
          bbolt.fileHoldsMDurC i0 Dn ∗ bbolt.fileHoldsMDurC is Ds ∗
          kbCapB c γf g.γb d.prov Dl Dn ∗ dbCertS c.γ d.prov Dn ∗
          dsKB c.γ (some j) Ds Ds ∗ dbCertS c.γ (some j) Ds ∗
          imgPinB g k Ds ∗ £ 1 ∗
          snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True)) (rmLiveB γf WLb) M E ∗
          dataRootCB c L R))
  | .running x p u r logged owner mode =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
      iprop(⌜d.pend = .none ∧ runRenOk x d.ren (renImageB d.ren d.snaps) ∧
          (∀ j : w64, x = some j → u < uint.nat j) ∧ logged = d.ren.isSome⌝ ∗
        (∃ (R : Roots) (jd jm js i0 : Ino) (hd hm hs : NamesH) (γt γk γl γh γc : GName) (nl : Nat),
          ⌜(c.dd, jd) ∈ R ∧ lvlOwnP jd hd go!"member" true ∧ CrashLeaves hs js go!"db" (durNamed i0) nl ∧
            hs.cur !! go!"db" = some (.file i0) ∧ r = (γt, runOpenedB owner r.2.1 i0, d.prov, γc) ∧ n ≠ 1⌝ ∗
          Robust.dataPin g.γR R ∗
          linkCopy L jd go!"member" (some go!"snap") (jm, hm) ∗
          osSpineDur jd [go!"member"] jm ∗ osSpineDur jm [go!"snap"] js ∗ osSpineDur jd [go!"member", go!"snap"] js ∗
          osNames (L := Robust.atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd ∗ touchLeft hd ∗
          osNames (L := Robust.atCtxD L) jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) hm ∗ runMemberRest L jm hm p ∗
          snapCallCB L (c.toN R) ∗
          (let rest := iprop(token γk ∗ £ 1 ∗ £ 1 ∗ £ 1 ∗
               runLendB c L g R x d.ren ∗ floorCeilB γf γc u ∗ dataRootCB c L R ∗
               -- I-B. The second half from open stays here until durable replacement.
               (∃ pv : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half pv))
           match defrag with
           | false => iprop(runDbB c L g R WLb js i0 hs x d.ren (renImageB d.ren d.snaps) ∗ commitLbOr L nl ∗
               runFileB g r.2.1 γt i0 d.prov γc owner ∗ Robust.dataPinK g.γS (γk, γl, γh) ∗ runTokenB γt owner ∗ rest)
           | true => iprop(runDbWindowB c L γf g R WLb js i0 hs x d.ren (renImageB d.ren d.snaps)
               (γt, r.2.1, d.prov, γc) owner ∗ commitLbOr L nl ∗ Robust.dataPinK g.γS (γk, γl, γh) ∗ rest))) ∗
        ([∗map] j ↦ D' ∈ d.snaps, ∃ (k : w64) (V : backend.Data),
          ⌜uint.nat k = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗ snapSaved c.γsd k ∗ imgPinB g k V) ∗
        □ (∀ D0 : backend.Data, ⌜d.db = some D0⌝ → monoNatLbOwn γf (uint.nat (metaIdx D0))))

/-- (G5 data post, ledger cefc90390e as amended by amendment 5) **A commit lower bound at an optional index**: `WLb j`
(persistently) at `some j`, nothing at `none`. The born store's representation holds it at the rename and at the
provenance, so its crash law gives `□ ∀ j, ⌜ren = some j ∨ prov = some j⌝ -∗ WLb j`. -/
def optLb (WLb : Nat → IProp GF) : Option Nat → IProp GF
  | none => iprop(True)
  | some j => iprop(□ WLb j)

instance optLb_persistent (WLb : Nat → IProp GF) (o : Option Nat) : Persistent (optLb WLb o) := by
  cases o <;> simp only [optLb] <;> infer_instance

instance optLb_timeless (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (o : Option Nat) :
    Timeless (optLb WLb o) := by
  cases o <;> simp only [optLb] <;> infer_instance

theorem optLb_some (WLb : Nat → IProp GF) (j : Nat) : optLb WLb (some j) ⊢ WLb j := by
  iintro #H
  simp only [optLb]
  iexact H

/-- (I-B, I-S; ledger "T3 restart consumer", "The open's flag") **A bound's weakening**: `optLb` is monotone in its
bound. -/
theorem optLb_mono (W W' : Nat → IProp GF) (h : ∀ j, W j ⊢ W' j) (o : Option Nat) : optLb W o ⊢ optLb W' o := by
  cases o with
  | none => simp only [optLb]; iintro -; ipureintro; trivial
  | some j =>
    simp only [optLb]
    iintro #H !>
    iapply h j
    iexact H

/-- (I-B, I-S) **The born store's bound at the plain `WLb`**: the representation's `WLb j ∨ NRw` at `NRw := False`. -/
theorem optLb_orFalse (WLb : Nat → IProp GF) (o : Option Nat) :
    optLb (fun j => iprop(WLb j ∨ False)) o ⊢ optLb WLb o :=
  optLb_mono _ _ (fun j => by
    iintro (H | H)
    · iexact H
    · iexfalso; iexact H) o

/-- (I-B, I-S) **A plain `WLb` bound at the born store's `WLb j ∨ NRw`** (the producers' left arm). -/
theorem optLb_orInl (WLb : Nat → IProp GF) (NRw : IProp GF) (o : Option Nat) :
    optLb WLb o ⊢ optLb (fun j => iprop(WLb j ∨ NRw)) o :=
  optLb_mono _ _ (fun j => by iintro H; ileft; iexact H) o

/-- A defrag borrower knows which writer was installed, independently
of the snapshot ticket, the removal ceiling and the directory probe.
The logged bit excludes an in-flight snapshot rename. -/
def BornPh.writer : BornPh → Option ((GName × Ino × Option Nat × GName) × Bool × Option GName)
  | .running _ _ _ r logged owner _ => some (r, logged, owner)
  | _ => none

def runKeyB (key : GName) (ph : BornPh) : IProp GF :=
  ghostVar key (1 : Qp).half ph.writer

instance runKeyB_timeless (key : GName) (ph : BornPh) :
    Timeless (runKeyB (GF := GF) key ph) := by
  unfold runKeyB; infer_instance

/-- Only a running backend can be handed to the defrag thread. -/
def BornPh.mode : BornPh → Option GName
  | .running _ _ _ _ _ _ mode => mode
  | _ => none

/-- The at-boot representation owns a one-shot. Publication freezes
it at a key for the rest of this generation, across writer changes. -/
def bornMarkB (g : DataGB) : Option GName → IProp GF
  | none => dghostVar (gqOf g.γv) (DFrac.own 1) (none : Option GName)
  | some key => dghostVar (gqOf g.γv) DFrac.discard (some key)

instance bornMarkB_timeless (g : DataGB) (m : Option GName) : Timeless (bornMarkB (GF := GF) g m) := by
  cases m <;> simp only [bornMarkB] <;> infer_instance

/-- The public store keeps the mark. A private, temporarily settled
representation may expose just the original take row. -/
abbrev bornTakeRowB (g : DataGB) (γf : GName) (WLb : Nat → IProp GF)
    (ph : BornPh) (live : Bool) (key : Option GName) : IProp GF :=
  match live, key with
  | true, none => iprop(takeRowB g γf WLb ph.inst ∗ bornMarkB g ph.mode)
  | true, some k => iprop(takeRowB g γf WLb ph.inst ∗ ⌜ph.mode = some k⌝)
  | false, _ => takeRowB g γf WLb ph.inst

instance bornTakeRowB_timeless (g : DataGB) (γf : GName) (WLb : Nat → IProp GF) [∀ k, Timeless (WLb k)]
    (ph : BornPh) (live : Bool) (key : Option GName) : Timeless (bornTakeRowB g γf WLb ph live key) := by
  cases live <;> cases key <;> simp only [bornTakeRowB] <;> infer_instance

abbrev bornModeB (live : Bool) (key : Option GName) (ph : BornPh) : Option GName :=
  match live, key with
  | true, none => ph.mode
  | _, _ => key

/-- **The born store's representation** (I-B): the abstract state's half at `γd` (the member invariant holds the
other), the view's half at the sub-state, and the body there; (G5) the commit lower bounds `WLb` at the rename and the
provenance (`optLb`), or (I-S; ledger "T3 restart consumer", "The open's flag") the WAL's non-return witness `NRw` there
(a T3 rename lies above the WAL's durable commit; `False` until the torn flag lands); (ledger d5730d0312c) the taken-index row at the sub-state's install in flight (`takeRowB … ph.inst`, ledger "the live
install's lend": a live take's index is the run arm's `x`); (ledger 42423a0f48c, Data/K1 step 4; I-B, I-F) half the authority of the data's one-way stage
counter `g.γb` at `n` (Data/K1 P1: the other half is the `rest` arm's, or the running backend's payload's, `kbStageB`,
in the open's record, the commit invariant or the `ren` arm) (0: the boot rest of a fresh start, where the removal window may be open; 1: opened at boot; 2:
`Finalize` ran; 3: closed at the narrowing at `Start`, minting `bootClosed g.γb` for the WAL's first record), the body's
image row at the guard `n < 3` (the db may be a boot-window state); (Data/K1 step 4, ledger fdcd861410f; I-F) beside it
`preFinB g.γpf g.γb n`: the `Finalize` token given up at 2, or the stage below 2. -/
def dataRepB (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB)
    (γd γf : GName) (WLb : Nat → IProp GF) (NRw : IProp GF := iprop(False)) (defrag : Option GName := none) (live : Bool := true) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∃ d : DA, dataAbsU γd (1 : Qp).half d ∗ optLb (fun j => iprop(WLb j ∨ NRw)) d.ren ∗
    optLb (fun j => iprop(WLb j ∨ NRw)) d.prov ∗
    ghostVar g.γpv (1 : Qp).half (d.prov, d.db) ∗ recRowB g.γrc γf WLb d ∗
    ∃ n : Nat, monoNatAuthOwn g.γb (1 : Qp).half n ∗ preFinB g.γpf g.γb n ∗
    ∃ ph : BornPh, ghostVar g.γv (1 : Qp).half ph ∗ bornTakeRowB g γf WLb ph live defrag ∗
      (match bornModeB live defrag ph with
       | none => dataBodyB c eqD L γf g WLb n d ph
       | some key => iprop(runKeyB key ph ∗ dataBodyB c eqD L γf g WLb n d ph true)))

/-- **The born store's invariant** (`ImgR.Specs.dataOpen`'s `DS`; persistent; I-B): the representation, or the crashed
side with the token `g.γt` (`tokD`; the crash law spends it closing the invariant); the names carried by the floor's name
(`gnAtB`); the file system's configuration and the data directory's length bound (the crash lemmas' `hfs`, `hdf`: the
deployment's, as `dataStoreInvU`'s); (β) the handles (`dataHandB`); (I-S; WAL lead 60) the member's floor registry, held
at the store's floor `γf` while the store is open (`floorInvB`; the open registers `γf`, the crash law takes it back). -/
def dataStoreB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) (NRw : IProp GF := iprop(False)) (defrag : Option GName := none) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(inv dataBN iprop(dataRepB c eqD L g γd γf WLb NRw defrag true ∨
      (crashed (hC := (Robust.atCtxD L).goose_crashGS) ∗ token g.γt)) ∗
    ⌜gnAtB g γf ∧ (∃ cx, theFs GF = some cx) ∧ DirFits c.dd⌝ ∗ dataHandB c img L γf WLb g ∗
    floorInvB c.γr c.γsd γd γf)

instance dataStoreB_persistent (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) (NRw : IProp GF) (defrag : Option GName) :
    Persistent (dataStoreB (G := G) c img eqD L g γd γf WLb NRw defrag) := by
  unfold dataStoreB; infer_instance

theorem dataStoreB_hand (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) : dataStoreB (G := G) c img eqD L g γd γf WLb ⊢ dataHandB c img L γf WLb g := by
  iintro H
  iunfold dataStoreB at H
  icases H with ⟨-, -, #H, -⟩
  iexact H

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
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∃ g : DataGB, dataStoreB c img eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
    ∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p)

/-- **`CodeD` at a restart, the stage closed** (I-B, I-F; ledger "The restart's code handle carries `bootClosed`"): `CodeDB`'s
content and `□ bootClosed g.γb` at the same names `g` (the restart's open is beside a WAL with a record, so the data's
stage is closed: `dataOpenB_pin`'s guard). The member contract's `CodeD` (only the restart's open produces it). -/
def CodeDBc (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∃ g : DataGB, dataStoreB c img eqD L g γd γf WLb ∗ □ bootClosed g.γb ∗ runPermitB γf ∗
    ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
    ∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p)

/-- `CodeDBc` lends `CodeDB` (its `bootClosed` kept), and takes it back at the same names (`gnAtB`). -/
theorem CodeDBc_split (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF) :
    CodeDBc c img eqD L γd γf WLb ⊢ CodeDB c img eqD L γd γf WLb ∗
      (CodeDB c img eqD L γd γf WLb -∗ CodeDBc c img eqD L γd γf WLb) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold CodeDBc at H
  icases H with ⟨%g, #Hs, #Hb, Hpermit, Hv, Hpv⟩
  isplitl [Hv Hpv]
  · iunfold CodeDB; iexists g; iframe Hs Hv Hpv
  iintro H
  iunfold CodeDB at H
  icases H with ⟨%g', #Hs', Hv, Hpv⟩
  ihave #Hs1 := Hs
  ihave #Hs1' := Hs'
  iunfold dataStoreB at Hs1 Hs1'
  icases Hs1 with ⟨-, ⟨%hg, -⟩, -⟩
  icases Hs1' with ⟨-, ⟨%hg', -⟩, -⟩
  have e := gnAtB_agree hg hg'
  subst e
  iunfold CodeDBc
  iexists g; iframe Hs Hb Hpermit Hv Hpv

/-! ### Timelessness of the body -/

instance touchLeft_timelessB (L : GooseLocalGS GF) (h : NamesH) :
    Timeless (touchLeft (hG := ⟨G, Robust.atCtxD L⟩) h) := by
  unfold touchLeft trFile mcellsAny cellsR; infer_instance

instance runMemberRest_timeless (L : GooseLocalGS GF) (j : Ino) (h : NamesH) (p : Option (Ino × NamesH)) :
    Timeless (runMemberRest (G := G) L j h p) := by
  cases p <;> simp only [runMemberRest] <;> infer_instance

instance osPathS_timelessB (L : GooseLocalGS GF) (R : Roots) (p : GoString) (dq : DFrac) (j : Ino) :
    Timeless (osPathS (L := Robust.atCtxD L) R p dq j) := by
  haveI : ∀ j cs dq j', Timeless (osSpine (L := Robust.atCtxD L) j cs dq j') := fun j cs dq j' =>
    snapCrash.osSpine_timelessR (hG := ⟨G, Robust.atCtxD L⟩) j cs dq j'
  unfold osPathS; infer_instance

instance snapCallCB_timeless (L : GooseLocalGS GF) (cN : Robust.DataN) : Timeless (snapCallCB L cN) := by
  unfold snapCallCB; infer_instance

instance dataRootCB_timeless (c : DataNU) (L : GooseLocalGS GF) (R : Roots) : Timeless (dataRootCB c L R) := by
  haveI := fun j cs j' => Robust.osSpineDur_timeless (hG := ⟨G, Robust.atCtxD L⟩) j cs j'
  unfold dataRootCB; infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
instance linkCopy_timeless (L : GooseLocalGS GF) (j : Ino) (child : GoString) (gc : Option GoString)
    (x : Ino × NamesH) : Timeless (linkCopy L j child gc x) := by
  cases gc <;> simp only [linkCopy] <;> infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
instance linkKeep_timeless (L : GooseLocalGS GF) (j : Ino) (child : GoString) (kq : Option Qp)
    (x : Ino × NamesH) : Timeless (linkKeep L j child kq x) := by
  cases kq <;> simp only [linkKeep, orow_some, orow_none] <;> infer_instance

set_option synthInstance.maxHeartbeats 1000000 in
instance lvlLink_timeless (L : GooseLocalGS GF) (j : Ino) (h : NamesH) (child : GoString) (o : Option (Ino × NamesH))
    (gc : Option GoString) (kq : Option Qp) (pk : Bool) : Timeless (lvlLink L j h child o gc kq pk) := by
  haveI := fun j cs j' => Robust.osSpineDur_timeless (hG := ⟨G, Robust.atCtxD L⟩) j cs j'
  cases pk <;> simp only [lvlLink] <;> infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
instance lvlRow_timeless (L : GooseLocalGS GF) (j : Ino) (h : NamesH) (child : GoString)
    (o : Option (Ino × NamesH)) (w : Bool) (pk : Bool) (top : Bool) (gc : Option GoString) (kq : Option Qp) :
    Timeless (lvlRow L j h child o w pk top gc kq) := by
  unfold lvlRow; cases w <;> simp only [lvlTouch] <;> infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
instance dbRowP_timeless (c : DataNU) (o : Prop) (L : GooseLocalGS GF) (hs : NamesH) (d : DA) :
    Timeless (dbRowP c o L hs d) := by
  unfold dbRowP; infer_instance

instance commitLbOr_timeless (L : GooseLocalGS GF) (n : Nat) : Timeless (commitLbOr L n) := by
  unfold commitLbOr; infer_instance

instance rmWinRow_timeless (L : GooseLocalGS GF) (js : Ino) (hs : NamesH) (u : Option NamesH) :
    Timeless (rmWinRow L js hs u) := by
  unfold rmWinRow; cases u <;> simp only [orow] <;> infer_instance

instance dataRootCBw_timeless (c : DataNU) (L : GooseLocalGS GF) (R : Roots) (os : Option (Ino × NamesH))
    (q : Option Qp) (pk : Bool) : Timeless (dataRootCBw c L R os q pk) := by
  haveI := fun j cs j' => Robust.osSpineDur_timeless (hG := ⟨G, Robust.atCtxD L⟩) j cs j'
  unfold dataRootCBw; infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
instance restCB_timeless (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop) (W : Ino × NamesH → Option NamesH → Prop)
    (Rm : w64 → IProp GF) [∀ k, Timeless (Rm k)]
    (L : GooseLocalGS GF) (γR γM : GName) (d : DA) (P : Option ProbeW) (K : Option LinkW) (S : Option (Ino × NamesH)) :
    Timeless (restCB c eqD o W Rm L γR γM d P K S) := by
  haveI := fun j cs j' => Robust.osSpineDur_timeless (hG := ⟨G, Robust.atCtxD L⟩) j cs j'
  unfold restCB Robust.dataPin; infer_instance

instance bornRenSrc_timeless (c : DataNU) (L : GooseLocalGS GF) (j : Nat) (js is : Ino) (xr : Nat)
    (er : Fs.LogEntry) : Timeless (bornRenSrc c L j js is xr er) := by
  unfold bornRenSrc nameCrash; infer_instance

instance dataRenName_timelessB (L : GooseLocalGS GF) (J i0 is : Ino) (xr : Nat) (er : Fs.LogEntry) :
    Timeless (Robust.dataRenName (hG := ⟨G, Robust.atCtxD L⟩) J i0 is xr er) := by
  unfold Robust.dataRenName nameCrash; infer_instance

instance lendBB_timeless (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (R : Roots) (x : Option w64) :
    Timeless (lendBB c L g R x) := by
  cases x <;> simp only [lendBB] <;> (try unfold nameCrash bbolt.fileHoldsMDurS) <;> infer_instance

set_option synthInstance.maxSize 4096 in
instance runDbB_timeless (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (R : Roots)
    (WLb : Nat → IProp GF) [∀ k, Timeless (WLb k)]
    (js i0 : Ino) (hs : NamesH) (x : Option w64) (rn : Option Nat) (V : Option backend.Data) :
    Timeless (runDbB c L g R WLb js i0 hs x rn V) := by
  cases x <;> cases rn <;> simp only [runDbB] <;> infer_instance

section window
variable (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (R : Roots) (WLb : Nat → IProp GF) (J old : Ino) (hs : NamesH)
    (x : Option w64) (rn : Option Nat) (V : Option Data)
    (r : GName × Ino × Option Nat × GName) (owner : Option GName)

instance runDbWindowB_timeless [∀ j, Timeless (WLb j)] :
    Timeless (runDbWindowB c L γf g R WLb J old hs x rn V r owner) := by
  unfold runDbWindowB; infer_instance

end window

instance runLendB_timeless (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (R : Roots)
    (x : Option w64) (rn : Option Nat) : Timeless (runLendB c L g R x rn) := by
  cases x <;> cases rn <;> simp only [runLendB] <;> infer_instance

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 8000000 in
set_option maxHeartbeats 8000000 in
/-- (β) **The body is timeless** (what a crash law with no later credit needs: `dataStoreR_crash.spec`'s `={⊤}=∗`). -/
instance dataBodyB_timeless (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (n : Nat) (d : DA) (ph : BornPh) (defrag : Bool) :
    Timeless (dataBodyB c eqD L γf g WLb n d ph defrag) := by
  haveI := fun j cs j' => Robust.osSpineDur_timeless (hG := ⟨G, Robust.atCtxD L⟩) j cs j'
  haveI : ∀ k, Timeless (rmLiveB (GF := GF) γf WLb k) := fun k => rmLiveB_timeless γf WLb k
  haveI : ∀ k, Timeless (snapSaved (hG := ⟨G, Robust.atCtxD L⟩) c.γsd k) := fun k => by
    unfold snapSaved; infer_instance
  haveI : ∀ r Dl Dn, Timeless (kbCapB (hG := ⟨G, Robust.atCtxD L⟩) c γf g.γb r Dl Dn) := fun r Dl Dn => by
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; exact kbCapB_timeless c γf g.γb r Dl Dn
  cases ph <;> (try cases defrag) <;> simp only [dataBodyB] <;> (try unfold Robust.dataPin) <;> infer_instance

instance dataRepB_timeless (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (NRw : IProp GF)
    [Timeless NRw] (defrag : Option GName) (live : Bool) : Timeless (dataRepB c eqD L g γd γf WLb NRw defrag live) := by
  haveI : ∀ n d ph, Timeless (match bornModeB live defrag ph with
       | none => dataBodyB c eqD L γf g WLb n d ph
       | some key => iprop(runKeyB key ph ∗ dataBodyB c eqD L γf g WLb n d ph true)) := by
    intro n d ph
    cases bornModeB live defrag ph <;> simp only <;> infer_instance
  unfold dataRepB; infer_instance

/-! ### The arms' full forms (the body with its handles) -/

/-- (β; ledger 42423a0f48c) **The `rest` arm's full form**: `RestDBwP` at the guard `o`, the window's `W`, and the removal law's live
form, and the payload at `(D, D)` when `d` holds a backend `D` (the floor's authority alone when not), the floor 0 at `z`
(the rest arm's `n = 0`, ledger "The floor is 0 at the boot rest"). -/
def bornRestF (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γf : GName) (WLb : Nat → IProp GF) (o z : Prop) (W : Ino × NamesH → Option NamesH → Prop)
    (d : DA) (P : Option ProbeW := none) (K : Option LinkW := none) (S : Option (Ino × NamesH) := none) : IProp GF :=
  iprop(RestDBwP c img eqD o W (rmLiveB γf WLb) L d P K S ∗
    orow d.db (fun D => letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; dsKBFZ c γf z d.prov D D)
      (letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; iprop(∃ f : Nat, floorAuth γf f ∗ ⌜z → f = 0⌝)))

/-- (β) **The `ropen` arm's full form**: `RestDB`'s rows with the file lent to the open's record (`bkRecAt` at the
payload, its crashed side's token, two later credits). -/
def bornROpenF (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γf γs : GName) (WLb : Nat → IProp GF) (o : Nat)
    (d : DA) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(⌜d.pend = .none ∧ d.ren = .none⌝ ∗
    (∃ (R : Roots) (jd jm js i0 : Ino) (hd hm hs : NamesH) (D : backend.Data) (M : GMap w64 backend.Data)
        (E : GMap w64 Unit) (KB IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF)
        (gic gout γo γc : GName) (P : BParams) (W Pk : BNames → IProp GF) (nl : Nat),
      ⌜(c.dd, jd) ∈ R ∧ lvlOwnP jd hd go!"member" true ∧ dbPendB js hs nl (some i0) (o = 0) ∧
        d.db = some D ∧ hs.cur !! go!"db" = some (.file i0) ∧
        (∀ (j : Nat) (D' : backend.Data), d.snaps !! j = some D' →
          ∃ (k : w64) (D'' : backend.Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D') ∧
        (o = 0 → metaIdx D = W64 0)⌝ ∗
      linkCopy L jd go!"member" (some go!"snap") (jm, hm) ∗
      osSpineDur jd [go!"member"] jm ∗ osSpineDur jm [go!"snap"] js ∗ osSpineDur jd [go!"member", go!"snap"] js ∗
      osNames (L := Robust.atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd ∗ touchLeft hd ∗
      osNames (L := Robust.atCtxD L) jm (.except [go!"snap"]) (DFrac.own 1) hm ∗ touchLeft hm ∗
      Robust.dataSnapCall L (c.toN R) ∗
      osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗ commitLbOr L nl ∗
      bkRecAt i0 D KB IC Out gic gout γo (gqOf γo) P W Pk ∗
      (∀ Dl Dn, KB Dl Dn -∗ kbStageB c γc γs d.prov Dl Dn) ∗ tokQ γo ∗ £ 1 ∗ £ 1 ∗
      □ (∀ D0 : backend.Data, ⌜d.db = some D0⌝ → monoNatLbOwn γc (uint.nat (metaIdx D0))) ∗
      snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd (img L) (rmLiveB γf WLb) M E ∗
      floorCeilB γf γc (uint.nat (metaIdx D)) ∗ dataRootU c L R) ∗
    idPfxInv c.gen c.pfx)

/-- (β) **The `ren j` arm's full form**: the old backend closed with its durable file, the image's file, the rename's
pair promise on `db` and its source's record, both data's payloads, the image's certificate, and (for the lost
rename's revival, `reviveG`) a share of the snapshot directory's path. -/
def bornRenF (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γf γs : GName) (WLb : Nat → IProp GF) (d : DA)
    (j : Nat) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∃ (Dn Ds : backend.Data), ⌜d.pend = .none ∧ d.ren = some j ∧ d.db = some Dn ∧ d.snaps !! j = some Ds ∧
      uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx Ds) ∧ uint.nat (metaIdx Dn) ≤ j⌝ ∗
    (∃ (R : Roots) (jd jm js i0 is : Ino) (hd hm : NamesH) (xr : Nat) (er : Fs.LogEntry)
        (M : GMap w64 backend.Data) (E : GMap w64 Unit) (Dl : backend.Data),
      ⌜(c.dd, jd) ∈ R ∧ lvlOwnP jd hd go!"member" true ∧
        (∀ (k : w64), uint.nat k = j → M !! k = none) ∧
        (∀ (j' : Nat) (D' : backend.Data), j' ≠ j → d.snaps !! j' = some D' →
          ∃ (k : w64) (D'' : backend.Data), uint.nat k = j' ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D')⌝ ∗
      linkCopy L jd go!"member" (some go!"snap") (jm, hm) ∗
      osSpineDur jd [go!"member"] jm ∗ osSpineDur jm [go!"snap"] js ∗ osSpineDur jd [go!"member", go!"snap"] js ∗
      osNames (L := Robust.atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd ∗ touchLeft hd ∗
      osNames (L := Robust.atCtxD L) jm (.except [go!"snap"]) (DFrac.own 1) hm ∗ touchLeft hm ∗
      Robust.dataSnapCall L (c.toN R) ∗
      (∃ dq : DFrac, osPathS (L := Robust.atCtxD L) R (config.snapDirOf c.dd) dq js) ∗
      Robust.dataRenName js i0 is xr er ∗ bornRenSrc c L j js is xr er ∗
      bbolt.fileHoldsMDurC i0 Dn ∗ bbolt.fileHoldsMDurC is Ds ∗
      kbCapB c γf γs d.prov Dl Dn ∗ dbCertS c.γ d.prov Dn ∗
      dsKB c.γ (some j) Ds Ds ∗ dbCertS c.γ (some j) Ds ∗
      (∃ k : w64, ⌜uint.nat k = j⌝ ∗ □ img L k Ds) ∗
      snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd (img L) (rmLiveB γf WLb) M E ∗
      dataRootU c L R) ∗
    idPfxInv c.gen c.pfx)

/-- (β) **The `run` arm's full form**: `dataRunB` at the payload and (ledger d5730d0312c) the generation's removal facts
`rmTB γf WLb`, with (ledger "the live install's lend", data-r5 lead 4) the lend record of the install in flight `x`
(`lendRB` at an image whose index is `x`), and the floor's lower bound at the open's data. -/
def bornRunF (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) (o : Prop) (d : DA) (x : Option w64) : IProp GF :=
  iprop((∃ (γc : GName) (ko : Option (w64 × backend.Data)), ⌜snapCrash.kidx ko = x⌝ ∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; floorRowB γf γc) ∗
      dataRunB c img eqD o d.prov L d (letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; kbStageB c γc g.γb d.prov)
        (rmTB γf WLb) ko) ∗
    (letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      iprop(□ (∀ D0 : backend.Data, ⌜d.db = some D0⌝ → monoNatLbOwn γf (uint.nat (metaIdx D0))))))

/-! ### The body with its handles: the full forms back (β) -/

/-- (β) `dataRootW` from its core and the file system's invariants. -/
theorem dataRootCBw_join (c : DataNU) (L : GooseLocalGS GF) (R : Roots) (os : Option (Ino × NamesH)) (q : Option Qp := none)
    (pk : Bool := false) :
    dataRootCBw c L R os q pk ∗ osInv (L := Robust.atCtxD L) ∗ osAboveInv (L := Robust.atCtxD L) ∗
      osSharedInv (L := Robust.atCtxD L) R ⊢ dataRootW c L R os q pk := by
  iintro ⟨H, #Hos, #Hab, #Hsh⟩
  iunfold dataRootCBw at H
  icases H with ⟨%jd, Hp, Hc⟩
  iunfold dataRootW
  iframe Hos Hab Hsh
  iexists jd; iframe Hp Hc

theorem dataRootCBw_split (c : DataNU) (L : GooseLocalGS GF) (R : Roots) (os : Option (Ino × NamesH)) (q : Option Qp := none)
    (pk : Bool := false) :
    dataRootW c L R os q pk ⊢ dataRootCBw c L R os q pk ∗ osInv (L := Robust.atCtxD L) ∗ osAboveInv (L := Robust.atCtxD L) ∗
      osSharedInv (L := Robust.atCtxD L) R := by
  iintro H
  iunfold dataRootW at H
  icases H with ⟨#Hos, #Hab, #Hsh, %jd, Hp, Hc⟩
  iframe Hos Hab Hsh
  iunfold dataRootCBw
  iexists jd; iframe Hp Hc

/-- (β) **`RestDBwP` from its core and the open's handles** (the pins agree: the roots and the snapshot files). -/
theorem restCB_join (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF) (L : GooseLocalGS GF)
    (γR γM : GName) (d : DA) (P : Option ProbeW := none) (K : Option LinkW := none)
    (S : Option (Ino × NamesH) := none) :
    restCB c eqD o W Rm L γR γM d P K S ∗ restHB c img L γR γM ⊢ RestDBwP c img eqD o W Rm L d P K S := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨H, #Hh⟩
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  iunfold restHB at Hh
  icases Hh with ⟨#Hos0, #Hab, #Hid, %R0, %M0, #HpR0, #HpM0, #Hsh, #Himgs⟩
  ihave %eR := dataPin_agreeB γR R R0 $$ HpR HpR0
  ihave %eM := dataPin_agreeB γM M M0 $$ HpM HpM0
  subst eR eM
  ihave Hroot := dataRootCBw_join c L R os (winQ P K) (linkAt K false) $$ [Hroot]
  · iframe Hroot Hos0 Hab Hsh
  iunfold RestDBwP
  iframe Hid
  isplitr; · ipureintro; exact hpr
  iexists R, jd, hd, om, os, M, E
  iframe Hl0 Hl1 Hroot
  isplitr; · ipureintro; exact hf
  rcases os with _ | s
  · isimp only [orow_none] at Hos
    isimp only [orow_none]
    iexact Hos
  isimp only [orow_some] at Hos
  isimp only [orow_some]
  icases Hos with ⟨%u, %n, %hss, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
  ihave Hraw := (snapCrash.rawRow_imgSplit S R (config.snapDirOf c.dd) c.γsd (img L) Rm M E).2
    $$ [Hraw]
  · iframe Hraw Himgs
  ihave Hsc := snapCallCB_join L (c.toN R) $$ [Hsc]
  · iframe Hsc Hos0
  iexists u, n
  iframe Hcl Hsp Hsc Hdbn Hdbr Hraw
  ipureintro; exact hss

/-- (β) **`RestDBwP` split into its core and the open's handles**, the pins made (`ImgR.Specs.dataOpen`'s step:
`RestD` into the store's `rest`). -/
theorem restCB_split (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (d : DA) (P : Option ProbeW := none) (K : Option LinkW := none)
    (S : Option (Ino × NamesH) := none) :
    RestDBwP c img eqD o W Rm L d P K S ⊢ |==> ∃ γR γM : GName, restCB c eqD o W Rm L γR γM d P K S ∗ restHB c img L γR γM := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold RestDBwP at H
  icases H with ⟨%hpr, ⟨%R, %jd, %hd, %om, %os, %M, %E, %hf, Hl0, Hl1, Hos, Hroot⟩, #Hid⟩
  imod dataPin_allocB R with ⟨%γR, #HpR⟩
  imod dataPin_allocB M with ⟨%γM, #HpM⟩
  icases dataRootCBw_split c L R os (winQ P K) (linkAt K false) $$ Hroot with ⟨Hroot, #Hos0, #Hab, #Hsh⟩
  ihave ⟨Hos, #Himgs⟩ : orow os (fun s => iprop(∃ (u : Option NamesH) (n : Nat), ⌜W s u ∧ settledLb s.1 s.2 n⌝ ∗
          commitLbOr L n ∗ osSpineDur jd [go!"member", go!"snap"] s.1 ∗
          snapCallCB L (c.toN R) ∗
          rmWinRow L s.1 s.2 u ∗ dbRowP c o L s.2 d ∗
          snapCrash.rawRow S R (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True)) Rm M E))
        iprop(⌜M = ∅ ∧ E = ∅ ∧ ∀ s, W s none⌝ ∗ ghostMapAuth c.γsd 1 (∅ : GMap w64 Unit) ∗
          orow (linkNew K) (fun x => iprop(⌜x.2.cur !! go!"db" = none⌝ ∗
              osNames (L := Robust.atCtxD L) x.1 (.except []) (DFrac.own (1 : Qp).half) x.2))
            iprop(emp)) ∗
      [∗map] k ↦ D ∈ M, □ img L k D $$ [Hos]
  · rcases os with _ | s
    · isimp only [orow_none] at Hos
      isimp only [orow_none]
      icases Hos with ⟨%hME, Ha⟩
      iframe Ha
      isplitr; · ipureintro; exact hME
      rw [hME.1]
      iapply BigSepM.bigSepM_empty.2; iempintro
    isimp only [orow_some] at Hos
    isimp only [orow_some]
    icases Hos with ⟨%u, %n, %hss, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
    icases (snapCrash.rawRow_imgSplit S R (config.snapDirOf c.dd) c.γsd (img L) Rm M E).1 $$ Hraw
      with ⟨Hraw, #Himgs⟩
    icases snapCallCB_split L (c.toN R) $$ Hsc with ⟨Hsc, -⟩
    iframe Himgs
    iexists u, n
    iframe Hcl Hsp Hsc Hdbn Hdbr Hraw
    ipureintro; exact hss
  imodintro
  iexists γR, γM
  isplitl [Hl0 Hl1 Hos Hroot]
  · iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, om, os, M, E
    iframe HpR HpM Hl0 Hl1 Hos Hroot
    ipureintro; exact hf
  · iunfold restHB
    iframe Hos0 Hab Hid
    iexists R, M
    iframe HpR HpM Hsh Himgs

/-- (β) **The image registry's authority with the open's snapshot files' certificates** (what reads an image pin;
the registry opened). -/
def imgRdB (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (L : GooseLocalGS GF) (g : DataGB) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(Robust.dataReg g.γI (imgHB img L) ∗
    □ (∃ M0 : GMap w64 backend.Data, Robust.dataPin g.γM M0 ∗ [∗map] k ↦ D ∈ M0, □ img L k D))

/-- (β) **An image pin read**: its certificate. -/
theorem imgPinB_read (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (L : GooseLocalGS GF) (g : DataGB)
    (k : w64) (D : backend.Data) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    imgRdB img L g ∗ imgPinB g k D ⊢ imgRdB img L g ∗ □ img L k D := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrd, Hp⟩
  iunfold imgRdB at Hrd
  icases Hrd with ⟨Hreg, #HM⟩
  icases HM with ⟨%M0, #HpM0, #Himgs⟩
  iunfold imgPinB at Hp
  icases Hp with (⟨%M1, #HpM1, %hk⟩ | #Hk)
  · ihave %e := dataPin_agreeB g.γM M1 M0 $$ HpM1 HpM0
    subst e
    ihave #Hi := (BigSepM.bigSepM_lookup (Φ := fun (k : w64) (D : backend.Data) => iprop(□ img L k D)) hk) $$ Himgs
    iframe Hi
    iunfold imgRdB
    iframe Hreg
    iintro !>
    iexists M1
    iframe HpM1 Himgs
  · ihave ⟨Hreg, #Hx⟩ := Robust.dataReg_lookup g.γI (imgHB img L) (k, D) $$ [Hreg]
    · iframe Hreg Hk
    iunfold imgHB at Hx
    iframe Hx
    iunfold imgRdB
    iframe Hreg
    iintro !>
    iexists M0
    iframe HpM0 Himgs

/-- (β) **A map of image pins read** (`imgPinB_read` at each file). -/
theorem imgPinsB_read (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (L : GooseLocalGS GF) (g : DataGB)
    (M : GMap w64 backend.Data) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    imgRdB img L g ∗ ([∗map] k ↦ D ∈ M, imgPinB g k D) ⊢ imgRdB img L g ∗ [∗map] k ↦ D ∈ M, □ img L k D := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  exact bigSepM_frameB _ _ _ (fun k D => imgPinB_read img L g k D) M

/-- (β) **The `rest` arm with the open's handles is its full form** (no later credit: the pins and `restHB`). -/
theorem bornRest_join (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γf : GName) (g : DataGB) (WLb : Nat → IProp GF)
    (n : Nat) (v : Option (Ino × NamesH × NamesH)) (p : Option ProbeW) (d : DA) (k : Option LinkW := none)
    (sp : Option (Ino × NamesH) := none) (hd : Bool := false) :
    dataHandB c img L γf WLb g ∗ dataBodyB c eqD L γf g WLb n d (.rest v p k sp hd) ⊢
      bornRestF c img eqD L γf WLb (n < 3) (n = 0) (bornWin v n) d p k sp := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  simp only [dataBodyB]
  iintro ⟨#Hh, Hr, HK, -⟩
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, -⟩
  ihave Hr := restCB_join c img eqD (n < 3) (bornWin v n) (rmLiveB γf WLb) L g.γR g.γM d p k sp $$ [Hr]
  · iframe Hr Hrest
  iunfold bornRestF
  iframe Hr HK

/-- (β) **The `ropen` arm with the handles is its full form**: one of its later credits reads the registry (the
open's record and the snapshot files' certificates). -/
theorem bornROpen_revive (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γf : GName) (g : DataGB) (WLb : Nat → IProp GF)
    (o : Nat) (d : DA) {js0 : Ino} {γo0 γc0 : GName} {odb : Option backend.Data} {owner : Option GName} :
    ⊢ dataHandB c img L γf WLb g -∗ dataBodyB c eqD L γf g WLb o d (.ropen js0 γo0 γc0 odb owner) ={⊤}=∗
      bornROpenF c img eqD L γf g.γb WLb o d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  simp only [dataBodyB]
  iintro #Hh H
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, #Hinv⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, #Hab, #Hid, %R0, %M0, #HpR0, #HpM0, #Hsh, #Himgs⟩
  icases H with ⟨%hpr, %R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %D, %M, %E, %γo, %γc, %nl, %hf, #HpR, #Hpins, #Hcpy, #H1, #H2,
    #H3, Hcd, Htd, Hcm, Htm, Hsc, Hdbn, #Hnl, Hpo, Htok, Hc1, Hc2, Hc3, #Hfl, -, Hraw, Hfr, Hroot⟩
  ihave %eR := dataPin_agreeB g.γR R R0 $$ HpR HpR0
  subst eR
  ihave ⟨Hlive, #Hpo⟩ : iprop((match owner with | none => iprop(emp) | some ρ => srvLive ρ) ∗
      Robust.dataPinK g.γO (owner, i0, D, γo, d.prov, γc)) $$ [Hpo]
  · cases owner with
    | none =>
      isimp only [ropenPinB] at Hpo
      iframe Hpo
    | some ρ =>
      isimp only [ropenPinB] at Hpo
      icases Hpo with ⟨Hl, #Hp⟩
      iframe Hl Hp
  iinv Hinv with Hrb Hclose
  imod lc_fupd_elim_later $$ Hc3 Hrb with Hrb
  iunfold dataHBB at Hrb
  icases Hrb with ⟨HrI, HrO, HrK⟩
  ihave ⟨HrO, #Hrec⟩ := Robust.dataReg_lookup g.γO (recSlotB c L γf g.γb) (owner, i0, D, γo, d.prov, γc) $$ [HrO]
  · iframe HrO Hpo
  icases imgPinsB_read img L g M $$ [HrI Hpins] with ⟨Hrd, #Himg⟩
  · iunfold imgRdB
    iframe HrI Hpins
    iintro !>
    iexists M0
    iframe HpM0 Himgs
  iunfold imgRdB at Hrd
  icases Hrd with ⟨HrI, -⟩
  imod Hclose $$ [HrI HrO HrK] with -
  · inext
    iunfold dataHBB
    iframe HrI HrO HrK
  imodintro
  ihave Hraw := (snapCrash.snapDirRawM_imgSplit R (config.snapDirOf c.dd) c.γsd (img L) (rmLiveB γf WLb) M E).2
    $$ [Hraw]
  · iframe Hraw Himg
  ihave Hsc := snapCallCB_join L (c.toN R) $$ [Hsc]
  · iframe Hsc Hos
  ihave Hroot := dataRootCB_join c L R $$ [Hroot]
  · iframe Hroot Hos Hab Hsh
  iunfold bornROpenF
  iframe Hid
  isplitr; · ipureintro; exact hpr
  cases owner with
  | none =>
    isimp only [recSlotB] at Hrec
    iunfold recHB at Hrec
    icases Hrec with ⟨%Out, %gic, %gout, %P, %W, %Pk, #Hrec⟩
    iexists R, jd, jm, js, i0, hd, hm, hs, D, M, E, kbStageB c γc g.γb d.prov, kbStageIC c g.γb, Out, gic, gout, γo, γc, P, W, Pk, nl
    iframe Hcpy H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hnl Hrec Htok Hc1 Hc2 Hfl Hraw Hfr Hroot
    isplitr
    · ipureintro
      obtain ⟨hR, hd0, hpend, hdb, hi, hsn, -, -, -, ho0, -⟩ := hf
      refine ⟨hR, hd0, ?_, hdb, hi, hsn, ho0⟩
      intro K hK
      exact (hpend K hK).imp_right fun h => ⟨h.1.1, h.2⟩
    iintro %Dl %Dn HK; iexact HK
  | some ρ =>
    isimp only [recSlotB] at Hrec
    icases Hrec with ⟨%A, %IC, %Out, %gic, %gout, %P, %W, %Pk, %S, %hS, #Hrec⟩
    iexists R, jd, jm, js, i0, hd, hm, hs, D, M, E,
      (fun Dl Dn => iprop(srvRetired ρ ∨ A ∗ S Dl Dn)),
      IC, Out, gic, gout, γo, γc, P, W, Pk, nl
    iframe Hcpy H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hnl Hrec Htok Hc1 Hc2 Hfl Hraw Hfr Hroot
    isplitr
    · ipureintro
      obtain ⟨hR, hd0, hpend, hdb, hi, hsn, -, -, -, ho0, -⟩ := hf
      refine ⟨hR, hd0, ?_, hdb, hi, hsn, ho0⟩
      intro K hK
      exact (hpend K hK).imp_right fun h => ⟨h.1.1, h.2⟩
    iintro %Dl %Dn (Hr | ⟨-, HK⟩)
    · iexfalso
      iunfold srvLive at Hlive
      iunfold srvRetired at Hr
      icombine Hlive Hr gives %hv
      exact absurd hv.2 (by decide)
    · iapply hS Dl Dn $$ HK

/-- (β) **The `ren j` arm with the handles is its full form**: one of its later credits reads the registry (the
snapshot files' and the image's certificates). -/
theorem bornRen_revive (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γf : GName) (g : DataGB) (WLb : Nat → IProp GF)
    (o : Nat) (d : DA) (j : Nat) :
    ⊢ dataHandB c img L γf WLb g -∗ dataBodyB c eqD L γf g WLb o d (.ren j) ={⊤}=∗ bornRenF c img eqD L γf g.γb WLb d j := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  simp only [dataBodyB]
  iintro #Hh H
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, #Hinv⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, #Hab, #Hid, %R0, %M0, #HpR0, #HpM0, #Hsh, #Himgs⟩
  icases H with ⟨%Dn, %Ds, %hds, %R, %jd, %jm, %js, %i0, %is, %hd, %hm, %xr, %er, %M, %E, %Dl, %k, %dq, %hf, #HpR,
    #Hpins, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Htm, Hsc, Hpath, Hren, Hsrc, Hf0, Hfs, HKl, #Hcn, HKs, #Hcs, #Hpk, Hc,
    Hraw, Hroot⟩
  ihave %eR := dataPin_agreeB g.γR R R0 $$ HpR HpR0
  subst eR
  iinv Hinv with Hrb Hclose
  imod lc_fupd_elim_later $$ Hc Hrb with Hrb
  iunfold dataHBB at Hrb
  icases Hrb with ⟨HrI, HrO, HrK⟩
  icases imgPinsB_read img L g M $$ [HrI Hpins] with ⟨Hrd, #Himg⟩
  · iunfold imgRdB
    iframe HrI Hpins
    iintro !>
    iexists M0
    iframe HpM0 Himgs
  icases imgPinB_read img L g k Ds $$ [Hrd Hpk] with ⟨Hrd, #Hik⟩
  · iframe Hrd Hpk
  iunfold imgRdB at Hrd
  icases Hrd with ⟨HrI, -⟩
  imod Hclose $$ [HrI HrO HrK] with -
  · inext
    iunfold dataHBB
    iframe HrI HrO HrK
  imodintro
  ihave Hraw := (snapCrash.snapDirRawM_imgSplit R (config.snapDirOf c.dd) c.γsd (img L) (rmLiveB γf WLb) M E).2
    $$ [Hraw]
  · iframe Hraw Himg
  ihave Hsc := snapCallCB_join L (c.toN R) $$ [Hsc]
  · iframe Hsc Hos
  ihave Hroot := dataRootCB_join c L R $$ [Hroot]
  · iframe Hroot Hos Hab Hsh
  iunfold bornRenF
  iframe Hid
  iexists Dn, Ds
  isplitr; · ipureintro; exact hds
  iexists R, jd, jm, js, i0, is, hd, hm, xr, er, M, E, Dl
  iframe Hcpy H1 H2 H3 Hcd Htd Hcm Htm Hsc Hren Hsrc Hf0 Hfs HKl Hcn HKs Hcs Hraw Hroot
  isplitr; · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩
  isplitl [Hpath]; · iexists dq; iexact Hpath
  iexists k
  iframe Hik
  ipureintro; exact hf.2.2.2.2

/-- (ledger "the live install's lend", data-r5 lead 4) **The lend record's pin read**: `lendRB` at the image the pin
names. -/
theorem lendBB_read (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (L : GooseLocalGS GF)
    (g : DataGB) (R : Roots) (x : Option w64) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    imgRdB img L g ∗ lendBB c L g R x ⊢
      imgRdB img L g ∗ ∃ ko : Option (w64 × backend.Data), ⌜snapCrash.kidx ko = x⌝ ∗ lendRB c img L R ko := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  rcases x with _ | j
  · simp only [lendBB]
    iintro ⟨Hrd, -⟩
    iframe Hrd
    iexists none
    simp only [lendRB]
    isplitr
    · ipureintro; rfl
    · iempintro
  · simp only [lendBB]
    iintro ⟨Hrd, %Dj, %js, %i, %h, %hh, #Hp, Hn, #Hnc, Hf, #Hpin, -⟩
    icases imgPinB_read img L g j Dj $$ [Hrd Hpin] with ⟨Hrd, #Hi⟩
    · iframe Hrd Hpin
    iframe Hrd
    iexists some (j, Dj)
    isplitr
    · ipureintro; rfl
    simp only [lendRB]
    iexists js, i, h
    iframe Hp Hn Hnc Hf Hi
    ipureintro; exact hh

/-- (β) **The `run` arm with the handles is its full form**, at (ledger d5730d0312c) the generation's removal facts
`rmTB γf WLb`: one of its later credits reads the registries (the commit invariant, the generation's snapshot
directory's invariant, the records' images' certificates). -/
theorem bornRun_revive (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γf : GName) (g : DataGB) (WLb : Nat → IProp GF)
    (o : Nat) (d : DA) (w' : Robust.WalAbs) (x : Option w64) (p : Option (Ino × NamesH)) (u : Nat)
    (r : GName × Ino × Option Nat × GName) (logged : Bool) (owner : Option GName) (hren : d.ren = none)
    (defrag : Bool := false) :
    ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; iprop(□ (⌜¬ noRecord w'⌝ → bootClosed g.γb))) -∗
      dataHandB c img L γf WLb g -∗ dataBodyB c eqD L γf g WLb o d (.running x p u r logged owner) defrag ={⊤}=∗
        bornRunF c img eqD L γf g WLb (noRecord w') d x := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  simp only [dataBodyB, hren]
  iintro #Hgd #Hh H
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, #Hinv⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, #Hab, #Hid, %R0, %M0, #HpR0, #HpM0, #Hsh, #Himgs⟩
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl, %hf, #HpR, #Hcpy, #H1, #H2, #H3,
    Hcd, Htd, Hcm, -, Hsc, Hrow⟩, #Hsn, #Hfl⟩
  -- The crash reader no longer needs to start a new rename. An opener
  -- without a permit can supply the settled case with an empty frame.
  let idle : IProp GF := if defrag then runIdleB γf else iprop(emp)
  let rt := (γt, r.2.1, d.prov, γc)
  ihave Hrow : iprop(runDbWindowB c L γf g R WLb js i0 hs x none (renImageB none d.snaps) rt owner idle ∗
      commitLbOr L nl ∗ Robust.dataPinK g.γS (γk, γl, γh) ∗ token γk ∗ £ 1 ∗ £ 1 ∗ £ 1 ∗
      runLendB c L g R x none ∗ floorCeilB γf γc u ∗ dataRootCB c L R ∗
      (∃ pv : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half pv)) $$ [Hrow]
  · cases defrag
    · icases Hrow with ⟨Hn, Hl, Hf, Hs, Ht, Hr⟩
      iframe Hl Hs Hr
      iunfold runDbWindowB
      ileft
      isimp only [idle, rt, Bool.false_eq_true, ↓reduceIte]
      iframe Hn Hf Ht
    iExactEq Hrow; rfl
  icases Hrow with ⟨Hw, Hnl, #Hps, Htk, Hc1, Hc2, Hc3, Hlend, Hfr, Hroot, -⟩
  ihave %eR := dataPin_agreeB g.γR R R0 $$ HpR HpR0
  subst eR
  iinv Hinv with Hrb Hclose
  imod lc_fupd_elim_later $$ Hc3 Hrb with Hrb
  iunfold dataHBB at Hrb
  icases Hrb with ⟨HrI, HrO, HrK, HrS⟩
  icases runDbWindowB_read c L γf g R WLb js i0 hs x (renImageB none d.snaps) rt owner nl hf.2.2.1 hf.2.2.2.1 idle
    $$ [$HrO $HrK $Hw $Hnl] with ⟨HrO, HrK, %cur, %hdb, %n, %hcur, Hdbn, Hlb, Hfiles⟩
  ihave ⟨HrS, #Hdir⟩ := Robust.dataReg_lookup g.γS (dirHB c img L γf WLb) (γk, γl, γh) $$ [HrS]
  · iframe HrS Hps
  icases bigSepM_frameB (imgRdB img L g)
      (fun (j : Nat) (D' : backend.Data) => iprop(∃ (k : w64) (V : backend.Data),
          ⌜uint.nat k = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗ snapSaved c.γsd k ∗ imgPinB g k V))
      (fun (j : Nat) (D' : backend.Data) => iprop(∃ (k : w64) (V : backend.Data),
          ⌜uint.nat k = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗ snapSaved c.γsd k ∗ □ img L k V))
      (fun j D' => by
        iintro ⟨Hrd, %k, %V, %hk, #Hs, Hp⟩
        icases imgPinB_read img L g k V $$ [Hrd Hp] with ⟨Hrd, #Hi⟩
        · iframe Hrd Hp
        iframe Hrd
        iexists k, V
        iframe Hs Hi
        ipureintro; exact hk) d.snaps $$ [HrI Hsn] with ⟨Hrd, #Hsn'⟩
  · iframe Hsn
    iunfold imgRdB
    iframe HrI
    iintro !>
    iexists M0
    iframe HpM0 Himgs
  have el : runLendB c L g R x none = lendBB c L g R x := by cases x <;> rfl
  isimp only [el] at Hlend
  icases lendBB_read c img L g R x $$ [Hrd Hlend] with ⟨Hrd, %ko, %hko, Hlend⟩
  · iframe Hrd Hlend
  iunfold imgRdB at Hrd
  icases Hrd with ⟨HrI, -⟩
  imod Hclose $$ [HrI HrO HrK HrS] with -
  · inext
    iunfold dataHBB
    iframe HrI HrO HrK HrS
  imodintro
  iunfold dirHB at Hdir
  icases Hdir with ⟨#Hdir, #Hacc⟩
  ihave Hkeep : snapDirKeepR (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) $$ [Htk]
  · iunfold snapDirKeepR
    iexists γk, γl, γh
    iframe Hdir Htk Hacc
  ihave Hsc := snapCallCB_join L (c.toN R) $$ [Hsc]
  · iframe Hsc Hos
  ihave Hroot := dataRootCB_join c L R $$ [Hroot]
  · iframe Hroot Hos Hab Hsh
  iunfold bornRunF
  iframe Hfl
  iexists γc, ko
  isplitr; · ipureintro; exact hko
  ihave Hfr := floorCeilB_row γf γc u $$ Hfr
  iframe Hfr
  iunfold dataRunB
  iframe Hid
  isplitr; · ipureintro; exact ⟨hpr.1, hren⟩
  isplitl [Hcd Htd Hcm Hsc Hdbn Hlb Hfiles Hc1 Hc2 Hkeep Hlend Hroot]
  · iexists R, jd, jm, js, cur, hd, hm, hdb, i0, n
    isimp only [rt] at Hfiles
    iframe Hcpy H1 H2 H3 Hcd Htd Hcm Hsc Hdbn Hlb Hfiles Hc1 Hc2 Hkeep Hlend Hroot
    isplitr
    · ipureintro; exact ⟨hf.1, hf.2.1, hcur⟩
    iintro !> %Dl %Dn HK
    icases kbStageB_atLaw c γc g.γb d.prov w' $$ Hgd with #Hlaw
    icases Hlaw $$ %Dl %Dn HK with ⟨HK, #Hl, #Hn, -⟩
    iframe HK
    iunfold dbCertAt at Hl Hn
    iframe Hl Hn
  iintro !> %j %D' %hj
  iapply (BigSepM.bigSepM_lookup
    (Φ := fun (j : Nat) (D' : backend.Data) => iprop(∃ (k : w64) (V : backend.Data),
          ⌜uint.nat k = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗ snapSaved c.γsd k ∗ □ img L k V))
    hj) $$ Hsn'

end arms

end Skel
end etcd_dist
end EtcdGrove
end Perennial
