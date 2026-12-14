/- Lean-first (no Rocq counterpart).

**The member invariant before and after the WAL's creation, and the boot thread's nested updates** (skeleton
K2-boot, etcd-grove-d4 hSC, 2026-12-11; design `notes/crash-dev/design.md` §2 "I-F, revised", §3, §7 Task 3, with
the hSC lead's rulings of 2026-12-11: the `dataAbs` split ½/¼/¼, I-F at `w = none` as `bootStage`, the code's share
deposited at `Create`'s commit, the receipts, the WAL store's mark, and the final arms agreed with K2-restart).

**Types.** The ghost values are concrete and countable: `walAbsU` over `Robust.WalAbs` (K1's one instance
`walAbs_countable`), `dataAbsU` over `DA` (the data directory: `Robust.DataAbs`'s `db`/`pend` with the received images
`snaps` and the in-flight rename `ren`). K1's model (`skel/Model/Base.lean`, abstract over `Params`) sees them
through the maps `αw`, `αd` of `SkelK` (K3 obligations: the realization of `Params` over the real backend image),
and the cluster's committed log through a persistent lower bound `Clb C` (raft's `isCommittedLogLb`).

The member invariant `memberInvU` has two arms and the crashed side:
* `U` (before `Create`'s commit): `walAbsU ½ w` (an unborn `w`), `dataAbsU ¼ d`, `Clb C`, ⌜I-F at `C` and I-B of the
  received images, no rename⌝, the receipts' authority at `∅`, raft's part; the boot thread holds the other `dataAbsU ¼` and a
  token `γc` (`bootPreU`);
* `R` (from `Create`'s commit on; the born/run arm, K2-restart's): `dataAbsU ½ d`, the receipts' authority `A` with
  its receipts, `Clb C`, ⌜`MOk C (αd d) A`⌝ (K1's slice predicate), the WAL store's mark `WH`, the token `γc`, raft's
  part or its handover `RH`.

The nested updates (risk R1 at depth two), each a client update in `osAUncX`'s shape (`skel/Specs/BootOps.lean`):
`memberU_createUpd` (`wal.Create`'s commit), `memberU_dataUpd`/`memberU_removeUpd` (`removeBackendDurably`'s,
`bootstrapBackend`'s), `memberU_discardUpd` (`wal.Discard`'s). Each opens `memberInvU` at the opening of the `os`
step's update, where `notCrashed` refutes the crashed arm, and closes it at the abort or the commit.

The pure facts it uses are `abbrev … .law` hypotheses at the level of the maps; K1's lemmas discharge them with the
maps' laws (each says which).

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.Abs
public import Proof.os.SharedAuX
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecs
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.Token
public import Perennial.Ghost.GhostMap
public import Spec.go_etcd_io.raft.v3.Api
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.WalAbsCountable
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.Slices

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust
open Perennial.EtcdGrove.Skel.Model (walAbs_countable)

/-! ## The data directory's concrete abstract state -/

/-- **The data directory's abstract state, concrete** (I-B, I-S; design §1 `d`; `Robust.DataAbs`'s `db` and `pend`,
`bootstrap.go:302-345`, `tx.go:615-624`, with the received images `snaps` (`<j>.snap.db`, `snap/db.go:39-80`) and the
in-flight rename `ren` of `OpenSnapshotBackend`, `server/storage/backend.go:66-79`). K1 sees it through `αd`. -/
structure DA [GooseExts] where
  db : Option backend.Data
  pend : Option backend.Data
  snaps : GMap Nat backend.Data
  ren : Option Nat
  /-- (I-S) the provenance of `db`: `some j` when it is the received image `j` renamed into place (D13/D14) and not
  committed over since, `none` otherwise; K1's `DataAbs.prov`, which `WDOk` reads (ledger 2026-12-11, route (i),
  7eba5dbb8d). -/
  prov : Option Nat := .none

/-- I-B: the data directory's abstract state is countable (for its ghost variable). -/
instance DA_countable [GooseExts] : Pos.Countable DA :=
  .ofInjective (fun d => Pos.Countable.encode (d.db, d.pend, d.snaps, d.ren, d.prov))
    (by
      rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
      have h := Pos.encode_inj h
      simp_all)

instance DA_inhabited [GooseExts] : Inhabited DA := ⟨⟨.none, .none, ∅, .none, .none⟩⟩

instance skelWalAbs_inhabited [GooseExts] : Inhabited WalAbs := ⟨.none⟩

/-- **What `removeBackendDurably` leaves** (I-F, I-B; `bootstrap.go:302-320`: the backend file removed, its directory
fsynced at `:314`): no backend, no pending commit, so no provenance (K1's `removeBackend`; ledger amendment 3's G4);
the received images stay. -/
def DA.removed [GooseExts] (d : DA) : DA := { d with db := .none, pend := .none, ren := .none, prov := .none }

/-- **The skeleton's view of K1** (K3 obligations): K1's parameters `P`, the maps of the concrete abstract states
into K1's (`αw`: I-W, `wal.go`'s read-back; `αd`: I-B, the backend image), raft's persistent committed-log lower
bound `Clb` (I-R: `isCommittedLogLb`). -/
structure SkelK [GooseExts] (GF : BundledGFunctors) where
  P : Skel.Model.Params
  αw : WalAbs → Skel.Model.WalAbsG P.Md (Skel.Model.RS P)
  αd : DA → Skel.Model.DataAbs P
  Clb : List P.Ent → IProp GF
  /-- A lower bound of the committed log is a persistent fact (`isCommittedLogLb`). -/
  Clb_persistent : ∀ C, Persistent (Clb C)
  /-- ... and timeless (an owned fragment of raft's committed-log authority). -/
  Clb_timeless : ∀ C, Timeless (Clb C)

instance SkelK.Clb_persistent_inst [GooseExts] {GF : BundledGFunctors} (K : SkelK GF) (C : List K.P.Ent) :
    Persistent (K.Clb C) := K.Clb_persistent C

instance SkelK.Clb_timeless_inst [GooseExts] {GF : BundledGFunctors} (K : SkelK GF) (C : List K.P.Ent) :
    Timeless (K.Clb C) := K.Clb_timeless C

/-- **I-B of the received images** (I-S: every `<j>.snap.db` is an image of the committed log, at least its name's
index, `snap/db.go:39-80`, `createMergedSnapshotMessage`). -/
def SkelK.snapsIB [GooseExts] {GF : BundledGFunctors} (K : SkelK GF) (C : List K.P.Ent) (d : DA) : Prop :=
  ∀ j D, (K.αd d).snaps j = some D → Skel.Model.Img K.P C D ∧ j ≤ D.ci

/-- **I-F in arm `U`** (I-F, I-W, I-S; design §2's table; exactly the premises of K1's `armU_nodeInv`, through the
maps): an unborn WAL (none, or created with every read-back state blank, its sync mark within the history: design §3's
unborn representation, `wal.go:102-283`, and blank `Save`s, which write nothing; ledger 2026-12-11, "K1 reads an
all-blank WAL history as fresh"), K1's `IF` at `C`, I-B of the received images, and no rename in flight
(`OpenSnapshotBackend`, `backend.go:66-79`, never runs before `Create`; a crash clears one, K1's `crash_rest`), and
K1's joint slice `WDOk` (I-S; ledger amendment 3's G4, 417e3883d6, with amendments 4 and 5: at an unborn WAL, a
provenance at most `0`). -/
def SkelK.armU [GooseExts] {GF : BundledGFunctors} (K : SkelK GF) (C : List K.P.Ent) (w : WalAbs) (d : DA) : Prop :=
  (K.αw w = .none ∨ ∃ md H m, K.αw w = .made md H m ∧ m ≤ H.length ∧ Skel.Model.allBlank K.P H) ∧ Skel.Model.IF K.P C (K.αw w) (K.αd d) ∧ K.snapsIB C d ∧
    (K.αd d).ren = .none ∧ Skel.Model.WDOk (K.αw w) (K.αd d)

/-! ## The abstract states' ghost variables -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **A share of the WAL's abstract state** (I-W, I-F: the WAL directory as a restart reads it, `wal.go:102-283`,
`unsaved.go`). The WAL store holds ½ (`isWalStoreU`), the member invariant ½ until `Create`'s commit, the code ½ after
(for the WAL's live representation, design §3). -/
def walAbsU (γw : GName) (q : Qp) (w : WalAbs) : IProp GF := ghostVar γw q w

/-- **A share of the data directory's abstract state** (I-B, I-F, I-S: `bootstrap.go:302-345`; shape S2: frozen at the
backend's open, the current data in the backend's payload). The data store holds ½; the member invariant ¼ and the
boot thread ¼ until `Create`'s commit, the member invariant ½ after. The boot thread's ¼ records the developer fact
**"`Discard` runs only after `removeBackendDurably` succeeded"** (`bootstrap.go:91-96`). -/
def dataAbsU (γd : GName) (q : Qp) (d : DA) : IProp GF := ghostVar γd q d

instance walAbsU_timeless (γw : GName) (q : Qp) (w : WalAbs) : Timeless (walAbsU (GF := GF) γw q w) := by
  unfold walAbsU; infer_instance

instance dataAbsU_timeless (γd : GName) (q : Qp) (d : DA) : Timeless (dataAbsU (GF := GF) γd q d) := by
  unfold dataAbsU; infer_instance

/-- The quarter of `dataAbsU` (the member invariant's and the boot thread's share before `Create`'s commit). -/
abbrev qQ : Qp := (1 : Qp).half.half

theorem dataAbsU_half_quarters (γd : GName) (d : DA) :
    (dataAbsU (GF := GF) γd (1 : Qp).half d : IProp GF) ⊣⊢ dataAbsU γd qQ d ∗ dataAbsU γd qQ d := by
  unfold dataAbsU
  exact ghostVar_split_half γd (1 : Qp).half d

theorem dataAbsU_agree (γd : GName) (q1 : Qp) (d1 : DA) (q2 : Qp) (d2 : DA) :
    ⊢ dataAbsU (GF := GF) γd q1 d1 -∗ dataAbsU γd q2 d2 -∗ ⌜d1 = d2⌝ := by
  unfold dataAbsU
  exact ghostVar_agree γd d1 q1 d2 q2

theorem walAbsU_agree (γw : GName) (q1 : Qp) (w1 : WalAbs) (q2 : Qp) (w2 : WalAbs) :
    ⊢ walAbsU (GF := GF) γw q1 w1 -∗ walAbsU γw q2 w2 -∗ ⌜w1 = w2⌝ := by
  unfold walAbsU
  exact ghostVar_agree γw w1 q1 w2 q2

/-- The member invariant's namespace. -/
abbrev memberUN : Namespace := nroot .@ "etcdMemberU"

/-- **Raft's part of an unborn member** (I-R: the member's durable raft state is raft's initial state until the WAL's
birth, `raft.go:251-276` with raft's `bootstrap.go:77`; the node's crash token for `StartNode`'s arm,
`InvNode.lean`). -/
def memberRaftU (cl : Cluster) (id : w64) : IProp GF :=
  iprop(raftState cl id RaftState.init ∗ ∃ x, nodeCrashTok cl id x)

/-- **A receipt that snapshot `j` is available** (I-S: the WAL's newest valid snapshot, and every snapshot a written
prefix names, has its `.snap.db` or the backend at or past it; `wal.Create` writes the index-0 snapshot record,
`server/storage/wal/wal.go:181`). Persistent; minted into the member invariant's receipt authority `γa`. -/
def snapAvailR (γa : GName) (j : Nat) : IProp GF := ghostMapElem γa j DFrac.discard ()

instance snapAvailR_persistent (γa : GName) (j : Nat) : Persistent (snapAvailR (GF := GF) γa j) := by
  unfold snapAvailR; infer_instance

instance snapAvailR_timeless (γa : GName) (j : Nat) : Timeless (snapAvailR (GF := GF) γa j) := by
  unfold snapAvailR; infer_instance

/-- A receipt refutes the empty receipt authority (arm `U`'s, before `Create`'s commit mints the index-0 receipt). -/
theorem snapAvailR_empty (γa : GName) (j : Nat) :
    ⊢ snapAvailR (GF := GF) γa j -∗ ghostMapAuth γa 1 (∅ : GMap Nat Unit) -∗ False := by
  iintro Hr Ha
  iunfold snapAvailR at Hr
  ihave %h := ghost_map_lookup $$ Ha Hr
  simp at h

/-- **The member invariant** (I-F, I-B, I-S, I-R; design §2 "I-F, revised", §3; bootstrap.go:52-158: the fresh path's
`Exist`, `Unsaved`, `removeBackendDurably`, `Discard`, `Create`; and, arm `R`, the born member of K2-restart). Two arms
and the crashed side:
* `U` (before `Create`'s commit): `walAbsU ½ w`, `dataAbsU ¼ d`, `Clb C`, ⌜`K.armU C w d`⌝ (an unborn WAL, I-F at
  `C`, I-B of the received images), the snapshot receipts' authority at `∅` (I-S: nothing received before the first
  start's `Create`), the data store's `FU` (`DataUI.preFinU`: I-F, D3-13, `Finalize` has not run, `bootstrap.go:118`
  before `:126`; handed to the code at `Create`'s commit, for `Finalize`), raft's part;
* `R` (from `Create`'s commit on): no `walAbsU` (its halves are the code's, for the WAL's live representation, design
  §3), `dataAbsU ½ d` (the code's quarter deposited), the receipts' authority `A` with its receipts (`snapAvailR γa k`
  for every `k ∈ A`, so a receipt can be re-issued), `Clb C`, ⌜`MOk C (αd d) A.domList`⌝ (K1's slice predicate,
  `Model/Slices.lean`: I-B of every backend and received image, a backend exists, every receipt available), the WAL store's mark `WH` (`walHandedU γw`, minted at
  `Create`'s commit, design §3: the created WAL's crash is `made md [] _`, never `none`; a restart enters with it from
  `Open`'s handover), the code's token `γc` (deposited with the quarter), raft's part, or `RH` once raft's state is
  handed to raft's durable invariant at `StartNode` (I-R; a restart enters arm `R` with `RH`);
* crashed: `crashed ∗ token γt` (the crash handler holds `token γt` and takes the arm out, one later credit). -/
def memberInvU (K : SkelK GF) (RH WH RU FU : IProp GF) (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) : IProp GF :=
  inv memberUN iprop(
    (∃ (w : WalAbs) (d : DA) (C : List K.P.Ent), walAbsU γw (1 : Qp).half w ∗ dataAbsU γd qQ d ∗ K.Clb C ∗
      ⌜K.armU C w d⌝ ∗ ghostMapAuth γa 1 (∅ : GMap Nat Unit) ∗ FU ∗ (memberRaftU cl id ∗ RU)) ∨
    (∃ (d : DA) (A : GMap Nat Unit) (C : List K.P.Ent), dataAbsU γd (1 : Qp).half d ∗ ghostMapAuth γa 1 A ∗
      □ (∀ k, ⌜k ∈ A.domList⌝ → snapAvailR γa k) ∗ K.Clb C ∗ ⌜Skel.Model.MOk C (K.αd d) A.domList⌝ ∗ WH ∗
      token (GF := GF) γc ∗ ((memberRaftU cl id ∗ RU) ∨ RH)) ∨
    (crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token (GF := GF) γt))

instance memberInvU_persistent (K : SkelK GF) (RH WH RU FU : IProp GF) (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) :
    Persistent (memberInvU (GF := GF) K RH WH RU FU cl id γw γd γc γt γa) := by
  unfold memberInvU; infer_instance

/-- **The boot thread's share before `Create`'s commit** (I-F; `bootstrap.go:75-140`: `Exist`, `Unsaved`,
`removeBackendDurably`, `Discard`, `bootstrapBackend` and `bootstrapStorage`'s `Create`, in that order): its quarter of
the data directory's abstract state at `d` (developer fact **"`Discard` runs only after `removeBackendDurably`
succeeded"**, `bootstrap.go:91-96`) and the token `γc` that `Create`'s commit deposits into the member invariant with
the quarter (developer fact **"`bootstrap` creates the WAL once, after the removal and the discard"**,
`bootstrap.go:91-96, 136`): the token refutes arm `R` at every update before `Create`'s commit. -/
def bootPreU (γd γc : GName) (d : DA) : IProp GF := iprop(dataAbsU γd qQ d ∗ token (GF := GF) γc)

end defs

/-! ## K1's pure facts used here, through the maps (hypotheses until discharged) -/

section laws
variable [GooseExts] {GF : BundledGFunctors}

/-- (K1, through the maps) **`Create`'s commit enters arm `R`** (I-F, I-B, I-S; `wal.go:102-283`, the index-0 snapshot
record `wal.go:181`): at an unborn WAL, I-F, I-B of the received images and a backend opened (`bootstrapBackend` ran
before `Create`, `bootstrap.go:103`) give K1's `MOk` with the index-0 receipt. K1: `IF_create`,
`IF_unsaved_dataOk`, `dbOK_zero`, `MOk`'s definition (`Model/Slices.lean`), with `αw` of an unborn WAL unborn and
`αd` keeping `db`. -/
abbrev IF_createMOk.law (K : SkelK GF) : Prop :=
  ∀ C w d, K.armU C w d → d.db ≠ .none → Skel.Model.MOk C (K.αd d) [0]

/-- (K1, through the maps) **A data step `f` keeps arm `U`'s pure part** (I-F, I-B). For `f = DA.removed`
(`IF_removed.law`; K1: `IF_congr`, `IF_empty`, with `αd` keeping `snaps` and mapping `db`/`pend`), for `openStep`
(`IF_open.law`, `Specs/BootOps.lean`; K1: `bootStage_img`, with `αd` of the empty backend a `bootStage`). -/
abbrev IF_step.law (K : SkelK GF) (f : DA → DA) : Prop :=
  ∀ C w d, K.armU C w d → K.armU C w (f d)

/-- (K1) `removeBackendDurably` keeps arm `U`'s pure part (`bootstrap.go:302-320`). -/
abbrev IF_removed.law (K : SkelK GF) : Prop := IF_step.law K DA.removed

/-- (K1, through the maps) **No WAL beside a removed backend** (I-F at `w = none`; `Discard` after
`removeBackendDurably`, `bootstrap.go:91-96`): I-F at `none` holds of a directory with no backend and no pending
commit, its received images unchanged. K1: `IF` at `none` (vacuous over no backend), with `αw none = none`. -/
abbrev IF_discard.law (K : SkelK GF) : Prop :=
  ∀ C w d, K.armU C w d → d.db = .none → d.pend = .none → K.armU C .none d

end laws

/-! ## The nested updates -/

section nest
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **`Create`'s update served from the member invariant** (I-F, I-S; `wal.go:269-283`, Task 1's F5: committed at
`pdir.Close`'s success). The client holds none of the WAL's abstract state: at the opening (with `notCrashed`, which
refutes the crashed side; the code's token refutes arm `R`) it opens `memberInvU` at arm `U` and hands out the
invariant's `walAbsU ½ w`. At the commit it takes back `walAbsU ½ (made md [] 0)` with the store's mark `WH`, mints
the receipt of the created WAL's index-0 snapshot (`wal.go:181`; `IF_createMOk.law`, at the code's pin `dq`, whose
backend exists: `bootstrapBackend` ran, `dq = openStep _`), and closes arm `R` with the code's quarter, its token and
the mark deposited; it returns the WAL's half (to the code, for the live representation), the receipt (which refutes
arm `U` from then on, `snapAvailR_empty`) and arm `U`'s `FU` (the data store's `preFinU`, I-F, D3-13: `Finalize`,
`bootstrap.go:126`, runs only after this commit, `:118`, and consumes it). An abort closes arm `U` as it was. -/
theorem memberU_createUpd (K : SkelK GF) (hmk : IF_createMOk.law K) (RH WH RU FU : IProp GF) [Timeless FU]
    (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) (md : WalMeta) (dq : DA) (hdb : dq.db ≠ .none)
    (M : CoPset) (hN : (↑memberUN : CoPset) ⊆ M) :
    ⊢ memberInvU (GF := GF) K RH WH RU FU cl id γw γd γc γt γa -∗ bootPreU γd γc dq -∗
      Fs.osAUncX (L := hG.goose_localGS) (fun w : WalAbs => walAbsU (GF := GF) γw (1 : Qp).half w)
        (fun _ (_ : Unit) => iprop(walAbsU (GF := GF) γw (1 : Qp).half (.made md [] 0) ∗ WH))
        (fun _ _ => iprop(walAbsU (GF := GF) γw (1 : Qp).half (.made md [] 0) ∗ snapAvailR γa 0 ∗ FU)) M := by
  iintro #Hmi Hp
  iapply Fs.osAUncX_coiter (L := hG.goose_localGS) _ _ _ iprop(bootPreU (GF := GF) γd γc dq) M $$ [] Hp
  iintro !> Hp
  unfold Fs.osAUncXPre
  iintro Hnc
  iunfold bootPreU at Hp
  icases Hp with ⟨Hq, Htk⟩
  unfold memberInvU
  imod inv_acc hN $$ Hmi with ⟨Hi, Hclose⟩
  icases Hi with (⟨%w, %d, %C, Hw, Hd, HC, Hf, Ha, Hfu, Hr⟩ | ⟨%d, %A, %C, -, -, -, -, -, -, Htk', -⟩ | ⟨Hcr, -⟩)
  rotate_left
  · imod Htk'
    iexfalso; iapply token_exclusive $$ Htk Htk'
  · imod Hcr
    iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod Hw
  imod Hd
  imod Hf with %hf
  icases dataAbsU_agree γd _ _ _ _ $$ Hd Hq with %hdq
  subst hdq
  imod (fupd_mask_subseteq (E1 := M \ ↑memberUN) (E2 := ∅) Std.LawfulSet.empty_subset) with Hmc
  imodintro
  iexists w
  iframe Hw Hnc
  isplit
  · iintro Hw
    imod Hmc with -
    imod Hclose $$ [Hw Hd HC Ha Hfu Hr] with -
    · inext; ileft; iexists w, d, C; iframe Hw Hd HC Ha Hfu Hr; ipureintro; exact hf
    imodintro
    ihave Hp : bootPreU (GF := GF) γd γc _ $$ [Hq Htk]
    · iunfold bootPreU; iframe Hq Htk
    iexact Hp
  · iintro %_ ⟨Hw, Hwh⟩
    imod Hfu
    imod Ha
    imod ghost_map_insert_persist (GF := GF) (γ := γa) (m := (∅ : GMap Nat Unit)) (0 : Nat) () rfl $$ Ha
      with ⟨Ha, #H0⟩
    imod Hmc with -
    imod Hclose $$ [Hd Hq Htk Ha HC Hr Hwh] with -
    · inext; iright; ileft; iexists d, ((∅ : GMap Nat Unit).insert 0 ()), C
      iframe Htk Ha HC Hwh
      isplitl [Hd Hq]
      · iapply (dataAbsU_half_quarters γd d).2; iframe Hd Hq
      isplitr
      · imodintro
        iintro %k %hk
        have hk' : (if (0 : Nat) = k then some () else (none : Option Unit)).isSome :=
          (GMap.mem_dom_list _ k).1 hk
        have hk0 : k = 0 := by by_cases h : (0 : Nat) = k <;> simp_all
        subst hk0
        iunfold snapAvailR; iexact H0
      isplitr [Hr]
      · ipureintro
        refine Skel.Model.MOk_sub (fun j hj => ?_) (hmk C w d hf hdb)
        have hj' : (if (0 : Nat) = j then some () else (none : Option Unit)).isSome :=
          (GMap.mem_dom_list _ j).1 hj
        by_cases h : (0 : Nat) = j <;> simp_all
      ileft; iexact Hr
    imodintro
    isplitl [Hw]
    · iexact Hw
    isplitr [Hfu]
    · iunfold snapAvailR; iexact H0
    · iexact Hfu

/-- **A data store update served from the member invariant** (I-F; S2: the data directory's abstract state moves only
at the boot thread's calls). At `removeBackendDurably`'s commit (the directory fsync, `bootstrap.go:314`;
`f = DA.removed`, `IF_removed.law`), at `bootstrapBackend`'s (`f = openStep`, `IF_open.law`), and any other data update
`d ↦ f d` before `Create`'s commit that keeps arm `U`'s pure part (`hf`). The client's update hands out `dataAbsU ½ d0`:
the code's quarter, pinned at `d0`, with the invariant's (they agree). The commit splits `dataAbsU ½ (f d0)` back,
closes arm `U` at `f d0` and returns the code's quarter at `f d0`. -/
theorem memberU_dataUpd (K : SkelK GF) (RH WH RU FU : IProp GF)
    (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) (d0 : DA) (f : DA → DA) (hf : IF_step.law K f)
    (M : CoPset) (hN : (↑memberUN : CoPset) ⊆ M) :
    ⊢ memberInvU (GF := GF) K RH WH RU FU cl id γw γd γc γt γa -∗ bootPreU γd γc d0 -∗
      Fs.osAUncX (L := hG.goose_localGS) (fun d : DA => dataAbsU (GF := GF) γd (1 : Qp).half d)
        (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half (f d))
        (fun _ _ => bootPreU (GF := GF) γd γc (f d0)) M := by
  iintro #Hmi Hp
  iapply Fs.osAUncX_coiter (L := hG.goose_localGS) _ _ _ iprop(bootPreU (GF := GF) γd γc d0) M $$ [] Hp
  iintro !> Hp
  unfold Fs.osAUncXPre
  iintro Hnc
  iunfold bootPreU at Hp
  icases Hp with ⟨Hq, Htk⟩
  unfold memberInvU
  imod inv_acc hN $$ Hmi with ⟨Hi, Hclose⟩
  icases Hi with (⟨%w, %d, %C, Hw, Hd, HC, Hf, Ha, Hfu, Hr⟩ | ⟨%d, %A, %C, -, -, -, -, -, -, Htk', -⟩ | ⟨Hcr, -⟩)
  rotate_left
  · imod Htk'
    iexfalso; iapply token_exclusive $$ Htk Htk'
  · imod Hcr
    iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod Hw
  imod Hd
  imod Hf with %hw
  icases dataAbsU_agree γd _ _ _ _ $$ Hd Hq with %hdq
  subst hdq
  ihave Hh := (dataAbsU_half_quarters (GF := GF) γd d).2 $$ [Hd Hq]
  · iframe Hd Hq
  imod (fupd_mask_subseteq (E1 := M \ ↑memberUN) (E2 := ∅) Std.LawfulSet.empty_subset) with Hmc
  imodintro
  iexists d
  iframe Hh Hnc
  isplit
  · iintro Hh
    icases (dataAbsU_half_quarters (GF := GF) γd d).1 $$ Hh with ⟨Hd, Hq⟩
    imod Hmc with -
    imod Hclose $$ [Hw Hd HC Ha Hfu Hr] with -
    · inext; ileft; iexists w, d, C; iframe Hw Hd HC Ha Hfu Hr; ipureintro; exact hw
    imodintro
    ihave Hp : bootPreU (GF := GF) γd γc _ $$ [Hq Htk]
    · iunfold bootPreU; iframe Hq Htk
    iexact Hp
  · iintro %_ Hh
    icases (dataAbsU_half_quarters (GF := GF) γd (f d)).1 $$ Hh with ⟨Hd, Hq⟩
    imod Hmc with -
    imod Hclose $$ [Hw Hd HC Ha Hfu Hr] with -
    · inext; ileft; iexists w, f d, C; iframe Hw Hd HC Ha Hfu Hr; ipureintro; exact hf C w d hw
    imodintro
    ihave Hp : bootPreU (GF := GF) γd γc _ $$ [Hq Htk]
    · iunfold bootPreU; iframe Hq Htk
    iexact Hp

/-- **`removeBackendDurably`'s update** (I-F; `bootstrap.go:302-320`, committed at the directory fsync `:314`):
`memberU_dataUpd` at `DA.removed` (`IF_removed.law`). -/
theorem memberU_removeUpd (K : SkelK GF) (hem : IF_removed.law K) (RH WH RU FU : IProp GF)
    (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) (d0 : DA) (M : CoPset)
    (hN : (↑memberUN : CoPset) ⊆ M) :
    ⊢ memberInvU (GF := GF) K RH WH RU FU cl id γw γd γc γt γa -∗ bootPreU γd γc d0 -∗
      Fs.osAUncX (L := hG.goose_localGS) (fun d : DA => dataAbsU (GF := GF) γd (1 : Qp).half d)
        (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half d.removed)
        (fun _ _ => bootPreU (GF := GF) γd γc d0.removed) M :=
  memberU_dataUpd K RH WH RU FU cl id γw γd γc γt γa d0 DA.removed hem M hN

/-- **`bootstrapBackend`'s update with the pre-`Create` fact** (I-F, D3-13, lead 2026-12-11; beside `memberU_dataUpd`):
as `memberU_dataUpd` at `f` (`openStep`, `IF_open.law`), and at the opening the update also hands out `Pre d` of the
directory it opens (for `bootstrapBackend`: its backend is a pre-`Create` image, `bkPreImageU`, which the low-level
callee's first-start arm needs). `Pre` holds at arm `U` with no WAL (`hpi`: `IF_preImage.law`, K1's `IF` at `none`); the
WAL is none because the code holds the WAL store's examined, uncreated handle `Wn` (`isWalStoreU`: Go calls
`bootstrapBackend(cfg, false)` after `Exist`'s `false` or after `Discard`, `bootstrap.go:75-96` before `:101`), which
agrees with the invariant's `walAbsU ½ w` only at `none` (`hwn`: `walU.isNone.law`, at the update's mask inside the
member invariant). `Wn` is the update's frame: given back at the abort and the commit. -/
theorem memberU_dataUpdPre (K : SkelK GF) (RH WH RU FU Wn : IProp GF)
    (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) (d0 : DA) (f : DA → DA) (hf : IF_step.law K f)
    (Pre : DA → Prop) (hpi : ∀ C d, K.armU C .none d → Pre d)
    (M : CoPset) (hN : (↑memberUN : CoPset) ⊆ M)
    (hwn : ∀ w : WalAbs, ⊢ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ Wn -∗
      walAbsU (GF := GF) γw (1 : Qp).half w ={M \ ↑memberUN}=∗
      ⌜w = .none⌝ ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Wn ∗ walAbsU (GF := GF) γw (1 : Qp).half w) :
    ⊢ memberInvU (GF := GF) K RH WH RU FU cl id γw γd γc γt γa -∗ bootPreU γd γc d0 -∗ Wn -∗
      Fs.osAUncX (L := hG.goose_localGS) (fun d : DA => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗ ⌜Pre d⌝))
        (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half (f d))
        (fun _ _ => iprop(bootPreU (GF := GF) γd γc (f d0) ∗ Wn)) M := by
  iintro #Hmi Hp Hwn
  ihave Hpw : iprop(bootPreU (GF := GF) γd γc d0 ∗ Wn) $$ [Hp Hwn]
  · iframe Hp Hwn
  iapply Fs.osAUncX_coiter (L := hG.goose_localGS) _ _ _ iprop(bootPreU (GF := GF) γd γc d0 ∗ Wn) M $$ [] Hpw
  iintro !> ⟨Hp, Hwn⟩
  unfold Fs.osAUncXPre
  iintro Hnc
  iunfold bootPreU at Hp
  icases Hp with ⟨Hq, Htk⟩
  unfold memberInvU
  imod inv_acc hN $$ Hmi with ⟨Hi, Hclose⟩
  icases Hi with (⟨%w, %d, %C, Hw, Hd, HC, Hf, Ha, Hfu, Hr⟩ | ⟨%d, %A, %C, -, -, -, -, -, -, Htk', -⟩ | ⟨Hcr, -⟩)
  rotate_left
  · imod Htk'
    iexfalso; iapply token_exclusive $$ Htk Htk'
  · imod Hcr
    iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod Hw
  imod Hd
  imod Hf with %hw
  imod hwn w $$ Hnc Hwn Hw with ⟨%hwn0, Hnc, Hwn, Hw⟩
  subst hwn0
  icases dataAbsU_agree γd _ _ _ _ $$ Hd Hq with %hdq
  subst hdq
  ihave Hh := (dataAbsU_half_quarters (GF := GF) γd d).2 $$ [Hd Hq]
  · iframe Hd Hq
  imod (fupd_mask_subseteq (E1 := M \ ↑memberUN) (E2 := ∅) Std.LawfulSet.empty_subset) with Hmc
  imodintro
  ihave Hα : iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗ ⌜Pre d⌝) $$ [Hh]
  · iframe Hh; ipureintro; exact hpi C d hw
  iexists d
  iframe Hα Hnc
  isplit
  · iintro ⟨Hh, -⟩
    icases (dataAbsU_half_quarters (GF := GF) γd d).1 $$ Hh with ⟨Hd, Hq⟩
    imod Hmc with -
    imod Hclose $$ [Hw Hd HC Ha Hfu Hr] with -
    · inext; ileft; iexists WalAbs.none, d, C; iframe Hw Hd HC Ha Hfu Hr; ipureintro; exact hw
    imodintro
    ihave Hres : iprop(bootPreU (GF := GF) γd γc d ∗ Wn) $$ [Hq Htk Hwn]
    · iframe Hwn; iunfold bootPreU; iframe Hq Htk
    iexact Hres
  · iintro %_ Hh
    icases (dataAbsU_half_quarters (GF := GF) γd (f d)).1 $$ Hh with ⟨Hd, Hq⟩
    imod Hmc with -
    imod Hclose $$ [Hw Hd HC Ha Hfu Hr] with -
    · inext; ileft; iexists WalAbs.none, f d, C; iframe Hw Hd HC Ha Hfu Hr; ipureintro; exact hf C _ d hw
    imodintro
    ihave Hres : iprop(bootPreU (GF := GF) γd γc (f d) ∗ Wn) $$ [Hq Htk Hwn]
    · iframe Hwn; iunfold bootPreU; iframe Hq Htk
    iexact Hres

/-- **`Discard`'s update served from the member invariant** (I-F; `unsaved.go:114`, its first rename; Task 1's F1:
`none → none` too). The code's quarter pins the data directory at `d0` with no backend and no pending commit
(developer fact: "`Discard` runs only after `removeBackendDurably` succeeded", `bootstrap.go:91-96`), so the commit
closes arm `U` at `none` (`IF_discard.law`). Without that quarter the obligation would be on a `d` the client knows
nothing of. -/
theorem memberU_discardUpd (K : SkelK GF) (hdi : IF_discard.law K) (RH WH RU FU : IProp GF)
    (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) (d0 : DA) (hd0 : d0.db = .none ∧ d0.pend = .none)
    (M : CoPset) (hN : (↑memberUN : CoPset) ⊆ M) :
    ⊢ memberInvU (GF := GF) K RH WH RU FU cl id γw γd γc γt γa -∗ bootPreU γd γc d0 -∗
      Fs.osAUncX (L := hG.goose_localGS) (fun w : WalAbs => walAbsU (GF := GF) γw (1 : Qp).half w)
        (fun _ (_ : Unit) => walAbsU (GF := GF) γw (1 : Qp).half .none)
        (fun _ _ => bootPreU (GF := GF) γd γc d0) M := by
  iintro #Hmi Hp
  iapply Fs.osAUncX_coiter (L := hG.goose_localGS) _ _ _ iprop(bootPreU (GF := GF) γd γc d0) M $$ [] Hp
  iintro !> Hp
  unfold Fs.osAUncXPre
  iintro Hnc
  iunfold bootPreU at Hp
  icases Hp with ⟨Hq, Htk⟩
  unfold memberInvU
  imod inv_acc hN $$ Hmi with ⟨Hi, Hclose⟩
  icases Hi with (⟨%w, %d, %C, Hw, Hd, HC, Hf, Ha, Hfu, Hr⟩ | ⟨%d, %A, %C, -, -, -, -, -, -, Htk', -⟩ | ⟨Hcr, -⟩)
  rotate_left
  · imod Htk'
    iexfalso; iapply token_exclusive $$ Htk Htk'
  · imod Hcr
    iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod Hw
  imod Hd
  imod Hf with %hf
  icases dataAbsU_agree γd _ _ _ _ $$ Hd Hq with %hdq
  subst hdq
  imod (fupd_mask_subseteq (E1 := M \ ↑memberUN) (E2 := ∅) Std.LawfulSet.empty_subset) with Hmc
  imodintro
  iexists w
  iframe Hw Hnc
  isplit
  · iintro Hw
    imod Hmc with -
    imod Hclose $$ [Hw Hd HC Ha Hfu Hr] with -
    · inext; ileft; iexists w, d, C; iframe Hw Hd HC Ha Hfu Hr; ipureintro; exact hf
    imodintro
    ihave Hp : bootPreU (GF := GF) γd γc _ $$ [Hq Htk]
    · iunfold bootPreU; iframe Hq Htk
    iexact Hp
  · iintro %_ Hw
    imod Hmc with -
    imod Hclose $$ [Hw Hd HC Ha Hfu Hr] with -
    · inext; ileft; iexists WalAbs.none, d, C; iframe Hw Hd HC Ha Hfu Hr; ipureintro
      exact hdi C w d hf hd0.1 hd0.2
    imodintro
    ihave Hp : bootPreU (GF := GF) γd γc _ $$ [Hq Htk]
    · iunfold bootPreU; iframe Hq Htk
    iexact Hp

end nest

end Skel
end etcd_dist
end EtcdGrove
end Perennial
