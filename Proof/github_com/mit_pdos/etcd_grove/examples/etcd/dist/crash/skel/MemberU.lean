/- Lean-first (no Rocq counterpart).

**The member invariant before the WAL's birth, and the boot thread's nested updates** (skeleton K2-boot,
etcd-grove-d4 hSC, 2026-12-11; design `notes/crash-dev/design.md` §2 "I-F, revised", §7 Task 3, with the K2-boot
verdict's amendments, pending the coordinator's OK: the `dataAbs` split ½/¼/¼ and I-F at `w = none` as `bootStage`).

The member invariant `memberInvU` holds what ties the WAL's and the data directory's abstract states (I-F) while the
member's WAL is not created, with raft's durable state at `RaftState.init` (I-R), and has a crashed side. Two arms:
* `U` (before `Create`'s commit): `walAbs ½ w`, `dataAbs ¼ d`, `⌜IF w d⌝`; the boot thread holds the other `dataAbs ¼`
  and a token `γc` (`bootPreU`);
* `R` (from `Create`'s commit on: the born/run arm's shape `memberInvB`, K2-restart's (S2-b), deposited at `Create`'s
  commit rather than at `bootstrap`'s end, since nothing after `Create` needs the code's pin): `dataAbs ½ d`,
  `⌜IFc d⌝`, the token `γc`; `walAbs`'s halves are the code's, for the WAL's live representation (design §3).

The relations `IF` (I-F, design §2's table, with `w = none` revised to `bootStage`) and `IFc` (I-F once the WAL is
created) are K1's (`skel/Model`); this module is generic in them and takes the pure facts it uses as `abbrev … .law`
hypotheses (`IF_create.law`, `IF_empty.law`, `IF_discard.law`).

The nested updates (risk R1 at depth two), each a client update in `osAUncX`'s shape (the shape the WAL's and the
data store's specs take, `skel/Specs/BootOps.lean`), served from `memberInvU` and the boot thread's `bootPreU`:
* `memberU_createUpd`: `wal.Create`'s commit (after `wal.go:269`, at `pdir.Close`'s success: Task 1's F5);
* `memberU_removeUpd` (`memberU_dataUpd`) at `removeBackendDurably`'s commit (the directory fsync, `bootstrap.go:314`);
* `memberU_discardUpd`: `wal.Discard`'s commit (its first rename, `unsaved.go:114`; or `none → none`, Task 1's F1).

Each opens `memberInvU` at the opening of the `os` step's update, where `notCrashed` is at hand (it refutes the
crashed arm), and closes it at the abort or the commit, which get no `notCrashed` (`Proof/os/SharedAuX.lean`). No later
credit is needed: the abstract states and the pure relation are timeless, raft's part stays under the later and goes
back unchanged.

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.Abs
public import Proof.os.SharedAuX
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecs
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.Token
public import Perennial.Ghost.GhostMap
public import Spec.go_etcd_io.raft.v3.Api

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

/-! ## The abstract states' ghost variables -/

/-- The WAL's abstract state is countable (for its ghost variable). I-W: the WAL directory's abstract state
(`Robust.WalAbs`, `wal.go:102-283`). -/
instance walAbsU_countable [GooseExts] : Pos.Countable WalAbs :=
  .ofInjective (fun
      | .none => Pos.Countable.encode ((0 : Nat), ([] : List w8), ([] : List StorContents), (0 : Nat))
      | .made md H m => Pos.Countable.encode ((1 : Nat), md, H, m))
    (by
      rintro (_ | ⟨_, _, _⟩) (_ | ⟨_, _, _⟩) h <;> have h := Pos.encode_inj h <;> simp_all)

/-- The data directory's abstract state is countable. I-B: the data directory's abstract state (`Robust.DataAbs`,
`backend.go`, `bootstrap.go:302-345`). -/
instance dataAbsU_countable [GooseExts] : Pos.Countable DataAbs :=
  .ofInjective (fun d => Pos.Countable.encode (d.db, d.pend))
    (by
      rintro ⟨_, _⟩ ⟨_, _⟩ h
      have h := Pos.encode_inj h
      simp_all)

instance walAbs_inhabited [GooseExts] : Inhabited WalAbs := ⟨.none⟩
instance dataAbs_inhabited [GooseExts] : Inhabited DataAbs := ⟨DataAbs.empty⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **A share of the WAL's abstract state** (I-W, I-F: the WAL directory as a restart reads it, `wal.go:102-283`,
`unsaved.go`). The WAL store holds ½ (`isWalStoreU`), the member invariant ½ until `Create`'s return. -/
def walAbsU (γw : GName) (q : Qp) (w : WalAbs) : IProp GF := ghostVar γw q w

/-- **A share of the data directory's abstract state** (I-B, I-F: the durable backend and its pending commit,
`bootstrap.go:302-345`; shape S2: frozen at the backend's open, the current data in the backend's payload). The data
store holds ½; the member invariant ¼ and the boot thread ¼ until `bootstrap`'s end, the member invariant ½ after.
The boot thread's ¼ records the developer fact **"`Discard` runs only after `removeBackendDurably` succeeded"**
(`bootstrap.go:91-96`): it pins the data directory at `DataAbs.empty` from the removal's commit to `Discard`'s. -/
def dataAbsU (γd : GName) (q : Qp) (d : DataAbs) : IProp GF := ghostVar γd q d

instance walAbsU_timeless (γw : GName) (q : Qp) (w : WalAbs) : Timeless (walAbsU (GF := GF) γw q w) := by
  unfold walAbsU; infer_instance

instance dataAbsU_timeless (γd : GName) (q : Qp) (d : DataAbs) : Timeless (dataAbsU (GF := GF) γd q d) := by
  unfold dataAbsU; infer_instance

/-- The quarter of `dataAbsU` (the member invariant's and the boot thread's share before `bootstrap`'s end). -/
abbrev qQ : Qp := (1 : Qp).half.half

theorem dataAbsU_half_quarters (γd : GName) (d : DataAbs) :
    (dataAbsU (GF := GF) γd (1 : Qp).half d : IProp GF) ⊣⊢ dataAbsU γd qQ d ∗ dataAbsU γd qQ d := by
  unfold dataAbsU
  exact ghostVar_split_half γd (1 : Qp).half d

theorem dataAbsU_agree (γd : GName) (q1 : Qp) (d1 : DataAbs) (q2 : Qp) (d2 : DataAbs) :
    ⊢ dataAbsU (GF := GF) γd q1 d1 -∗ dataAbsU γd q2 d2 -∗ ⌜d1 = d2⌝ := by
  unfold dataAbsU
  exact ghostVar_agree γd d1 q1 d2 q2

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

/-- A receipt refutes the empty receipt authority (arm `U`'s, before `Create`'s commit mints the index-0 receipt). -/
theorem snapAvailR_empty (γa : GName) (j : Nat) :
    ⊢ snapAvailR (GF := GF) γa j -∗ ghostMapAuth γa 1 (∅ : GMap Nat Unit) -∗ False := by
  iintro Hr Ha
  iunfold snapAvailR at Hr
  ihave %h := ghost_map_lookup $$ Ha Hr
  simp at h

/-- **The member invariant before the WAL's birth** (I-F, design §2 "I-F, revised"; bootstrap.go:52-158: the
fresh path's `Exist`, `Unsaved`, `removeBackendDurably`, `Discard`, `Create`). Two arms and the crashed side:
* `U` (before `Create`'s commit): `walAbsU ½ w`, `dataAbsU ¼ d`, `⌜IF w d⌝`, the snapshot receipts' authority at `∅`
  (I-S: nothing received before the first start's `Create`), raft's part;
* `R` (from `Create`'s commit on: the born/run arm's shape, `memberInvB`, K2-restart's (S2-b)): no `walAbsU` (its halves
  go to the code at `Create`'s commit, for the WAL's live representation, design §3), `dataAbsU ½ d` (the code's
  quarter deposited), `⌜IFc d⌝`, the code's token `γc` (deposited with it); the snapshot receipts' authority `A`
  with its receipts (`snapAvailR γa k` for every `k ∈ A`, so a receipt can be re-issued), every one available (I-S, K2-restart's amendment: the crash law needs "the WAL's newest valid snapshot is
  available" and the arm cannot read `w`; `SnapAvail` is K1's); raft's part, or `RH` once raft's state is handed to
  raft's durable invariant at `StartNode` (I-R, `raft.go`/`node.go` StartNode; a restart enters arm `R` with `RH`);
* crashed: `crashed ∗ token γt` (the crash handler holds `token γt` and takes the arm out, one later credit).
`IF` and `IFc` are K1's relations. -/
def memberInvU (IF : WalAbs → DataAbs → Prop) (IFc : DataAbs → Prop) (SnapAvail : DataAbs → Nat → Prop)
    (RH : IProp GF) (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) : IProp GF :=
  inv memberUN iprop(
    (∃ (w : WalAbs) (d : DataAbs), walAbsU γw (1 : Qp).half w ∗ dataAbsU γd qQ d ∗ ⌜IF w d⌝ ∗
      ghostMapAuth γa 1 (∅ : GMap Nat Unit) ∗ memberRaftU cl id) ∨
    (∃ (d : DataAbs) (A : GMap Nat Unit), dataAbsU γd (1 : Qp).half d ∗ ghostMapAuth γa 1 A ∗
      □ (∀ k, ⌜A.lookup k = some ()⌝ → snapAvailR γa k) ∗
      ⌜IFc d ∧ ∀ j, A.lookup j = some () → SnapAvail d j⌝ ∗ token (GF := GF) γc ∗ (memberRaftU cl id ∨ RH)) ∨
    (crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token (GF := GF) γt))

instance memberInvU_persistent (IF : WalAbs → DataAbs → Prop) (IFc : DataAbs → Prop)
    (SnapAvail : DataAbs → Nat → Prop) (RH : IProp GF) (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) :
    Persistent (memberInvU (GF := GF) IF IFc SnapAvail RH cl id γw γd γc γt γa) := by
  unfold memberInvU; infer_instance

/-- **The boot thread's share before `Create`'s commit** (I-F; `bootstrap.go:75-140`: `Exist`, `Unsaved`,
`removeBackendDurably`, `Discard`, `bootstrapBackend` and `bootstrapStorage`'s `Create`, in that order): its quarter of
the data directory's abstract state at `d` (developer fact **"`Discard` runs only after `removeBackendDurably`
succeeded"**, `bootstrap.go:91-96`) and the token `γc` that `Create`'s commit deposits into the member invariant with
the quarter (developer fact **"`bootstrap` creates the WAL once, after the removal and the discard"**,
`bootstrap.go:91-96, 136`): the token refutes arm `R` at every update before `Create`'s commit. -/
def bootPreU (γd γc : GName) (d : DataAbs) : IProp GF := iprop(dataAbsU γd qQ d ∗ token (GF := GF) γc)

end defs

/-! ## K1's pure facts used here (hypotheses until K1 proves them) -/

section laws
variable [GooseExts]

/-- (K1) **`Create` keeps I-F** (I-F; `wal.go:102-283`): any backend admitted beside an unborn WAL is admitted beside
the created one (`IF w d → IFc d`; for M1's `IF`: `bootStage ⊆ IFc`). -/
abbrev IF_create.law (IF : WalAbs → DataAbs → Prop) (IFc : DataAbs → Prop) : Prop :=
  ∀ w d, IF w d → IFc d

/-- (K1) **The removed backend is admitted at every unborn WAL** (I-F; `removeBackendDurably`, `bootstrap.go:302-320`):
`IF w d → IF w DataAbs.empty`. -/
abbrev IF_empty.law (IF : WalAbs → DataAbs → Prop) : Prop :=
  ∀ w d, IF w d → IF w DataAbs.empty

/-- (K1) **No WAL and no backend is admitted** (I-F at `w = none`: "before `Create` no commit with ci > 0 is
durable"; `Discard` after `removeBackendDurably`, `bootstrap.go:91-96`): `IF .none DataAbs.empty`. -/
abbrev IF_discard.law (IF : WalAbs → DataAbs → Prop) : Prop :=
  IF .none DataAbs.empty

/-- (K1) **The index-0 snapshot is available once a backend exists** (I-S; `wal.Create` writes
`SaveSnapshot(walpb.Snapshot{Index: 0, Term: 0})`, `server/storage/wal/wal.go:181`, so the created WAL's newest valid
snapshot is index 0; the backend `bootstrapBackend` opened before it, `bootstrap.go:103`, is at or past it):
`IF w d → d.db ≠ none → SnapAvail d 0`. -/
abbrev IF_snap0.law (IF : WalAbs → DataAbs → Prop) (SnapAvail : DataAbs → Nat → Prop) : Prop :=
  ∀ w d, IF w d → d.db ≠ none → SnapAvail d 0

end laws

/-! ## The nested updates -/

section nest
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **`Create`'s update served from the member invariant** (I-F; `wal.go:269-283`, Task 1's F5: committed at
`pdir.Close`'s success). The client holds none of the WAL's abstract state: at the opening (with `notCrashed`, which
refutes the crashed side; the code's token refutes arm `R`) it opens `memberInvU` at arm `U` and hands out the
invariant's `walAbsU ½ w`, whatever `w` (the store refutes any but `none`, Task 1). At the commit it takes back
`walAbsU ½ (made md [] 0)`, which goes to the code (for the WAL's live representation, design §3), and closes at arm
`R` with the code's quarter and token deposited (`IF_create.law`), minting the receipt of the created WAL's index-0
snapshot (`wal.go:181`; `IF_snap0.law`, at the code's pin `dq`, whose backend exists: `bootstrapBackend` ran,
`dq = openStep _`), which it also returns (it refutes arm `U` from then on, `snapAvailR_empty`). An abort closes arm
`U` as it was. -/
theorem memberU_createUpd (IF : WalAbs → DataAbs → Prop) (IFc : DataAbs → Prop) (hcr : IF_create.law IF IFc)
    (SnapAvail : DataAbs → Nat → Prop) (hs0 : IF_snap0.law IF SnapAvail) (RH : IProp GF)
    (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) (md : WalMeta) (dq : DataAbs) (hdb : dq.db ≠ none)
    (M : CoPset) (hN : (↑memberUN : CoPset) ⊆ M) :
    ⊢ memberInvU (GF := GF) IF IFc SnapAvail RH cl id γw γd γc γt γa -∗ bootPreU γd γc dq -∗
      Fs.osAUncX (L := hG.goose_localGS) (fun w : WalAbs => walAbsU (GF := GF) γw (1 : Qp).half w)
        (fun _ (_ : Unit) => walAbsU (GF := GF) γw (1 : Qp).half (.made md [] 0))
        (fun _ _ => iprop(walAbsU (GF := GF) γw (1 : Qp).half (.made md [] 0) ∗ snapAvailR γa 0)) M := by
  iintro #Hmi Hp
  iapply Fs.osAUncX_coiter (L := hG.goose_localGS) _ _ _ iprop(bootPreU (GF := GF) γd γc dq) M $$ [] Hp
  iintro !> Hp
  unfold Fs.osAUncXPre
  iintro Hnc
  iunfold bootPreU at Hp
  icases Hp with ⟨Hq, Htk⟩
  unfold memberInvU
  imod inv_acc hN $$ Hmi with ⟨Hi, Hclose⟩
  icases Hi with (⟨%w, %d, Hw, Hd, Hf, Ha, Hr⟩ | ⟨%d, %A, -, -, -, -, Htk', -⟩ | ⟨Hcr, -⟩)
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
    imod Hclose $$ [Hw Hd Ha Hr] with -
    · inext; ileft; iexists w, d; iframe Hw Hd Ha Hr; ipureintro; exact hf
    imodintro
    ihave Hp : bootPreU (GF := GF) γd γc _ $$ [Hq Htk]
    · iunfold bootPreU; iframe Hq Htk
    iexact Hp
  · iintro %_ Hw
    imod ghost_map_insert_persist (GF := GF) (γ := γa) (0 : Nat) () (by simp) $$ Ha with ⟨Ha, #H0⟩
    imod Hmc with -
    imod Hclose $$ [Hd Hq Htk Ha Hr] with -
    · inext; iright; ileft; iexists d, ((∅ : GMap Nat Unit).insert 0 ())
      iframe Htk Ha
      isplitl [Hd Hq]
      · iapply (dataAbsU_half_quarters γd d).2; iframe Hd Hq
      isplitr
      · imodintro
        iintro %k %hk
        have hk0 : k = 0 := by simpa using hk
        subst hk0
        iunfold snapAvailR; iexact H0
      isplitr [Hr]
      · ipureintro
        refine ⟨hcr w d hf, ?_⟩
        intro j hj
        have hj0 : j = 0 := by simpa using hj
        subst hj0
        exact hs0 w d hf hdb
      ileft; iexact Hr
    imodintro
    iframe Hw
    iunfold snapAvailR; iexact H0

/-- **A data store update served from the member invariant** (I-F; S2: the data directory's abstract state moves only
at the boot thread's calls). At `removeBackendDurably`'s commit (the directory fsync, `bootstrap.go:314`;
`f = fun _ => DataAbs.empty`, `IF_empty.law`; at `bootstrapBackend`'s, `f = openStep`, `IF_open.law`), and any other
data update `d ↦ f d` before `Create`'s commit that keeps I-F at the pinned `d0` (`hf`). The
client's update hands out `dataAbsU ½ d0`: the code's quarter, pinned at `d0`, with the invariant's (they agree).
The commit splits `dataAbsU ½ (f d0)` back, closes arm `U` at `f d0` and returns the code's quarter at `f d0`. -/
theorem memberU_dataUpd (IF : WalAbs → DataAbs → Prop) (IFc : DataAbs → Prop)
    (SnapAvail : DataAbs → Nat → Prop) (RH : IProp GF)
    (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) (d0 : DataAbs) (f : DataAbs → DataAbs) (hf : ∀ w, IF w d0 → IF w (f d0))
    (M : CoPset)
    (hN : (↑memberUN : CoPset) ⊆ M) :
    ⊢ memberInvU (GF := GF) IF IFc SnapAvail RH cl id γw γd γc γt γa -∗ bootPreU γd γc d0 -∗
      Fs.osAUncX (L := hG.goose_localGS) (fun d : DataAbs => dataAbsU (GF := GF) γd (1 : Qp).half d)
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
  icases Hi with (⟨%w, %d, Hw, Hd, Hf, Ha, Hr⟩ | ⟨%d, %A, -, -, -, -, Htk', -⟩ | ⟨Hcr, -⟩)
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
    imod Hclose $$ [Hw Hd Ha Hr] with -
    · inext; ileft; iexists w, d; iframe Hw Hd Ha Hr; ipureintro; exact hw
    imodintro
    ihave Hp : bootPreU (GF := GF) γd γc _ $$ [Hq Htk]
    · iunfold bootPreU; iframe Hq Htk
    iexact Hp
  · iintro %_ Hh
    icases (dataAbsU_half_quarters (GF := GF) γd (f d)).1 $$ Hh with ⟨Hd, Hq⟩
    imod Hmc with -
    imod Hclose $$ [Hw Hd Ha Hr] with -
    · inext; ileft; iexists w, f d; iframe Hw Hd Ha Hr; ipureintro; exact hf w hw
    imodintro
    ihave Hp : bootPreU (GF := GF) γd γc _ $$ [Hq Htk]
    · iunfold bootPreU; iframe Hq Htk
    iexact Hp

/-- **`removeBackendDurably`'s update** (I-F; `bootstrap.go:302-320`, committed at the directory fsync `:314`):
`memberU_dataUpd` at `DataAbs.empty` (`IF_empty.law`). -/
theorem memberU_removeUpd (IF : WalAbs → DataAbs → Prop) (IFc : DataAbs → Prop) (hem : IF_empty.law IF)
    (SnapAvail : DataAbs → Nat → Prop) (RH : IProp GF)
    (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) (d0 : DataAbs) (M : CoPset)
    (hN : (↑memberUN : CoPset) ⊆ M) :
    ⊢ memberInvU (GF := GF) IF IFc SnapAvail RH cl id γw γd γc γt γa -∗ bootPreU γd γc d0 -∗
      Fs.osAUncX (L := hG.goose_localGS) (fun d : DataAbs => dataAbsU (GF := GF) γd (1 : Qp).half d)
        (fun _ (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half DataAbs.empty)
        (fun _ _ => bootPreU (GF := GF) γd γc DataAbs.empty) M :=
  memberU_dataUpd IF IFc SnapAvail RH cl id γw γd γc γt γa d0 (fun _ => DataAbs.empty) (fun w h => hem w d0 h) M hN

/-- **`Discard`'s update served from the member invariant** (I-F; `unsaved.go:114`, its first rename; Task 1's F1:
`none → none` too). The code's quarter pins the data directory at `DataAbs.empty` (developer fact: "`Discard` runs only
after `removeBackendDurably` succeeded", `bootstrap.go:91-96`), so the commit closes arm `U` at `none`
(`IF_discard.law`). Without that quarter the obligation `IF .none d` would be on a `d` the client knows nothing of. -/
theorem memberU_discardUpd (IF : WalAbs → DataAbs → Prop) (IFc : DataAbs → Prop) (hdi : IF_discard.law IF)
    (SnapAvail : DataAbs → Nat → Prop) (RH : IProp GF)
    (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) (M : CoPset) (hN : (↑memberUN : CoPset) ⊆ M) :
    ⊢ memberInvU (GF := GF) IF IFc SnapAvail RH cl id γw γd γc γt γa -∗ bootPreU γd γc DataAbs.empty -∗
      Fs.osAUncX (L := hG.goose_localGS) (fun w : WalAbs => walAbsU (GF := GF) γw (1 : Qp).half w)
        (fun _ (_ : Unit) => walAbsU (GF := GF) γw (1 : Qp).half .none)
        (fun _ _ => bootPreU (GF := GF) γd γc DataAbs.empty) M := by
  iintro #Hmi Hp
  iapply Fs.osAUncX_coiter (L := hG.goose_localGS) _ _ _ iprop(bootPreU (GF := GF) γd γc DataAbs.empty) M $$ [] Hp
  iintro !> Hp
  unfold Fs.osAUncXPre
  iintro Hnc
  iunfold bootPreU at Hp
  icases Hp with ⟨Hq, Htk⟩
  unfold memberInvU
  imod inv_acc hN $$ Hmi with ⟨Hi, Hclose⟩
  icases Hi with (⟨%w, %d, Hw, Hd, Hf, Ha, Hr⟩ | ⟨%d, %A, -, -, -, -, Htk', -⟩ | ⟨Hcr, -⟩)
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
    imod Hclose $$ [Hw Hd Ha Hr] with -
    · inext; ileft; iexists w, DataAbs.empty; iframe Hw Hd Ha Hr; ipureintro; exact hf
    imodintro
    ihave Hp : bootPreU (GF := GF) γd γc _ $$ [Hq Htk]
    · iunfold bootPreU; iframe Hq Htk
    iexact Hp
  · iintro %_ Hw
    imod Hmc with -
    imod Hclose $$ [Hw Hd Ha Hr] with -
    · inext; ileft; iexists WalAbs.none, DataAbs.empty; iframe Hw Hd Ha Hr; ipureintro; exact hdi
    imodintro
    ihave Hp : bootPreU (GF := GF) γd γc _ $$ [Hq Htk]
    · iunfold bootPreU; iframe Hq Htk
    iexact Hp

end nest

end Skel
end etcd_dist
end EtcdGrove
end Perennial
