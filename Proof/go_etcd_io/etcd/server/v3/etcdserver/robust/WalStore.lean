/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M1's WAL component; branch `robust-scaffold-wal/2026-12-09`, not for landing).** The WAL
store: the component invariant holding the WAL's abstract state (`WalAbs`, `Abs.lean`) with its representation over
today's WAL pieces, and the nesting lemma that serves a caller's update over the abstract state from it at an `os`
step (R1). The exported interface follows the coupling note (`etcd-robust-coupling.md` §3.1, adopted 2026-12-09):
the lifecycle as `walFresh` halves and the persistent `walSaved`; the contents as the existing history resources. The
nesting lemma is generic in the client's view of the state (`wa`/`wb`).

- `walStore Nc γw Rep tok`: `inv Nc ((∃ w, ghostVar γw ½ w ∗ Rep w) ∨ crashed ∗ tok)`.
- `walStore_nest`: a client's `osAUncX` over `ghostVar γw ½` (its abstract pre-state `wa x`, post-state `wb x o`), and a
  step of the representation (`hRep`: `Rep (wa x)` holds the `os` step's precondition, and gives `Rep` back on an
  abort and `Rep (wb x o)` on a commit), give the `os` step's `osAUncX`. Proved (no `sorry`): the toy of R1
  (`logs/h7/n4b/r1-R1.lean`) with binders.
- `walRep h`: the representation over the WAL handle `h`'s pieces (`walNoSaveF0I`/`walNoSaveF1` for `none` and a
  WAL with no `Save`; otherwise the open WAL's `walHistH`/`walSyncedLb`, or its closed files `walFilesK`, against the
  op-granular abstract history `walReadsOf Hs`, finding B), timeless; the masks (`walStoreN` inside `WalFs.walAuMask`).
- The lifecycle as exported (coupling note §3.1): `walFresh` halves, the persistent `walSaved`, `walFresh_saved`,
  the birth `walFresh_birth`.

Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.Abs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalReads
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep
public import Proof.os.SharedAuX
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.Token

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs

instance walAbs_countable [GooseExts] : Pos.Countable WalAbs :=
  .ofInjective (fun
      | .none => Pos.Countable.encode ((0 : Nat), ([] : List w8), ([] : List StorContents), (0 : Nat))
      | .made md H m => Pos.Countable.encode ((1 : Nat), md, H, m))
    (by
      rintro (_ | ⟨_, _, _⟩) (_ | ⟨_, _, _⟩) h <;> have h := Pos.encode_inj h <;> simp_all)

/-! ## The store and the nesting lemma (generic) -/

section store
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]

/-- **The WAL store**: the abstract state's authoritative half `γw` with its representation, or, after a crash, the
store's crash token `tok` (the component's restart takes the invariant's content out by it). -/
def walStore (Nc : Namespace) (γw : GName) (Rep : WalAbs → IProp GF) (tok : IProp GF) : IProp GF :=
  inv Nc iprop((∃ w : WalAbs, ghostVar γw (1 : Qp).half w ∗ Rep w) ∨ crashed ∗ tok)

instance walStore_persistent (Nc : Namespace) (γw : GName) (Rep : WalAbs → IProp GF) (tok : IProp GF) :
    Persistent (walStore (L := L) Nc γw Rep tok) := by
  unfold walStore; infer_instance

/-- **Nesting at an `os` step** (R1, generalized): the store opened with the token the `os` step's opening lends, the
client's update opened inside with the same token (returned at once), both closed at the step's abort or commit,
which need no token. The `os` step's result is the client's, for some choice `x` of its opening. -/
theorem walStore_nest {X Y A : Type} (Nc : Namespace) (γw : GName) (Rep : WalAbs → IProp GF) (tok : IProp GF)
    [hRt : ∀ w, Timeless (Rep w)] [Timeless tok]
    (wa : X → WalAbs) (wb : X → A → WalAbs) (Qc : X → A → IProp GF) (Mc M : CoPset)
    (αos : Y → IProp GF) (βos : Y → A → IProp GF)
    (hNc : (↑Nc : CoPset) ⊆ M) (hMc : Mc ⊆ M \ ↑Nc)
    (hRep : ∀ x, Rep (wa x) ⊢
      ∃ y, αos y ∗ ((αos y -∗ Rep (wa x)) ∧ (∀ o, βos y o -∗ Rep (wb x o)))) :
    ⊢ walStore (L := L) Nc γw Rep tok -∗
      osAUncX (L := L) (fun x => ghostVar γw (1 : Qp).half (wa x)) (fun x o => ghostVar γw (1 : Qp).half (wb x o))
        Qc Mc -∗
      osAUncX (L := L) αos βos (fun _ o => iprop(∃ x, Qc x o)) M := by
  iintro #Hinv Hc
  iunfold walStore at Hinv
  iapply osAUncX_coiter αos βos (fun _ o => iprop(∃ x, Qc x o))
    (osAUncX (L := L) (fun x => ghostVar γw (1 : Qp).half (wa x)) (fun x o => ghostVar γw (1 : Qp).half (wb x o))
      Qc Mc) M $$ [] Hc
  iintro !> Hc
  unfold osAUncXPre
  iintro Hnc
  imod inv_acc hNc $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%c, Hw, Hrep⟩ | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod (fupd_mask_subseteq hMc) with Hmc
  ihave Hacc := osAUncX_unfold _ _ _ Mc $$ Hc
  unfold osAUncXPre
  imod Hacc $$ Hnc with ⟨%x, Hα, Hnc, Hcl⟩
  icases ghostVar_agree γw _ _ _ _ $$ Hα Hw with %hc
  subst hc
  icases hRep x $$ Hrep with ⟨%y, Hos, Hback⟩
  imodintro
  iexists y
  iframe Hos Hnc
  isplit
  · iintro Hos
    icases Hback with ⟨Hb, -⟩
    ihave Hrep := Hb $$ Hos
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ Hα with Hc
    imod Hmc with -
    imod Hclose $$ [Hw Hrep] with -
    · inext; ileft; iexists (wa x); iframe Hw Hrep
    imodintro
    iexact Hc
  · iintro %o Hβ
    icases Hback with ⟨-, Hf⟩
    ihave Hrep := Hf $$ %o Hβ
    imod ghostVar_update_halves (wb x o) γw _ _ $$ Hα Hw with ⟨Hα, Hw⟩
    icases Hcl with ⟨-, Hco⟩
    imod Hco $$ %o Hα with HQ
    imod Hmc with -
    imod Hclose $$ [Hw Hrep] with -
    · inext; ileft; iexists (wb x o); iframe Hw Hrep
    imodintro
    iexists x
    iexact HQ

/-! ## The lifecycle phase, as exported (coupling note §3.1)

While no `Save` is durable the WAL's lifecycle state (`WalFresh`, `Abs.lean`) is a ghost variable in halves (`walFresh`);
the first durable `Save` makes it the persistent `walSaved md`, which refutes every `walFresh` (no `Discard` once
saved). One `dghostVar` over `WalPhase`: the halves own it, the birth persists it. (The exported interface's history
resources are the existing `walHistH`/`walSyncedLb`/`walSnapRec`.) -/

/-- The lifecycle's ghost value. -/
inductive WalPhase where
  | fresh (k : WalFresh)
  | saved (md : WalMeta)

instance walPhase_countable : Pos.Countable WalPhase :=
  .ofInjective (fun
      | .fresh .none => Pos.Countable.encode ((0 : Nat), ([] : List w8))
      | .fresh (.unsaved md) => Pos.Countable.encode ((1 : Nat), md)
      | .fresh (.pending md) => Pos.Countable.encode ((3 : Nat), md)
      | .saved md => Pos.Countable.encode ((2 : Nat), md))
    (by
      rintro ((_ | _ | _) | _) ((_ | _ | _) | _) h <;> have h := Pos.encode_inj h <;> simp_all)

/-- A share of the fresh WAL's lifecycle state. -/
def walFresh (γw : GName) (q : Qp) (k : WalFresh) : IProp GF := dghostVar γw (DFrac.own q) (WalPhase.fresh k)

/-- **The WAL is born** (persistent): a `Save` became durable with the metadata `md`. -/
def walSaved (γw : GName) (md : WalMeta) : IProp GF := dghostVar γw DFrac.discard (WalPhase.saved md)

instance walSaved_persistent (γw : GName) (md : WalMeta) : Persistent (walSaved (GF := GF) γw md) := by
  unfold walSaved; infer_instance

instance walFresh_timeless (γw : GName) (q : Qp) (k : WalFresh) : Timeless (walFresh (GF := GF) γw q k) := by
  unfold walFresh; infer_instance

/-- **Born refutes fresh.** -/
theorem walFresh_saved (γw : GName) (q : Qp) (k : WalFresh) (md : WalMeta) :
    walFresh (GF := GF) γw q k ∗ walSaved γw md ⊢ False := by
  iintro ⟨H1, H2⟩
  unfold walFresh walSaved
  icases dghostVar_agree γw _ _ _ _ $$ H1 H2 with %h
  cases h

/-- The halves agree. -/
theorem walFresh_agree (γw : GName) (k1 k2 : WalFresh) :
    walFresh (GF := GF) γw (1 : Qp).half k1 ∗ walFresh γw (1 : Qp).half k2 ⊢ ⌜k1 = k2⌝ := by
  iintro ⟨H1, H2⟩
  unfold walFresh
  icases dghostVar_agree γw _ _ _ _ $$ H1 H2 with %h
  ipureintro
  cases h; rfl

/-- **A lifecycle step** (`Create`: `none → unsaved md`; `Discard`: `unsaved md → none`), with both halves. -/
theorem walFresh_update (γw : GName) (k1 k2 k : WalFresh) :
    walFresh (GF := GF) γw (1 : Qp).half k1 ∗ walFresh γw (1 : Qp).half k2 ==∗
      walFresh γw (1 : Qp).half k ∗ walFresh γw (1 : Qp).half k := by
  iintro ⟨H1, H2⟩
  unfold walFresh
  iapply dghostVar_update_halves (WalPhase.fresh k) γw _ _ $$ H1 H2

/-! ### The generation's birth mark `walBornG`

The member's lifecycle name `γwf` is life-long: its `walSaved γwf md` survives every later generation, so it never says
that *this* generation's store is born, and never carries a per-run fact. The generation's birth mark is a second ghost
name `γbn`, allocated at every boot (`CompRN.γbn`): the not-born arm of the store's lifecycle half holds the exclusive
`walUnbornG γbn`, the born arm the persistent `walBornG γbn`; they exclude each other (`walBornG_unborn`). Only two
points mint `walBornG`: the restart's allocation at an image (`walStoreR_alloc`, `walBornG_alloc`) and the birth
(`walFresh_birth`, which spends `walUnbornG`). -/

/-- **This generation's store is not born yet** (exclusive): the birth spends it. -/
def walUnbornG (γbn : GName) : IProp GF := dghostVar γbn (DFrac.own 1) (0 : Nat)

/-- **This generation's store is born** (persistent): minted at the birth or at a boot from an image. -/
def walBornG (γbn : GName) : IProp GF := dghostVar γbn DFrac.discard (1 : Nat)

instance walBornG_persistent (γbn : GName) : Persistent (walBornG (GF := GF) γbn) := by
  unfold walBornG; infer_instance

instance walBornG_timeless (γbn : GName) : Timeless (walBornG (GF := GF) γbn) := by
  unfold walBornG; infer_instance

instance walUnbornG_timeless (γbn : GName) : Timeless (walUnbornG (GF := GF) γbn) := by
  unfold walUnbornG; infer_instance

/-- **The exclusivity**: born and not born at the same generation's mark are contradictory. -/
theorem walBornG_unborn (γbn : GName) : walBornG (GF := GF) γbn ∗ walUnbornG γbn ⊢ False := by
  unfold walBornG walUnbornG
  iintro ⟨H1, H2⟩
  icases dghostVar_agree γbn _ _ _ _ $$ H1 H2 with %h
  exact absurd h (by decide)

/-- Allocation at a fresh boot: a not-born mark at a new name. -/
theorem walUnbornG_alloc : ⊢ |==> ∃ γbn, walUnbornG (GF := GF) γbn := by
  unfold walUnbornG
  iapply dghostVar_alloc (GF := GF) (0 : Nat)

/-- Allocation at a boot from an image (the store born): a born mark at a new name. -/
theorem walBornG_alloc : ⊢ |==> ∃ γbn, walBornG (GF := GF) γbn := by
  imod dghostVar_alloc (GF := GF) (1 : Nat) with ⟨%γbn, H⟩
  imod dghostVar_persist $$ H with H
  imodintro
  iexists γbn
  unfold walBornG
  iexact H

/-! ### The generation's pending mark `walPendG` ((P), coordinator-approved 2026-12-09)

As `walBornG`, at a second name `γpn` allocated fresh at every boot (`CompRN.γpn`): the persistent `walPendG γpn` says
that in this generation raft's node wrote the first `Save` (the lifecycle moved to `.pending`); until then the
exclusive `walNoPendG γpn` is held. Minted ONLY at that write (`walFresh_pend`, spending `walNoPendG`). It coexists with
`walBornG` (the birth, `walFresh_birth`, keeps it: a persistent fact of the generation). -/

/-- **No first `Save` written yet in this generation** (exclusive): the write spends it. -/
def walNoPendG (γpn : GName) : IProp GF := dghostVar γpn (DFrac.own 1) (0 : Nat)

/-- **The first `Save` was written in this generation** (persistent). -/
def walPendG (γpn : GName) : IProp GF := dghostVar γpn DFrac.discard (1 : Nat)

instance walPendG_persistent (γpn : GName) : Persistent (walPendG (GF := GF) γpn) := by
  unfold walPendG; infer_instance

instance walPendG_timeless (γpn : GName) : Timeless (walPendG (GF := GF) γpn) := by
  unfold walPendG; infer_instance

instance walNoPendG_timeless (γpn : GName) : Timeless (walNoPendG (GF := GF) γpn) := by
  unfold walNoPendG; infer_instance

/-- **The exclusivity**: written and not written at the same generation's pending mark are contradictory. -/
theorem walPendG_noPend (γpn : GName) : walPendG (GF := GF) γpn ∗ walNoPendG γpn ⊢ False := by
  unfold walPendG walNoPendG
  iintro ⟨H1, H2⟩
  icases dghostVar_agree γpn _ _ _ _ $$ H1 H2 with %h
  exact absurd h (by decide)

/-! #### Half of the not-written mark, lent to the data window (W1, coordinator-approved 2026-12-09)

The WAL store's lifecycle half keeps one half of `walNoPendG γpn` at every not-pending phase; the other half is the
store's too, or lent to the data store's removal window (`removeBackendDurably`'s unlink to its return, DataRep's
`.first` arm). Fractions make every half single-holder: the store's arm says `walPendLent` exactly when the window holds
it. While a half is lent, no `walNoPendG γpn` exists (`walNoPendH_noPend`), so the first `Save`'s write
(`walFresh_pend`) cannot fire: the window closes first. -/

/-- **Half of the not-written mark** (`walNoPendG`'s fraction ½). -/
def walNoPendH (γpn : GName) : IProp GF := dghostVar γpn (DFrac.own (1 : Qp).half) (0 : Nat)

/-- **The store's second half is lent to the data store's removal window** (DataRep's `.first` arm, window disjunct,
holds `walNoPendH γpn`). (W1 rev., H7-d11 2026-12-09) The data store's window token `γwt` (`DataG.γwt`), which the data
store's rest arm holds otherwise: exclusive, so a lend from a store already lent is refuted (`token_exclusive`). -/
def walPendLent (γwt : GName) : IProp GF := token γwt

instance walNoPendH_timeless (γpn : GName) : Timeless (walNoPendH (GF := GF) γpn) := by
  unfold walNoPendH; infer_instance

instance walPendLent_timeless (γwt : GName) : Timeless (walPendLent (GF := GF) γwt) := by
  unfold walPendLent; infer_instance

/-- The not-written mark is two halves. -/
theorem walNoPendG_halves (γpn : GName) : walNoPendG (GF := GF) γpn ⊢ walNoPendH γpn ∗ walNoPendH γpn := by
  unfold walNoPendG walNoPendH
  have h := dghostVar_split (GF := GF) γpn (0 : Nat) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)
  rw [DFrac.op_own, Qp.half_add_half] at h
  exact wand_entails h

/-- Two halves are the not-written mark (the window's half back: the first `Save` may be written again). -/
theorem walNoPendH_join (γpn : GName) : walNoPendH (GF := GF) γpn ∗ walNoPendH γpn ⊢ walNoPendG γpn := by
  unfold walNoPendG walNoPendH
  iintro ⟨H1, H2⟩
  icombine H1 H2 as H
  iexact H

/-- **The pending mark refutes a half of the not-written mark** (`walPendG_noPend` at the kept half). -/
theorem walPendG_noPendH (γpn : GName) : walPendG (GF := GF) γpn ∗ walNoPendH γpn ⊢ False := by
  unfold walPendG walNoPendH
  iintro ⟨H1, H2⟩
  icases dghostVar_agree γpn _ _ _ _ $$ H1 H2 with %h
  exact absurd h (by decide)

/-- **No first `Save` while the half is lent** (W1): a half held elsewhere (the data window's) and the whole
not-written mark `walFresh_pend` spends are contradictory, so the write needs the window closed. -/
theorem walNoPendH_noPend (γpn : GName) : walNoPendH (GF := GF) γpn ∗ walNoPendG γpn ⊢ False := by
  unfold walNoPendG walNoPendH
  iintro ⟨H1, H2⟩
  icases dghostVar_valid_2 γpn _ _ _ _ $$ H2 H1 with ⟨%hv, -⟩
  have := DFrac.valid_own_op hv
  have : (1 : Qp).val = 1 := rfl
  grind

/-! #### Half of the not-born mark, the slot's (S0 finding 12, coordinator-E #84 7581368028)

The run's keep slot, at its arms before `newRaftNode` ((iii), raft never started; (iii′), the WAL created), holds one
half of the generation's not-born mark `walUnbornG γbn`; the store's lifecycle half keeps the other, and gets the slot's
back at `newRaftNode` (the slot's write to arm (i)), before raft's first `Save`. So the store holds the whole mark when
the first `Save` is written (`compWalLifeU`'s `.pending` phase) and at the birth (`walFresh_birth` spends it whole).
The slot's half is refuted by the generation's birth mark (`walBornG_unbornH`) and by the whole not-born mark the
store's lifecycle half lends at `.pending` (`walUnbornG_unbornH`): a member whose raft never started has written
nothing (`compSrvBorn.law`). -/

/-- **Half of the not-born mark** (`walUnbornG`'s fraction ½). -/
def walUnbornH (γbn : GName) : IProp GF := dghostVar γbn (DFrac.own (1 : Qp).half) (0 : Nat)

instance walUnbornH_timeless (γbn : GName) : Timeless (walUnbornH (GF := GF) γbn) := by
  unfold walUnbornH; infer_instance

/-- The not-born mark is two halves. -/
theorem walUnbornG_halves (γbn : GName) : walUnbornG (GF := GF) γbn ⊢ walUnbornH γbn ∗ walUnbornH γbn := by
  unfold walUnbornG walUnbornH
  have h := dghostVar_split (GF := GF) γbn (0 : Nat) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)
  rw [DFrac.op_own, Qp.half_add_half] at h
  exact wand_entails h

/-- Two halves are the not-born mark. -/
theorem walUnbornH_join (γbn : GName) : walUnbornH (GF := GF) γbn ∗ walUnbornH γbn ⊢ walUnbornG γbn := by
  unfold walUnbornG walUnbornH
  iintro ⟨H1, H2⟩
  icombine H1 H2 as H
  iexact H

/-- **The birth mark refutes a half of the not-born mark.** -/
theorem walBornG_unbornH (γbn : GName) : walBornG (GF := GF) γbn ∗ walUnbornH γbn ⊢ False := by
  unfold walBornG walUnbornH
  iintro ⟨H1, H2⟩
  icases dghostVar_agree γbn _ _ _ _ $$ H1 H2 with %h
  exact absurd h (by decide)

/-- **The whole not-born mark refutes a further half.** -/
theorem walUnbornG_unbornH (γbn : GName) : walUnbornG (GF := GF) γbn ∗ walUnbornH γbn ⊢ False := by
  unfold walUnbornG walUnbornH
  iintro ⟨H1, H2⟩
  icases dghostVar_valid_2 γbn _ _ _ _ $$ H1 H2 with ⟨%hv, -⟩
  have := DFrac.valid_own_op hv
  have : (1 : Qp).val = 1 := rfl
  grind

/-- Allocation at every boot: a not-written mark at a new name (dropped at a boot from an image, whose store is born:
nothing can mint `walPendG` at that name then). -/
theorem walNoPendG_alloc : ⊢ |==> ∃ γpn, walNoPendG (GF := GF) γpn := by
  unfold walNoPendG
  iapply dghostVar_alloc (GF := GF) (0 : Nat)

/-- **The first `Save`'s write** (the lifecycle to `.pending md`), with both halves; it spends this generation's
not-written mark for its pending mark: the only point that mints `walPendG`. -/
theorem walFresh_pend (γw γpn : GName) (k1 k2 : WalFresh) (md : WalMeta) :
    walFresh (GF := GF) γw (1 : Qp).half k1 ∗ walFresh γw (1 : Qp).half k2 ∗ walNoPendG γpn ==∗
      walFresh γw (1 : Qp).half (.pending md) ∗ walFresh γw (1 : Qp).half (.pending md) ∗ walPendG γpn := by
  iintro ⟨H1, H2, Hn⟩
  imod walFresh_update γw k1 k2 (.pending md) $$ [H1 H2] with ⟨H1, H2⟩
  · iframe H1 H2
  unfold walNoPendG walPendG
  imod dghostVar_update (1 : Nat) γpn _ $$ Hn with Hn
  imod dghostVar_persist $$ Hn with Hn
  imodintro
  iframe H1 H2 Hn

/-- **The birth** (the first durable `Save`), with both halves; it also spends this generation's not-born mark for its
birth mark. -/
theorem walFresh_birth (γw γbn : GName) (k1 k2 : WalFresh) (md : WalMeta) :
    walFresh (GF := GF) γw (1 : Qp).half k1 ∗ walFresh γw (1 : Qp).half k2 ∗ walUnbornG γbn ==∗
      walSaved γw md ∗ walBornG γbn := by
  iintro ⟨H1, H2, Hu⟩
  unfold walFresh walSaved walUnbornG walBornG
  imod dghostVar_update_halves (WalPhase.saved md) γw _ _ $$ H1 H2 with ⟨H1, -⟩
  imod dghostVar_persist $$ H1 with H1
  imod dghostVar_update (1 : Nat) γbn _ $$ Hu with Hu
  imod dghostVar_persist $$ Hu with Hu
  imodintro
  iframe H1 Hu

/-- Allocation: a fresh WAL's lifecycle, both halves. -/
theorem walFresh_alloc (k : WalFresh) :
    ⊢ |==> ∃ γw, walFresh (GF := GF) γw (1 : Qp).half k ∗ walFresh γw (1 : Qp).half k := by
  imod dghostVar_alloc (GF := GF) (WalPhase.fresh k) with ⟨%γw, H⟩
  imodintro
  iexists γw
  unfold walFresh
  iapply dghostVar_split γw (WalPhase.fresh k) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)
  rw [DFrac.op_own, Qp.half_add_half]
  iexact H

end store

/-! ## The masks -/

/-- The WAL store's namespace. -/
def walStoreN : Namespace := nroot.@"robustWalStore"

/-- The store is inside the WAL's client update mask (`WalFs.walAuMask`): disjoint from `osN`, `osShN` and `walN`. -/
theorem walStoreN_sub_walAuMask : (↑walStoreN : CoPset) ⊆ WalFs.walAuMask := by
  have h1 : (↑walStoreN : CoPset) ## ↑Fs.osN := ndot_ne_disjoint nroot (by decide)
  have h2 : (↑walStoreN : CoPset) ## ↑Fs.osShN := ndot_ne_disjoint nroot (by decide)
  have h3 : (↑walStoreN : CoPset) ## ↑WalFs.walN := ndot_ne_disjoint nroot (by decide)
  intro p hp
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h1 p ⟨hp, hn⟩⟩, fun hn => h2 p ⟨hp, hn⟩⟩,
    fun hn => h3 p ⟨hp, hn⟩⟩

/-- The store is disjoint from the WAL row's lend (`walLentN`), which it replaces. -/
theorem walStoreN_disj_walLentN : (↑walStoreN : CoPset) ## ↑walLentN := ndot_ne_disjoint nroot (by decide)

/-- **What the client's update may use inside the store**: `walAuMask` without the store. -/
theorem walStore_clientMask : WalFs.walAuMask \ ↑walStoreN ⊆ WalFs.walAuMask \ ↑walStoreN := fun _ h => h

/-! ## The representation over today's WAL pieces -/

section okFrom
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]

/-- **The crash facts of the prefixes from the synced mark `m` on** (what `walHistH_crash`'s continuation asks of the
prefix a crash keeps, `m ≤ j ≤ |Hs|`): each reads, its commit is within its last index, its commits are monotone, its
indices within raft's room. Only from the mark on: raft's invariant guarantees no more (`CrashReadsHold`; finding B). -/
def walOkFrom (m : Nat) (Hs : WalHist) : Prop :=
  ∀ j, m ≤ j → j ≤ Hs.length → (walRead (Hs.take j)).isSome ∧ walCommitLe (Hs.take j) ∧
    walCommitMono (Hs.take j) ∧ walIdxLe (2 ^ 61 - 1) (Hs.take j)

/-- (#92 d4 M′, thm-A review finding 8, 2026-12-10, ledger "#92 d4 M′: `hB2`'s read-stability") **The prefixes from the
synced mark `m` on read `σ`**: what a crash keeping a prefix `m ≤ j ≤ |Hs|` reads is the store's read `σ` (`walOkFrom`
says each such prefix reads, not what). Between `Open` and `newRaftNode` the WAL's only write is `RecordSnapshotDrop`
(`bootstrap.go:854`, a drop record: the read unchanged, `walRead_restartHist`), so it holds there at `σ = walRead o.Hs`
(`walReadFrom_restart`); at `Create`, from `0` at the empty history (`walReadFrom_nil`). -/
def walReadFrom (m : Nat) (Hs : WalHist) (σ : Option StorContents) : Prop :=
  ∀ j, m ≤ j → j ≤ Hs.length → walRead (Hs.take j) = σ

end okFrom

section rep
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The born WAL's history is lent to its client** (decision (c), coupling note §3.1): the open WAL `h`'s history
`walHistH h Hs true` is not the store's but its client's (raft's durability invariant `rnDurInvK`, which holds it for
the whole run and gives it back at a crash through `rnDurK_crash.law`'s callback, `walRepR_born_crash`). The store keeps
only what is not exclusive: the synced mark `m` it had when it lent the history (`walSyncedLb`, persistent), and the
metadata. This arm is the lent marker: nothing in it says what the history is now. -/
def walLentAt (h : WalH GF) (md : WalMeta) (m : Nat) : IProp GF :=
  letI := h.ext; letI := h.semOk; letI := h.has
  iprop(WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m ∗ ⌜h.md = md ∧ ∃ id cid : w64, md = walMetaEnc id cid⌝)

instance walLentAt_timeless (h : WalH GF) (md : WalMeta) (m : Nat) : Timeless (walLentAt h md m) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walLentAt; infer_instance

/-- (#92 D22 part 3, item 6) **The generation's pre-crash history of the WAL directory holds at most a lone snapshot
record** (persistent): what area D's files carry (`walRepC`'s `[]` arm 2), for `tornLawF.law`'s `walPreH a.dir H0` and
`snapLone H0` premises. A repeated crash of area D carries it (`walFilesK_nil_crash_pre`); a pending birth's crash at the
kept prefix `[]` makes it (`walHistH_preH_crash`). -/
def walPreLone (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ H0, WalFs.walPreH a.dir H0 ∗ ⌜snapLone H0⌝)

instance walPreLone_persistent (a : WalA GF) : Persistent (walPreLone a) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walPreLone; infer_instance

instance walPreLone_timeless (a : WalA GF) : Timeless (walPreLone a) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walPreLone; infer_instance

/-- (#92 D22 part 3, item 6, A1) **The fresh store's fact of the generation's pre-crash history**: the element for the
WAL directory is a lone snapshot at most (`walPreLone`), or no WAL was there at the generation's start
(`walPreNew`, so every element is `[]`). Either way an old generation's start entry for the directory is a lone
snapshot at most (`walPreOk_old`), what a crash of a WAL born this generation needs (`walRepR_born_crash`). -/
def walPreOk (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(walPreLone a ∨ WalFs.walPreNew a.dir)

instance walPreOk_persistent (a : WalA GF) : Persistent (walPreOk a) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walPreOk; infer_instance

instance walPreOk_timeless (a : WalA GF) : Timeless (walPreOk a) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walPreOk; infer_instance

/-- **The WAL's representation over the handle `h`'s pieces.**
- `none`: the directory's fragment at some incarnation and state, holding no WAL or one with nothing saved, named or
  not (`walNoSaveF0I h false`: before `Create`'s success, after `Discard`'s rename);
- `made md [] 0`: a WAL with nothing saved, named, closed (`walNoSaveF0I h true` at `some d`) or open as `h`
  (`walNoSaveF1 h true`), with the metadata `md`; or (walarm, `wal.Create`'s store step, approved by H7 2026-12-09)
  open as `h` with its history lent (`walLentAt h md 0`): from `Create` on, the opened WAL's history `walHistH h [] true`
  is the client's (B3's lent history, raft's durability invariant), as the born arm's below;
  (#92 D22 part 3, item 6, A1 step 5) with the generation's start fact of the WAL directory (`walPreOk`), which a crash
  of the opened WAL at the empty history needs (`compCreatedRow_crash`);
- `made md H m`, `H` non-empty, the abstract history `H` that of a WAL history `Hs` (`H = walReadsOf Hs`, finding B),
  with a server's metadata `md`:
  - open, lent (`walLentAt`, decision (c)): the history is the client's; the store keeps the synced mark `m` and the
    metadata. **While the history is lent, the store's abstract state `w` (the ghost variable `γw`) stays at its value
    when the history was lent** (finding A): nothing updates it during the run, and a crash recomputes the next
    generation's state from the history the client gives back (`walAbsOfHist`, `walRepR_born_crash`), not from `w`;
  - closed (n4b's closed disjunct, 2026-12-09): the files `walFilesK` at an incarnation `i` (named, synced to `|Hs|`,
    nothing purged, the files' facts at `Hs`), at rest (`m = |Hs|`). The lock token and the call permission's half are
    not here: the crash law takes the next generation's (`walRep_crash`). -/
def walRep (h : WalH GF) : WalAbs → IProp GF
  | .none => iprop(∃ (i : Nat) (o : Option WalDur), walNoSaveF0I h false i o)
  | .made md [] m =>
      iprop(⌜m = 0⌝ ∗ walPreOk h.toWalA ∗
        ((∃ (i : Nat) (d : WalDur), walNoSaveF0I h true i (some d) ∗ ⌜d.metadata = md⌝) ∨
        (walNoSaveF1 h true ∗ ⌜h.md = md⌝) ∨ walLentAt h md m))
  | .made md (c :: H) m => letI := h.ext; letI := h.semOk; letI := h.has
      iprop(walLentAt h md m ∨
        (∃ (i : Nat) (σ : StorContents) (id cid : w64) (Hs : WalHist), walFilesK h.toWalA id cid i σ Hs false ∗
          ⌜h.md = md ∧ md = walMetaEnc id cid ∧ m = Hs.length ∧ c :: H = walReadsOf Hs⌝))

instance walCleanI_timeless_r (Wg : WalFs.WalGS GF) [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (dir : GoString) (i : Nat) : Timeless (WalFs.walCleanI (W := Wg) dir i) := by
  unfold WalFs.walCleanI; infer_instance

instance walNoSaveF0I_timeless (h : WalH GF) (blank : Bool) (i : Nat) (o : Option WalDur) :
    Timeless (walNoSaveF0I h blank i o) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walNoSaveF0I; infer_instance

instance walNoSaveF1_timeless (h : WalH GF) (blank : Bool) : Timeless (walNoSaveF1 h blank) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walNoSaveF1; infer_instance

instance walRep_timeless (h : WalH GF) (w : WalAbs) : Timeless (walRep h w) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> unfold walRep <;> infer_instance

end rep

end Robust
end EtcdGrove
end Perennial
