/- Lean-first (no Rocq counterpart).

# The two instances of `srvFilesLent` (R4 item A, 2026-12-05; `notes/etcd-crash-b4r-r4.md`)

`srvFilesLent Nk Wt RowsT RowsP` (`InvCrashImage.lean`) lends a restart's rows to `bootstrap`, one atomic step at a
time. Its opening takes the generation's `notCrashed` and gives the timeless rows `RowsT o` now and the persistent
rows `RowsP o` under a later. This file proves that both carriers meet it:

* `srvFilesLent_of_acc`: any invariant-like accessor (`notCrashed` in and out, `▷ B` out, `▷ B` back) whose body
  lends the rows (`srvLentLens`: the witness and `▷ B` give the rows, the timeless part stripped, and a take-back
  at any later phase) meets `srvFilesLent`.
* **The keep slot** (`srvFilesLent_keep`): `srvKeepInv` through `srvKeepInv_acc`, with the witness the slot's phase
  half beside the rows' phase half (`srvKeepPh γph ½ (phOf o) ∗ ghostVar γp ½ o`), for any arm of the slot that
  lends its rows (`srvArmLends`; `srvArmLends_template` shows the arm shape that does).
* **The graceful instance** (`srvFilesLent_own_alloc`, `srvFilesLent_own_back`): exclusive ownership of the rows
  under a fresh invariant at `Nk`, R4 v2's ghost-variable witness `ghostVar γp ½ o`; the take-back closes the
  invariant on the full variable.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section generic
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **A body that lends the rows**: from the witness `Wt o` and the opened body `▷ B`, the timeless rows `RowsT o`
now and the persistent rows under a later, and a take-back at any later phase `o'` giving the witness `Wt o'` and
the body back (under its later). -/
def srvLentLens {Ph : Type} [LE Ph] (B : IProp GF) (Wt RowsT RowsP : Ph → IProp GF) : Prop :=
  ∀ o : Ph, ⊢ Wt o -∗ ▷ B -∗ ◇ (RowsT o ∗ ▷ □ RowsP o ∗
    ∀ o' : Ph, ⌜o ≤ o'⌝ -∗ RowsT o' -∗ ▷ □ RowsP o' ==∗ Wt o' ∗ ▷ B)

/-- **`srvFilesLent` from an accessor** of a body `B` that lends the rows. -/
theorem srvFilesLent_of_acc {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (B : IProp GF) (Wt RowsT RowsP : Ph → IProp GF)
    (hB : srvLentLens B Wt RowsT RowsP) :
    ⊢ □ (∀ E : CoPset, ⌜(↑Nk : CoPset) ⊆ E⌝ -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        |={E, E \ ↑Nk}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ▷ B ∗
          (▷ B ={E \ ↑Nk, E}=∗ True)) -∗
      srvFilesLent Nk Wt RowsT RowsP := by
  iintro #Hacc
  unfold srvFilesLent
  imodintro
  iintro %E %o %hE Hw Hnc
  imod Hacc $$ %E %hE Hnc with ⟨Hnc, Hb, Hcl⟩
  imod hB o $$ Hw Hb with ⟨HT, HP, Hk⟩
  imodintro
  iframe Hnc HT HP
  iintro %o' %ho HT' HP'
  imod Hk $$ %o' %ho HT' HP' with ⟨Hw', Hb'⟩
  imod Hcl $$ Hb' with -
  imodintro
  iexact Hw'

/-- An invariant's accessor, in `srvFilesLent_of_acc`'s form (the token passed through). -/
theorem inv_lentAcc (N : Namespace) (B : IProp GF) :
    ⊢ inv N B -∗ □ (∀ E : CoPset, ⌜(↑N : CoPset) ⊆ E⌝ -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        |={E, E \ ↑N}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ▷ B ∗
          (▷ B ={E \ ↑N, E}=∗ True)) := by
  iintro #Hinv
  imodintro
  iintro %E %hE Hnc
  imod inv_acc hE $$ Hinv with ⟨Hb, Hcl⟩
  imodintro
  iframe Hnc Hb Hcl

/-! ## The graceful instance: exclusive ownership under a fresh invariant -/

/-- The fresh invariant's body: the rows at the phase `o` beside the invariant's half of the phase, or (once taken
back) the full phase variable. -/
def srvFilesOwnBody {Ph : Type} [Pos.Countable Ph] (γp : GName) (RowsT RowsP : Ph → IProp GF) : IProp GF :=
  iprop(∃ o : Ph, (ghostVar γp (1 : Qp).half o ∗ RowsT o ∗ □ RowsP o) ∨ ghostVar γp 1 o)

/-- The invariant's rows, opened with code's half of the phase (`o` its value; the taken-back side refuted). -/
theorem srvFilesOwnBody_open {Ph : Type} [Pos.Countable Ph] (γp : GName) (RowsT RowsP : Ph → IProp GF) (o : Ph) :
    ⊢ ghostVar γp (1 : Qp).half o -∗ ▷ srvFilesOwnBody γp RowsT RowsP -∗
      ▷ (ghostVar γp (1 : Qp).half o ∗ ghostVar γp (1 : Qp).half o ∗ RowsT o ∗ □ RowsP o) := by
  iintro Hg Hb
  inext
  unfold srvFilesOwnBody
  icases Hb with ⟨%o2, (⟨Hg2, HT, #HP⟩ | Hf)⟩
  · icombine Hg Hg2 gives %hh; have ho := hh.2
    subst ho
    iframe Hg Hg2 HT HP
  · icombine Hg Hf gives %hh; have h1 := hh.1
    exfalso
    have h2 := ((1 : Qp).half).2
    rw [Qp.le_iff, Qp.val_add, Qp.val_one] at h1
    grind

theorem srvFilesOwn_lens {Ph : Type} [LE Ph] [Std.IsPreorder Ph] [Pos.Countable Ph] (γp : GName) (RowsT RowsP : Ph → IProp GF)
    [hT : ∀ o, Timeless (RowsT o)] :
    srvLentLens (srvFilesOwnBody γp RowsT RowsP) (fun o => ghostVar γp (1 : Qp).half o) RowsT RowsP := by
  unfold srvLentLens
  intro o
  iintro Hg Hb
  ihave Hx := srvFilesOwnBody_open γp RowsT RowsP o $$ Hg Hb
  icases Hx with ⟨>Hg, >Hg2, >HT, HP⟩
  imodintro
  iframe HT HP
  iintro %o' %_ HT' HP'
  imod ghostVar_update_halves o' γp o o $$ Hg Hg2 with ⟨Hg, Hg2⟩
  imodintro
  iframe Hg
  inext
  unfold srvFilesOwnBody
  iexists o'
  ileft
  iframe Hg2 HT' HP'

/-- **The graceful instance, allocated**: the rows at phase `o` put in a fresh invariant at `Nk`, which lends them
(`srvFilesLent`) to the holder of the phase half `ghostVar γp ½ o`. -/
theorem srvFilesLent_own_alloc {Ph : Type} [LE Ph] [Std.IsPreorder Ph] [Pos.Countable Ph] (Nk : Namespace) (E : CoPset)
    (RowsT RowsP : Ph → IProp GF) [hT : ∀ o, Timeless (RowsT o)] (o : Ph) :
    ⊢ RowsT o -∗ □ RowsP o ={E}=∗ ∃ γp : GName, ghostVar γp (1 : Qp).half o ∗
      srvFilesLent Nk (fun o => ghostVar γp (1 : Qp).half o) RowsT RowsP ∗
      inv Nk (srvFilesOwnBody γp RowsT RowsP) := by
  iintro HT #HP
  imod ghostVar_alloc (GF := GF) o with ⟨%γp, Hg⟩
  icases (ghostVar_split_half (GF := GF) γp 1 o).1 $$ Hg with ⟨Hg1, Hg2⟩
  imod inv_alloc Nk E (srvFilesOwnBody γp RowsT RowsP) $$ [Hg2 HT] with #Hinv
  · inext
    unfold srvFilesOwnBody
    iexists o
    ileft
    iframe Hg2 HT HP
  imodintro
  iexists γp
  iframe Hg1 Hinv
  iapply srvFilesLent_of_acc Nk (srvFilesOwnBody γp RowsT RowsP) _ RowsT RowsP (srvFilesOwn_lens γp RowsT RowsP)
  iapply inv_lentAcc $$ Hinv

/-- **The graceful instance, taken back**: with code's phase half at `o`, the rows of phase `o` (the persistent
part under a later), the invariant closed on the full phase variable (no opening after). -/
theorem srvFilesLent_own_back {Ph : Type} [Pos.Countable Ph] (Nk : Namespace) (E : CoPset) (hE : (↑Nk : CoPset) ⊆ E)
    (γp : GName) (RowsT RowsP : Ph → IProp GF) [hT : ∀ o, Timeless (RowsT o)] (o : Ph) :
    ⊢ inv Nk (srvFilesOwnBody γp RowsT RowsP) -∗ ghostVar γp (1 : Qp).half o ={E}=∗ RowsT o ∗ ▷ □ RowsP o := by
  iintro #Hinv Hg
  imod inv_acc hE $$ Hinv with ⟨Hb, Hcl⟩
  ihave Hx := srvFilesOwnBody_open γp RowsT RowsP o $$ Hg Hb
  icases Hx with ⟨>Hg, >Hg2, >HT, HP⟩
  ihave Hf := (ghostVar_split_half (GF := GF) γp 1 o).2 $$ [Hg Hg2]
  · iframe Hg Hg2
  imod Hcl $$ [Hf] with -
  · inext
    unfold srvFilesOwnBody
    iexists o
    iright
    iexact Hf
  imodintro
  iframe HT HP

end generic

/-! ## The keep slot -/

section keep
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A slot arm that lends its rows** (what `srvKeepAt`'s `.restart false _` arm must meet for the slot to be a
`srvFilesLent`): at the slot phase `phOf o`, with code's half of the rows' phase `ghostVar γp ½ o`, the arm holds the
other half (at `o`: they agree), the rows of phase `o`, and a rest that takes back the rows of any later phase `o'`
at the slot phase `phOf o'`. -/
def srvArmLends {Ph : Type} [LE Ph] [Pos.Countable Ph] (Arm : SrvKeepPh → IProp GF) (phOf : Ph → SrvKeepPh)
    (γp : GName) (RowsT RowsP : Ph → IProp GF) : Prop :=
  ∀ o : Ph, ghostVar γp (1 : Qp).half o ∗ Arm (phOf o) ⊢
    ghostVar γp (1 : Qp).half o ∗ ghostVar γp (1 : Qp).half o ∗ RowsT o ∗ □ RowsP o ∗
      ∀ o' : Ph, ⌜o ≤ o'⌝ -∗ ghostVar γp (1 : Qp).half o' -∗ RowsT o' -∗ □ RowsP o' -∗ Arm (phOf o')

/-- **The arm shape that lends** (non-vacuity of `srvArmLends`): at each slot phase, the rows at some phase `o` that
`phOf` maps to it, with the rows' phase half, beside a rest `Rest` common to the phases. -/
theorem srvArmLends_template {Ph : Type} [LE Ph] [Pos.Countable Ph] (phOf : Ph → SrvKeepPh) (γp : GName)
    (RowsT RowsP : Ph → IProp GF) (Rest : IProp GF) :
    srvArmLends (fun ph => iprop(∃ o : Ph, ⌜phOf o = ph⌝ ∗ ghostVar γp (1 : Qp).half o ∗ RowsT o ∗ □ RowsP o ∗
        Rest)) phOf γp RowsT RowsP := by
  intro o
  iintro ⟨Hg, %o2, %_, Hg2, HT, #HP, HR⟩
  icombine Hg Hg2 gives %hh; have ho := hh.2
  subst ho
  iframe Hg Hg2 HT HP
  iintro %o' %_ Hg' HT' #HP'
  iexists o'
  isplitr
  · ipureintro; rfl
  iframe Hg' HT' HP' HR

/-- **The keep slot lends the rows** (R4 item A): `srvKeepInv` meets `srvFilesLent srvKeepN`, the witness the slot's
phase half at `phOf o` beside the rows' phase half at `o`, for any arm of the slot that lends its rows. The opening
is `srvKeepInv_acc` (`notCrashed` refutes the crashed side); the slot's phase and the rows' phase move together at
the take-back. -/
theorem srvFilesLent_keep {Ph : Type} [LE Ph] [Std.IsPreorder Ph] [Pos.Countable Ph] (γ : SrvRaft) (id : w64) (dd : GoString)
    (γd : GName) (Sr : RaftState) (Kb Kbc : SrvKN GF → IProp GF) (kr : SrvKeepKey GF) (γph γt : GName)
    (L : GooseLocalGS GF) (phOf : Ph → SrvKeepPh) (γp : GName) (RowsT RowsP : Ph → IProp GF)
    [hT : ∀ o, Timeless (RowsT o)]
    (harm : srvArmLends
      (srvKeepAt (hG := ⟨G, { L with goose_go_local_context := lctx }⟩) γ id dd γd Sr Kb Kbc kr) phOf γp
      RowsT RowsP) :
    ⊢ srvKeepInv (lctx := lctx) γ id dd γd Sr Kb Kbc kr γph γt L -∗
      srvFilesLent (hG := ⟨G, { L with goose_go_local_context := lctx }⟩) srvKeepN
        (fun o => iprop(srvKeepPh (hG := ⟨G, { L with goose_go_local_context := lctx }⟩) γph (1 : Qp).half (phOf o) ∗
          ghostVar γp (1 : Qp).half o)) RowsT RowsP := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩
  have hlens : srvLentLens (srvKeepBody (lctx := lctx) γ id dd γd Sr Kb Kbc kr γph L)
      (fun o => iprop(srvKeepPh γph (1 : Qp).half (phOf o) ∗ ghostVar γp (1 : Qp).half o)) RowsT RowsP := by
    unfold srvLentLens
    intro o
    unfold srvKeepPh
    iintro ⟨Hk, Hg⟩ Hb
    ihave Hx : (▷ (£ 2 ∗ ghostVar γph (1 : Qp).half (phOf o) ∗ ghostVar γph (1 : Qp).half (phOf o) ∗
        ghostVar γp (1 : Qp).half o ∗ ghostVar γp (1 : Qp).half o ∗ RowsT o ∗ □ RowsP o ∗
        ∀ o' : Ph, ⌜o ≤ o'⌝ -∗ ghostVar γp (1 : Qp).half o' -∗ RowsT o' -∗ □ RowsP o' -∗
          srvKeepAt γ id dd γd Sr Kb Kbc kr (phOf o'))) $$ [Hk Hg Hb]
    · inext
      unfold srvKeepBody srvKeepPh
      icases Hb with ⟨Hlc, %ph, Hk2, Harm⟩
      icombine Hk Hk2 gives %hh; have hph := hh.2
      subst hph
      ihave ⟨Hg, Hg2, HT, #HP, HK⟩ := harm o $$ [Hg Harm]
      · iframe Hg Harm
      iframe Hlc Hk Hk2 Hg Hg2 HT HP HK
    icases Hx with ⟨Hlc, >Hk, >Hk2, >Hg, >Hg2, >HT, HP, HK⟩
    imodintro
    iframe HT HP
    iintro %o' %ho HT' HP'
    imod ghostVar_update_halves (phOf o') γph (phOf o) (phOf o) $$ Hk Hk2 with ⟨Hk, Hk2⟩
    imod ghostVar_update_halves o' γp o o $$ Hg Hg2 with ⟨Hg, Hg2⟩
    imodintro
    dsimp only
    iframe Hk Hg
    inext
    unfold srvKeepBody srvKeepPh
    iframe Hlc
    iexists (phOf o')
    iframe Hk2
    iapply HK $$ %o' %ho Hg2 HT' HP'
  iintro #Hinv
  iapply srvFilesLent_of_acc srvKeepN (srvKeepBody (lctx := lctx) γ id dd γd Sr Kb Kbc kr γph L) _ RowsT RowsP hlens
  imodintro
  iintro %E %hE Hnc
  iapply srvKeepInv_acc (lctx := lctx) γ id dd γd Sr Kb Kbc kr γph γt L E hE $$ Hinv Hnc

end keep

/-! ## The proposed phase type `RowPh` (R4 v2 §3 with the review's changes; for etcd-grove-03's OK)

The WAL row's phase carries the drop record (`files dropped`: `RecordSnapshotDrop` committed, review (1)); the backend
row's phases are `.kept`'s `settled → open0` and `.recover`'s whole chain `open0 → stopped → renamed j → settledS j →
open1 j`, ordered by rank, the snapshot index agreeing between indexed phases. `srvFilesLent` needs only a preorder
(`Std.IsPreorder`) and, for the ghost-variable witness, `Pos.Countable`: both proved here, so a later constructor list
changes only these instances. -/

/-- The WAL row's phase: the files (`dropped`: after `RecordSnapshotDrop`'s commit), or the open WAL's handle. -/
inductive WalPh | files (dropped : Bool) | handle

/-- The backend row's phase (`.kept`: `settled`, `open0`; `.recover`: all). -/
inductive BkPh | settled | open0 | stopped | renamed (j : w64) | settledS (j : w64) | open1 (j : w64)

/-- Both rows' phases. -/
structure RowPh where
  w : WalPh
  b : BkPh

def WalPh.rank : WalPh → Nat
  | .files false => 0 | .files true => 1 | .handle => 2

def BkPh.rank : BkPh → Nat
  | .settled => 0 | .open0 => 1 | .stopped => 2 | .renamed _ => 3 | .settledS _ => 4 | .open1 _ => 5

def BkPh.idx : BkPh → Option w64
  | .renamed j | .settledS j | .open1 j => some j | _ => none

instance : LE WalPh := ⟨fun p q => p.rank ≤ q.rank⟩
instance : LE BkPh := ⟨fun p q => p.rank ≤ q.rank ∧ ∀ j j', p.idx = some j → q.idx = some j' → j = j'⟩
instance : LE RowPh := ⟨fun o o' => o.w ≤ o'.w ∧ o.b ≤ o'.b⟩

theorem BkPh.idx_of_rank (p : BkPh) (h : 3 ≤ p.rank) : ∃ j, p.idx = some j := by
  cases p <;> simp_all [BkPh.rank, BkPh.idx]

theorem BkPh.rank_of_idx (p : BkPh) (j : w64) (h : p.idx = some j) : 3 ≤ p.rank := by
  cases p <;> simp_all [BkPh.rank, BkPh.idx]

instance : Std.IsPreorder WalPh where
  le_refl p := Nat.le_refl p.rank
  le_trans _ _ _ h1 h2 := Nat.le_trans h1 h2

instance : Std.IsPreorder BkPh where
  le_refl p := ⟨Nat.le_refl _, fun j j' h h' => by rw [h] at h'; exact Option.some.inj h'⟩
  le_trans p q r := by
    rintro ⟨h1, h1'⟩ ⟨h2, h2'⟩
    refine ⟨Nat.le_trans h1 h2, fun j j' hp hr => ?_⟩
    obtain ⟨k, hk⟩ := q.idx_of_rank (Nat.le_trans (p.rank_of_idx j hp) h1)
    exact (h1' j k hp hk).trans (h2' k j' hk hr)

instance : Std.IsPreorder RowPh where
  le_refl o := ⟨Std.IsPreorder.le_refl o.w, Std.IsPreorder.le_refl o.b⟩
  le_trans _ _ _ h1 h2 := ⟨Std.IsPreorder.le_trans _ _ _ h1.1 h2.1, Std.IsPreorder.le_trans _ _ _ h1.2 h2.2⟩

/-- The rows' encoding, for the ghost-variable witness. -/
def RowPh.enc (o : RowPh) : Nat × Nat × w64 :=
  (o.w.rank, o.b.rank, (o.b.idx).getD (W64 0))

theorem RowPh.enc_inj : Function.Injective RowPh.enc := by
  rintro ⟨w, b⟩ ⟨w', b'⟩ h
  rcases w with ⟨_ | _⟩ | _ <;> rcases w' with ⟨_ | _⟩ | _ <;>
    cases b <;> cases b' <;> simp_all [RowPh.enc, WalPh.rank, BkPh.rank, BkPh.idx]

instance RowPh.countable : Pos.Countable RowPh :=
  .ofInjective (fun o => Pos.Countable.encode o.enc) (fun _ _ h => RowPh.enc_inj (Pos.encode_inj h))

/-- Both cases start with the WAL's files undropped and the backend file settled. -/
def RowPh.init : RowPh := ⟨.files false, .settled⟩

end EtcdGrove
end Perennial
