/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4's WAL restart; branch `robust-m4-wal/2026-12-09`, not for landing).** The WAL store during
a restart: from the closed saved WAL a crash leaves (the disjunct n4b adds to `walRep`'s non-empty arm, locally
`walClosedC`) to the open handle (`walRep h`), through `wal.Open`, `ReadAll`, `Repair` and `RecordSnapshotDrop`.

- `walRepR a γk γhw γnm`: the restart's representation. Closed (`walClosedK`, at the incarnation `iw` and history `Hs`
  pinned by `γk`, `dr` whether the drop record is written; the lock token and the half call permission are code's,
  `walFilesH`), or open (`walRep h` at the handle `h` chosen by the one-shot `γhw`). Timeless.
- `walStoreR_alloc`: a store over it from the closed state.
- `walStoreR_lent`: the store gives B4-R's lens `srvFilesLent walStoreN (walRW …) (walClosedRows a) (fun _ => True)`
  over the phase `WalRPh` (the abstract state with the pins), so B4-R's lent forms apply; `walStoreR_lentQ` the same at
  the witness `walRWQ` (code's witness with the run's keep slot's quarter `walHdlQ` of the handle's one-shot, S0
  reshape R3), the restart boot's lens.
- `walClosedRows_unl`, `walClosedRows_drop`: the lenses (`walRowUnl`, `walRowDrop`).
- The drop moves the abstract state by `walAbsDrop Hs` (one op appended, its contents the last ones, when the read left
  a drop pending; `m` unchanged: the drop record is not synced in the store).
- `walStoreR_handle`: the closed→open step (`bootstrap.walHandleStepK.law`), after which the store is
  `walStore walStoreN γw (walRep h) tok` (`inv_iff`, the one-shot refuting the closed arm). (S0 reshape R3) The
  one-shot `γhw` is split three ways: code's half (`walRW`), the store's quarter (closed and fresh arms) and the run's
  keep slot's quarter (out of the allocations); the shot takes all three (`walHdl_shootQ`).

Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalStoreCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalOpenLent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalDropLent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CrashCoreLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashPure
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Exist
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.NamedRaise
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecsCrash
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs go_etcd_io.raft.v3

/-! ## Pure: the drop record on the abstract state -/

section pure
variable [GooseExts]

/-- **The drop record's abstract step**: when the read leaves a drop pending (`walNeedsDrop Hs`), one op appended
whose contents are the last ones (`walRead_restartHist`); the mark unchanged (not synced in the store). -/
def walAbsDrop (Hs : WalHist) : WalAbs → WalAbs
  | .made md H m => .made md (if walNeedsDrop Hs then H ++ H.getLast?.toList else H) m
  | .none => .none

theorem walRestartHist_length_ge (Hs : WalHist) : Hs.length ≤ (walRestartHist Hs).length := by
  unfold walRestartHist; split <;> simp

theorem walRestartHist_take (Hs : WalHist) : (walRestartHist Hs).take Hs.length = Hs := by
  unfold walRestartHist; split <;> simp

theorem walRestartHist_length_le (Hs : WalHist) : (walRestartHist Hs).length ≤ Hs.length + 1 := by
  unfold walRestartHist; split <;> simp

end pure

section pureR
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]

/-- **The drop record's abstract history** (finding B's form): when a drop is pending, one entry appended, the last
one's contents (`walRead_restartHist`). -/
theorem walReadsOf_restartHist {Hs : WalHist} {σ : StorContents} (hne : Hs ≠ []) (hσ : walRead Hs = some σ) :
    walReadsOf (walRestartHist Hs) =
      if walNeedsDrop Hs then walReadsOf Hs ++ (walReadsOf Hs).getLast?.toList else walReadsOf Hs := by
  cases hd : walNeedsDrop Hs
  · simp only [walRestartHist, hd, Bool.false_eq_true, ↓reduceIte]
  simp only [↓reduceIte]
  have hpos : 0 < Hs.length := List.length_pos_iff.mpr hne
  have hlast : (walReadsOf Hs).getLast? = some σ := by
    rw [List.getLast?_eq_getElem?, walReadsOf_length, walReadsOf_getElem?,
      ite_eq_left_of_eq_true _ _ (eq_true (by omega)), Nat.sub_add_cancel hpos, List.take_of_length_le (Nat.le_refl _),
      hσ]
    rfl
  rw [hlast]
  have e : walRestartHist Hs = Hs ++ [WalOpG.drop (walLastHS Hs)] := by simp [walRestartHist, hd]
  have hR := walRead_restartHist Hs
  rw [e] at hR ⊢
  apply List.ext_getElem?
  intro i
  rw [walReadsOf_getElem?, List.length_append, List.length_singleton]
  rcases Nat.lt_or_ge i Hs.length with hi | hi
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
      List.getElem?_append_left (by rw [walReadsOf_length]; exact hi), walReadsOf_getElem?,
      ite_eq_left_of_eq_true _ _ (eq_true hi), List.take_append_of_le_length (by omega)]
  · rw [List.getElem?_append_right (by rw [walReadsOf_length]; exact hi), walReadsOf_length]
    rcases Nat.lt_or_ge i (Hs.length + 1) with hi' | hi'
    · have hii : i = Hs.length := by omega
      subst hii
      rw [ite_eq_left_of_eq_true _ _ (eq_true hi'), Nat.sub_self, List.take_of_length_le (by simp), hR, hσ]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), List.getElem?_eq_none (by simp; omega)]

/-- **The crash facts after the drop record**, from the files' facts at the dropped history: the prefixes from the
read history's length on are the read history and the dropped one. -/
theorem walOkFrom_restartHist {Hs : WalHist}
    (hr : (walRead (walRestartHist Hs)).isSome) (hcl : walCommitLe (walRestartHist Hs))
    (hmo : walCommitMono (walRestartHist Hs)) (hix : walIdxLe (2 ^ 61 - 1) (walRestartHist Hs)) :
    walOkFrom Hs.length (walRestartHist Hs) := by
  intro j h1 h2
  rcases Nat.lt_or_ge j (walRestartHist Hs).length with hj | hj
  · have hjj : j = Hs.length := by have := walRestartHist_length_le Hs; omega
    subst hjj
    have hmo' := walCommitMono_take hmo Hs.length
    rw [walRestartHist_take] at hmo' ⊢
    rw [walRead_restartHist] at hr
    exact ⟨hr, (walCommitLe_restartHist Hs).1 hcl, hmo', walIdxLe_restartHist.1 hix⟩
  · rw [List.take_of_length_le hj]
    exact ⟨hr, hcl, hmo, hix⟩

/-- (#92 d4 M′, finding 8) **The restart's open reads what the files read, at every prefix a crash may keep**: the opened
history (`walRestartHist Hs` after `RecordSnapshotDrop`, `Hs` before it) from the read history's length on reads
`walRead Hs` (the drop record leaves the read unchanged). -/
theorem walReadFrom_restart (Hs : WalHist) (dr : Bool) :
    walReadFrom Hs.length (if dr then walRestartHist Hs else Hs) (walRead Hs) := by
  intro j h1 h2
  cases dr
  · simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    rw [List.take_of_length_le (by omega)]
  · simp only [↓reduceIte] at h2 ⊢
    rcases Nat.lt_or_ge j (walRestartHist Hs).length with hj | hj
    · have hjj : j = Hs.length := by have := walRestartHist_length_le Hs; omega
      subst hjj
      rw [walRestartHist_take]
    · rw [List.take_of_length_le hj, walRead_restartHist]

end pureR

/-! ## The handle's one-shot, in halves -/

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The handle's key type (`walHKey`). -/
abbrev WalHKeyT := Loc × (GName × GName × Nat) × List w8 × GName

/-- **The restart's handle not chosen yet**, a half (code's; the store's arms and the run's keep slot hold a quarter
each, `walHdlQ`: S0 reshape R3). -/
def walHdlP (γ : GName) : IProp GF := dghostVar γ (DFrac.own (1 : Qp).half) (none : Option WalHKeyT)

/-- **The restart's handle is `h`** (persistent). -/
def walHdlS (γ : GName) (h : WalH GF) : IProp GF := dghostVar γ DFrac.discard (some (walHKey h))

instance walHdlS_persistent (γ : GName) (h : WalH GF) : Persistent (walHdlS (GF := GF) γ h) := by
  unfold walHdlS; infer_instance

instance walHdlP_timeless (γ : GName) : Timeless (walHdlP (GF := GF) γ) := by
  unfold walHdlP; infer_instance

instance walHdlS_timeless (γ : GName) (h : WalH GF) : Timeless (walHdlS (GF := GF) γ h) := by
  unfold walHdlS; infer_instance

/-- (S0 reshape R3, finding 3, coordinator-E #84 7581368028) **A quarter of the unchosen handle**: the store's arms
(closed, fresh) and the run's keep slot's arms before the WAL is opened each hold one; code keeps its half
(`walHdlP`). The shot takes all three (`walHdl_shootQ`). -/
def walHdlQ (γ : GName) : IProp GF :=
  dghostVar γ (DFrac.own ((1 : Qp).half).half) (none : Option WalHKeyT)

instance walHdlQ_timeless (γ : GName) : Timeless (walHdlQ (GF := GF) γ) := by
  unfold walHdlQ; infer_instance

/-- **A quarter refutes the shot.** -/
theorem walHdl_QS (γ : GName) (h : WalH GF) : walHdlQ (GF := GF) γ ∗ walHdlS γ h ⊢ False := by
  iintro ⟨H1, H2⟩
  unfold walHdlQ walHdlS
  icases dghostVar_agree γ _ _ _ _ $$ H1 H2 with %e
  cases e

/-- A half as two quarters (`walHdl_allocQ`: the store's and the slot's). -/
theorem walHdlP_quarters (γ : GName) : walHdlP (GF := GF) γ ⊢ walHdlQ γ ∗ walHdlQ γ := by
  unfold walHdlP walHdlQ
  have h := dghostVar_split (GF := GF) γ (none : Option WalHKeyT) (DFrac.own ((1 : Qp).half).half)
    (DFrac.own ((1 : Qp).half).half)
  rw [DFrac.op_own, Qp.half_add_half] at h
  exact wand_entails h

/-- Two quarters are a half. -/
theorem walHdlQ_join (γ : GName) : walHdlQ (GF := GF) γ ∗ walHdlQ γ ⊢ walHdlP γ := by
  unfold walHdlP walHdlQ
  iintro ⟨H1, H2⟩
  icombine H1 H2 as H
  iexact H

theorem walHdl_alloc : ⊢ |==> ∃ γ, walHdlP (GF := GF) γ ∗ walHdlP γ := by
  imod dghostVar_alloc (GF := GF) (none : Option WalHKeyT) with ⟨%γ, H⟩
  imodintro
  iexists γ
  unfold walHdlP
  iapply dghostVar_split γ (none : Option WalHKeyT) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)
  rw [DFrac.op_own, Qp.half_add_half]
  iexact H

theorem walHdl_shoot (γ : GName) (h : WalH GF) : walHdlP (GF := GF) γ ∗ walHdlP γ ==∗ walHdlS γ h := by
  iintro ⟨H1, H2⟩
  unfold walHdlP walHdlS
  imod dghostVar_update_halves (some (walHKey h)) γ _ _ $$ H1 H2 with ⟨H1, -⟩
  iapply dghostVar_persist $$ H1

/-- (S0 reshape R3) **The allocation in three**: code's half, the store's quarter and the run's keep slot's quarter. -/
theorem walHdl_allocQ : ⊢ |==> ∃ γ, walHdlP (GF := GF) γ ∗ walHdlQ γ ∗ walHdlQ γ := by
  imod walHdl_alloc (GF := GF) with ⟨%γ, H1, H2⟩
  imodintro
  iexists γ
  iframe H1
  iapply walHdlP_quarters $$ H2

/-- (S0 reshape R3) **The shot**: code's half, the store's quarter and the run's keep slot's quarter. -/
theorem walHdl_shootQ (γ : GName) (h : WalH GF) :
    walHdlP (GF := GF) γ ∗ walHdlQ γ ∗ walHdlQ γ ==∗ walHdlS γ h := by
  iintro ⟨H1, H2, H3⟩
  ihave H2 := walHdlQ_join γ $$ [H2 H3]
  · iframe H2 H3
  iapply walHdl_shoot γ h $$ [H1 H2]
  iframe H1 H2

theorem walHdl_PS (γ : GName) (h : WalH GF) : walHdlP (GF := GF) γ ∗ walHdlS γ h ⊢ False := by
  iintro ⟨H1, H2⟩
  unfold walHdlP walHdlS
  icases dghostVar_agree γ _ _ _ _ $$ H1 H2 with %e
  cases e

theorem walHdl_SS (γ : GName) (h h' : WalH GF) (ha : h.toWalA = h'.toWalA) :
    walHdlS (GF := GF) γ h ∗ walHdlS γ h' ⊢ ⌜h = h'⌝ := by
  iintro ⟨H1, H2⟩
  unfold walHdlS
  icases dghostVar_agree γ _ _ _ _ $$ H1 H2 with %e
  ipureintro
  exact walH_eq_of_key ha (Option.some.inj e)

/-- (4(b), H1, coordinator-E #84 7594968835) **The current handle is `h`**: the first one-shot at `h` and the second
unshot (the slot's or the store's quarter), or the second at `h` (catch-up's reopen, `bootstrap.go:812-817`, after the
first at some `h0`). -/
def walHdlCur (γhw γhw2 : GName) (h : WalH GF) : IProp GF :=
  iprop((walHdlS γhw h ∗ walHdlQ γhw2) ∨ (∃ h0 : WalH GF, walHdlS γhw h0 ∗ walHdlS γhw2 h))

instance walHdlCur_timeless (γhw γhw2 : GName) (h : WalH GF) : Timeless (walHdlCur (GF := GF) γhw γhw2 h) := by
  unfold walHdlCur; infer_instance

/-- The first one-shot's handle, with the second unshot, is the current one. -/
theorem walHdlCur_first (γhw γhw2 : GName) (h : WalH GF) :
    walHdlS (GF := GF) γhw h ∗ walHdlQ γhw2 ⊢ walHdlCur γhw γhw2 h := by
  iintro H; unfold walHdlCur; ileft; iexact H

/-- Code's half of the first one-shot refutes a current handle (the first one-shot is shot in both arms). -/
theorem walHdlCur_P (γhw γhw2 : GName) (h : WalH GF) :
    walHdlP (GF := GF) γhw ∗ walHdlCur γhw γhw2 h ⊢ False := by
  unfold walHdlCur
  iintro ⟨Hp, (⟨#HS, -⟩ | ⟨%h0, #HS, -⟩)⟩
  · iapply walHdl_PS $$ [Hp HS]; iframe Hp HS
  · iapply walHdl_PS $$ [Hp HS]; iframe Hp HS

/-- A quarter of the first one-shot refutes a current handle. -/
theorem walHdlCur_Q (γhw γhw2 : GName) (h : WalH GF) :
    walHdlQ (GF := GF) γhw ∗ walHdlCur γhw γhw2 h ⊢ False := by
  unfold walHdlCur
  iintro ⟨Hp, (⟨#HS, -⟩ | ⟨%h0, #HS, -⟩)⟩
  · iapply walHdl_QS $$ [Hp HS]; iframe Hp HS
  · iapply walHdl_QS $$ [Hp HS]; iframe Hp HS

/-- **Two current handles of one area agree**, given each side holds its own quarter or shot (the store's and the
slot's: both first, or both second, never mixed, since a quarter of the second refutes its shot). -/
theorem walHdlCur_SS (γhw γhw2 : GName) (h h' : WalH GF) (ha : h.toWalA = h'.toWalA) :
    walHdlCur (GF := GF) γhw γhw2 h ∗ walHdlCur γhw γhw2 h' ⊢ ⌜h = h'⌝ := by
  unfold walHdlCur
  iintro ⟨(⟨#H1, Hq1⟩ | ⟨%h0, #H0, #H1⟩), (⟨#H2, Hq2⟩ | ⟨%h0', #H0', #H2⟩)⟩
  · iapply walHdl_SS γhw h h' ha $$ [H1 H2]; iframe H1 H2
  · iexfalso; iapply walHdl_QS $$ [Hq1 H2]; iframe Hq1 H2
  · iexfalso; iapply walHdl_QS $$ [Hq2 H1]; iframe Hq2 H1
  · iapply walHdl_SS γhw2 h h' ha $$ [H1 H2]; iframe H1 H2

/-- **The current handle is unique** (two current handles of one area agree). -/
theorem walHdlCur_agree (γhw γhw2 : GName) (h h' : WalH GF) (ha : h.toWalA = h'.toWalA) :
    walHdlCur (GF := GF) γhw γhw2 h ∗ walHdlS γhw2 h' ⊢ ⌜h = h'⌝ ∨ walHdlQ γhw2 ∗ walHdlS γhw2 h' := by
  unfold walHdlCur
  iintro ⟨(⟨-, Hq⟩ | ⟨%h0, -, #H2⟩), #H2'⟩
  · iright; iframe Hq H2'
  · ileft; iapply walHdl_SS γhw2 h h' ha $$ [H2 H2']; iframe H2 H2'

/-! The store's named mark `γnm` (#92 H7-gnm, 2026-12-09, fix (A); ledger "#92 H7-gnm"): a per-generation name,
unminted (`walNoNamedG`, the store's, whole) until `walBootF` mints it on a durably named blank WAL (`walNamedMark`,
persistent). Minted, the store's probe raises the WAL's view to named, so `Exist`'s `false` pins only unminted stores;
the checked pins `Exist` makes (`ic.2 = 0`) hold `walNoNamedG`, which a mark refutes (`walCheckedF_noMark`). -/

/-- **The store's named mark, not minted** (the store's fresh arm's, whole). -/
def walNoNamedG (γ : GName) : IProp GF := dghostVar γ (DFrac.own 1) (0 : Nat)

/-- **The store's named mark, minted at the incarnation `i`** (persistent). -/
def walNamedMark (γ : GName) (i : Nat) : IProp GF := dghostVar γ DFrac.discard (i + 1 : Nat)

instance walNamedMark_persistent (γ : GName) (i : Nat) : Persistent (walNamedMark (GF := GF) γ i) := by
  unfold walNamedMark; infer_instance

instance walNamedMark_timeless (γ : GName) (i : Nat) : Timeless (walNamedMark (GF := GF) γ i) := by
  unfold walNamedMark; infer_instance

instance walNoNamedG_timeless (γ : GName) : Timeless (walNoNamedG (GF := GF) γ) := by
  unfold walNoNamedG; infer_instance

theorem walNoNamedG_alloc : ⊢ |==> ∃ γ, walNoNamedG (GF := GF) γ := by
  unfold walNoNamedG
  exact dghostVar_alloc (GF := GF) (0 : Nat)

/-- **A mark refutes the unminted state.** -/
theorem walNoNamedG_mark (γ : GName) (j : Nat) : walNoNamedG (GF := GF) γ ∗ walNamedMark γ j ⊢ False := by
  unfold walNoNamedG walNamedMark
  iintro ⟨H1, H2⟩
  icases dghostVar_agree γ _ _ _ _ $$ H1 H2 with %e
  exact absurd e (by omega)

/-- **Minting the mark** (at any incarnation `j`). -/
theorem walNoNamedG_mint (γ : GName) (j : Nat) : walNoNamedG (GF := GF) γ ⊢ |==> walNamedMark γ j := by
  unfold walNoNamedG walNamedMark
  iintro H
  imod dghostVar_update (j + 1 : Nat) γ _ $$ H with H
  iapply dghostVar_persist $$ H

/-! (F12 T6, F2; #84 7579251487, approved 7579284874) **The generation's backend-removed flag** `γds`: whole at
`false` (the member invariant's not-born arm owns it, `walRmNot`) until `removeBackendDurably`'s commit
(bootstrap.go:93), which shoots it (`walRmShot`, persistent). `wal.Discard` (bootstrap.go:96) takes the shot in its
pre, and the store's pins from `Discard` on (and the rename after it) keep it (`walNmC`), so a member invariant whose
tie still names the boot's durably named WAL (the flag unshot) refutes every such pin. -/

/-- **The backend not removed yet** (whole; the member invariant's not-born arm). -/
def walRmNot (γ : GName) : IProp GF := dghostVar γ (DFrac.own 1) false

/-- **This generation's backend removed** (persistent; `removeBackendDurably`'s commit, bootstrap.go:93). -/
def walRmShot (γ : GName) : IProp GF := dghostVar γ DFrac.discard true

instance walRmShot_persistent (γ : GName) : Persistent (walRmShot (GF := GF) γ) := by
  unfold walRmShot; infer_instance

instance walRmShot_timeless (γ : GName) : Timeless (walRmShot (GF := GF) γ) := by
  unfold walRmShot; infer_instance

instance walRmNot_timeless (γ : GName) : Timeless (walRmNot (GF := GF) γ) := by
  unfold walRmNot; infer_instance

theorem walRmNot_alloc : ⊢ |==> ∃ γ, walRmNot (GF := GF) γ := by
  unfold walRmNot
  exact dghostVar_alloc (GF := GF) false

/-- **The shot refutes the unshot flag.** -/
theorem walRmNot_shot (γ : GName) : walRmNot (GF := GF) γ ∗ walRmShot γ ⊢ False := by
  unfold walRmNot walRmShot
  iintro ⟨H1, H2⟩
  icases dghostVar_agree γ _ _ _ _ $$ H1 H2 with %e
  cases e

/-- **Shooting the flag** (`removeBackendDurably`'s commit). -/
theorem walRmNot_shoot (γ : GName) : walRmNot (GF := GF) γ ⊢ |==> walRmShot γ := by
  unfold walRmNot walRmShot
  iintro H
  imod dghostVar_update true γ _ $$ H with H
  iapply dghostVar_persist $$ H

/-- (F12 T6) **The flag at `s`**: unshot and whole at `false`, shot at `true` (the member invariant's view). -/
def walRmB (γ : GName) : Bool → IProp GF
  | false => walRmNot γ
  | true => walRmShot γ

instance walRmB_timeless (γ : GName) (s : Bool) : Timeless (walRmB (GF := GF) γ s) := by
  cases s <;> unfold walRmB <;> infer_instance

theorem walRmB_false (γ : GName) : walRmB (GF := GF) γ false ⊣⊢ walRmNot γ := .rfl

/-- **Shooting the flag at any `s`**: it is shot afterwards, and the shot is given out. -/
theorem walRmB_shoot (γ : GName) (s : Bool) : walRmB (GF := GF) γ s ==∗ walRmB γ true ∗ walRmShot γ := by
  cases s
  · unfold walRmB
    iintro H
    imod walRmNot_shoot (GF := GF) γ $$ H with #H
    imodintro
    iframe H
  · unfold walRmB
    iintro #H
    imodintro
    iframe H

end ghost

/-! ## The closed state and the restart's representation -/

section rep
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The closed saved WAL a crash leaves**: `walRepC`'s saved arm (n4b's closed disjunct, finding B's abstract history
`walReadsOf Hs`) with `walFilesK` unfolded (`walRepC_closed`): named, synced to `|Hs|`, nothing purged. Only the non-empty arm (`made md [] m` is not a restart). -/
def walClosedC (a : WalA GF) : WalAbs → IProp GF
  | .made md (c :: H) m => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ (i : Nat) (d : WalDur) (σ : StorContents) (id cid : w64) (Hs : WalHist),
        WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗ WalFs.walSyncedLb a.dir i Hs.length ∗ walFilesH a ∗
        ⌜walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0 ∧ md = walMetaEnc id cid ∧ m = Hs.length ∧
          c :: H = walReadsOf Hs⌝)
  | _ => iprop(False)

/-- **`walRepC`'s saved arm is the restart's closed state** (n4b's closed-arm commit, 2026-12-09: until then the
statement `walRepC_closed.law`, false of the saved arm without `walFilesK`'s `cut = pur = 0`). -/
theorem walRepC_closed (a : WalA GF) (md : WalMeta) (c : StorContents) (H : List StorContents) (m : Nat) :
    walRepC a (.made md (c :: H) m) ⊢ walClosedC a (.made md (c :: H) m) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [walRepC, walClosedC]
  iintro ⟨%i, %σ, %id, %cid, %Hs, HK, Hh, %hp⟩
  iunfold walFilesK at HK
  icases HK with ⟨%d, Hd, Hn, Hsy, %hf⟩
  iexists i, d, σ, id, cid, Hs
  iframe Hd Hn Hsy Hh
  ipureintro
  obtain ⟨hfc, hcut, hpur⟩ := hf
  exact ⟨by simpa using hfc, hcut, hpur, hp⟩

/-- **The WAL area's persistent invariants** (ruling (A), 2026-12-09): the area's WAL invariant at the generation's
names `a.W` and the roots' shared invariant: `srvWalKeep`'s persistent part, at the area. With the area's crash token
(`walClosedK`'s, before the handle is chosen) it is `srvWalKeep` (`srvWalKeep_of_area`). At a restart the crash makes
them (`walInv_crash`, then `walBootCrash`: `MemberWalBoot.lean`'s `memberWal_crashBoot`). (Q3, coordinator-approved
2026-12-09, H7-restcrash) And the area root's durability `dirDurable a.r` (persistent), which a not-born crash's WAL
leftovers need (`walRestRow_crash`, `walAreaTornAK`) and nothing at a new generation can make afresh (`walStart`'s
`DirsRoots` is `dirs ⊆ roots`): the first start takes it from `walAreaFreshAK`, each crash carries the old copy across
(`dirDurable_crash_keep`). -/
def walAreaInv (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has
  iprop(WalFs.walInv (W := a.W) walCodec walSrvMr a.R a.jr a.r ∗ Fs.osSharedInv a.R ∗ WalFs.dirDurable (W := a.W) a.r)

instance walAreaInv_persistent (a : WalA GF) : Persistent (walAreaInv a) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold walAreaInv; infer_instance

/-- (#92 D22 part 3, item 6, A1 step 5) **`walPreOk` read as a lone history while the generation runs**: `walPreNew`
gives the WAL directory the element `[]` (`WalFs.walInv_preNew`). -/
theorem walPreOk_lone (a : WalA GF) (E : CoPset) (hE : (↑WalFs.walN : CoPset) ⊆ E) :
    walAreaInv a ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walPreOk a ⊢
      |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walPreLone a := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold walAreaInv walPreOk
  iintro ⟨⟨#Hinv, -⟩, Hnc, (#Hpl | #Hnew)⟩
  · imodintro; iframe Hnc Hpl
  imod WalFs.walInv_preNew (L := hG.goose_localGS) (W := a.W) walCodec walSrvMr a.R a.jr a.r a.dir E hE $$ Hinv Hnc Hnew
    with ⟨Hnc, #Hh⟩
  imodintro
  iframe Hnc
  unfold walPreLone
  iexists []; iframe Hh; ipureintro; exact snapLone_nil

/-- **The hand-off**: the area's invariants and its crash token are the run's `srvWalKeep` at a handle of the area. -/
theorem srvWalKeep_of_area (h : WalH GF) (a : WalA GF) (ha : h.toWalA = a) :
    walAreaInv a ∗ WalFs.walCrashTok (W := a.W) ⊢ srvWalKeep h := by
  subst ha
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walAreaInv srvWalKeep
  iintro ⟨⟨#Hi, #Hs, -⟩, Ht⟩
  iframe Hi Ht Hs

/-- **The closed WAL during the restart** (the store's): at the pinned incarnation `iw` and read history `Hs`, the
durable state named, its facts at `Hs` or, once the drop record is written (`dr`), at `walRestartHist Hs`; the
abstract history against the same, its mark `|Hs|`. `walClosedC` less code's `walFilesH`, the incarnation pinned.
(Ruling (A), 2026-12-09) It holds the area's exclusive crash token `walCrashTok a.W` until the handle is chosen
(`walStoreR_handle` hands it to the run's `srvWalKeep`); the area's persistent invariants `walAreaInv a` are beside the
store (not inside: the store's content is timeless), so the closed arm's crash runs `walInv_crash` itself
(`walRepR_closed_crash`, `WalBornCrash.lean`). -/
def walClosedK (a : WalA GF) (iw : Nat) (Hs : WalHist) (dr : Bool) (ic : w64 × w64) : WalAbs → IProp GF
  | .made md (c :: H) m => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ (d : WalDur) (σ : StorContents),
        WalFs.walDiskAtI a.dir iw d ∗ WalFs.walNamed a.dir iw ∗ WalFs.walSyncedLb a.dir iw Hs.length ∗
        WalFs.walCrashTok (W := a.W) ∗
        ⌜walFilesFactsC ic.1 ic.2 σ (if dr then walRestartHist Hs else Hs) d ∧ d.cut = 0 ∧ d.pur = 0 ∧
          md = walMetaEnc ic.1 ic.2 ∧ m = Hs.length ∧
          c :: H = walReadsOf (if dr then walRestartHist Hs else Hs)⌝)
  | _ => iprop(False)

instance walClosedK_timeless (a : WalA GF) (iw : Nat) (Hs : WalHist) (dr : Bool) (ic : w64 × w64) (w : WalAbs) :
    Timeless (walClosedK a iw Hs dr ic w) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> unfold walClosedK <;> infer_instance

/-- The closed state at a generation's start splits into the store's part and code's. -/
theorem walClosedC_split (a : WalA GF) (md : WalMeta) (c : StorContents) (H : List StorContents) (m : Nat) :
    walClosedC a (.made md (c :: H) m) ∗ WalFs.walCrashTok (W := a.W) ⊢
      ∃ (iw : Nat) (Hs : WalHist) (ic : w64 × w64), walClosedK a iw Hs false ic (.made md (c :: H) m) ∗
        walFilesH a := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [walClosedC, walClosedK]
  iintro ⟨⟨%i, %d, %σ, %id, %cid, %Hs, Hd, Hn, Hsy, Hh, %hf⟩, Ht⟩
  iexists i, Hs, (id, cid)
  iframe Hh
  iexists d, σ
  iframe Hd Hn Hsy Ht
  ipureintro
  simpa using hf

/-- **A WAL with nothing saved at the incarnation `i`** (`walRepC`'s `made md [] 0` content, at a fixed incarnation; ledger
"the fresh arm's probed phase", 2026-12-09): clean, nothing saved, the metadata `md`; or its closed files
at the empty history (`walFilesK … [] false`, not clean: area D). -/
def walNilAt (a : WalA GF) (i : Nat) (md : WalMeta) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop((∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗ ⌜walNoSaveD d ∧ d.metadata = md⌝) ∨
    (∃ (σ : StorContents) (id cid : w64), walFilesK a id cid i σ [] false ∗ ⌜md = walMetaEnc id cid⌝ ∗
      walPreLone a))

instance walNilAt_timeless (a : WalA GF) (i : Nat) (md : WalMeta) : Timeless (walNilAt a i md) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold walNilAt; infer_instance

/-- **`walRepC`'s nothing-saved arm is `walNilAt` at some incarnation.** -/
theorem walRepC_nil_at (a : WalA GF) (md : WalMeta) :
    walRepC a (.made md [] 0) ⊣⊢ ∃ i : Nat, walNilAt a i md := by
  letI := a.ext; letI := a.semOk; letI := a.has
  simp only [walRepC, walNilAt]
  constructor
  · iintro ⟨-, (⟨%i, %d, Hd, Hcl, %h⟩ | ⟨%i, %σ, %id, %cid, Hk, %h, #Hpl⟩)⟩
    · iexists i; ileft; iexists d; iframe Hd Hcl; ipureintro; exact h
    · iexists i; iright; iexists σ, id, cid; iframe Hk Hpl; ipureintro; exact h
  · iintro ⟨%i, (⟨%d, Hd, Hcl, %h⟩ | ⟨%σ, %id, %cid, Hk, %h, #Hpl⟩)⟩
    · isplitr; · ipureintro; simp
      ileft; iexists i, d; iframe Hd Hcl; ipureintro; exact h
    · isplitr; · ipureintro; simp
      iright; iexists i, σ, id, cid; iframe Hk Hpl; ipureintro; exact h

/-- **The WAL at rest at a fresh phase, at the incarnation `i`** (the probed phase's content; ledger "the fresh arm's
probed phase", 2026-12-09): `walRepC`'s `none` and `made md [] m` arms at a fixed incarnation; nothing else. -/
def walRestAt (a : WalA GF) (i : Nat) : WalAbs → IProp GF
  | .none => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ o : Option WalDur, WalFs.walDirIsI a.dir i o ∗ ⌜∀ d, o = some d → walNoSaveD d⌝ ∗
        (⌜o = none⌝ ∨ WalFs.walCleanI a.dir i))
  | .made md [] m => iprop(⌜m = 0⌝ ∗ walNilAt a i md)
  | .made _ (_ :: _) _ => iprop(False)

instance walRestAt_timeless (a : WalA GF) (i : Nat) (w : WalAbs) : Timeless (walRestAt a i w) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> simp only [walRestAt] <;> infer_instance

/-- **The WAL at rest at a fresh phase is `walRestAt` at some incarnation**, and back. -/
theorem walRepC_restAt (a : WalA GF) (w : WalAbs) (k : WalFresh) (hk : w.fresh? = some k) :
    walRepC a w ⊣⊢ ∃ i : Nat, walRestAt a i w := by
  letI := a.ext; letI := a.semOk; letI := a.has
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRepC, walRestAt]
    constructor
    · iintro ⟨%i, %o, Hd, %h, Hcl⟩; iexists i, o; iframe Hd Hcl; ipureintro; exact h
    · iintro ⟨%i, %o, Hd, %h, Hcl⟩; iexists i, o; iframe Hd Hcl; ipureintro; exact h
  · constructor
    · simp only [walRestAt]
      iintro H
      icases (show walRepC a (.made md [] m) ⊢ ⌜m = 0⌝ ∗ walRepC a (.made md [] 0) by
        simp only [walRepC]; iintro ⟨%hm, H⟩; subst hm; isplitr; · ipureintro; rfl
        isplitr; · ipureintro; simp
        iexact H) $$ H with ⟨%hm, H⟩
      icases (walRepC_nil_at a md).1 $$ H with ⟨%i, H⟩
      iexists i; isplitr; · ipureintro; exact hm
      iexact H
    · simp only [walRestAt]
      iintro ⟨%i, %hm, H⟩
      subst hm
      iapply (walRepC_nil_at a md).2
      iexists i; iexact H
  · cases m with
    | succ n => simp [WalAbs.fresh?] at hk
    | zero =>
      simp only [walRepC, walRestAt]
      constructor
      · iintro ⟨%i, %σ, %id, %cid, %Hs, -, -, %hp⟩
        exfalso
        obtain ⟨-, hm, hH⟩ := hp
        have hl := congrArg List.length hH
        simp only [List.length_cons, walReadsOf_length] at hl
        omega
      · iintro ⟨%i, H⟩; iexfalso; iexact H

/-- **The unpinned phase's value of the restart pins' name `γk`** (ledger "the fresh arm's probed phase", 2026-12-09):
a two-op history, which no pin names (`walRWF`'s pins are at `[]`, the probed phase's at one op): code's quarter of it
in `walRWF … none` refutes a pinned or probed store, so that `walExistF`'s first step finds the store unpinned. -/
def walUnpinV : Nat × WalHist × Bool × (w64 × w64) :=
  (0, [.drop ⟨W64 0, W64 0, W64 0⟩, .drop ⟨W64 0, W64 0, W64 0⟩], false, (W64 0, W64 0))

/-- (Area D at the probed phase) **Area D's files with the program's view raised to named**: `walFilesK … [] false`
whose durable state's view has `named = true` (`WalFs.walDirIsI_raiseNamed`, from its `walNamed`), so that `Exist`'s
`false` (`wal.ExistFalseOk`: an unnamed view) cannot be served from them. (#92 D22 part 3, item 6) With the
generation's pre-crash history of the WAL directory at a lone snapshot (`walPreLone`), as area D carries it. -/
def walFilesKN (a : WalA GF) (id cid : w64) (i : Nat) (σ : StorContents) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗ WalFs.walSyncedLb a.dir i 0 ∗
    ⌜walFilesFactsC id cid σ [] d ∧ d.cut = 0 ∧ d.pur = 0 ∧ d.named = true⌝ ∗ walPreLone a)

instance walFilesKN_timeless (a : WalA GF) (id cid : w64) (i : Nat) (σ : StorContents) :
    Timeless (walFilesKN a id cid i σ) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walFilesKN; infer_instance

theorem walFilesKN_K (a : WalA GF) (id cid : w64) (i : Nat) (σ : StorContents) :
    walFilesKN a id cid i σ ⊢ walFilesK a id cid i σ [] false := by
  unfold walFilesKN walFilesK
  iintro ⟨%d, Hd, Hn, Hs, %h, -⟩
  iexists d
  iframe Hd Hn
  isplitl [Hs]
  · iexact Hs
  ipureintro; exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- `walFilesKN`'s files and its pre-crash fact. -/
theorem walFilesKN_KP (a : WalA GF) (id cid : w64) (i : Nat) (σ : StorContents) :
    walFilesKN a id cid i σ ⊢ walFilesK a id cid i σ [] false ∗ walPreLone a := by
  unfold walFilesKN walFilesK
  iintro ⟨%d, Hd, #Hn, Hs, %h, #Hpl⟩
  iframe Hpl
  iexists d
  iframe Hd Hn
  isplitl [Hs]
  · iexact Hs
  ipureintro; exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Raising area D's view** (the generation running: `notCrashed`, the WAL invariant `walAreaInv`). -/
theorem walFilesK_raise (a : WalA GF) (id cid : w64) (i : Nat) (σ : StorContents) (E : CoPset)
    (hE : (↑WalFs.walN : CoPset) ⊆ E) :
    walAreaInv a ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walFilesK a id cid i σ [] false ∗
      walPreLone a ⊢
      |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walFilesKN a id cid i σ := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walAreaInv walFilesK walFilesKN
  iintro ⟨⟨#Hinv, -⟩, Hnc, ⟨%d, Hd, #Hn, Hs, %h⟩, #Hpl⟩
  iunfold WalFs.walDiskAtI at Hd
  imod WalFs.walDirIsI_raiseNamed (L := hG.goose_localGS) walCodec walSrvMr a.R a.jr a.r E hE a.dir i d $$ Hinv Hnc Hn Hd
    with ⟨Hnc, Hd⟩
  imodintro
  iframe Hnc
  iexists { d with named := true }
  isplitl [Hd]
  · iunfold WalFs.walDiskAtI; iexact Hd
  iframe Hn Hs Hpl
  ipureintro
  exact ⟨h.1, h.2.1, h.2.2, rfl⟩

/-- **`walNilAt` with area D's view raised** (`walFilesKN`). -/
def walNilAtN (a : WalA GF) (i : Nat) (md : WalMeta) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop((∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗ ⌜walNoSaveD d ∧ d.metadata = md⌝) ∨
    (∃ (σ : StorContents) (id cid : w64), walFilesKN a id cid i σ ∗ ⌜md = walMetaEnc id cid⌝))

instance walNilAtN_timeless (a : WalA GF) (i : Nat) (md : WalMeta) : Timeless (walNilAtN a i md) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold walNilAtN; infer_instance

/-- **`walRestAt` with area D's view raised**: the probed phase's content at `b = true`. -/
def walRestAtN (a : WalA GF) (i : Nat) : WalAbs → IProp GF
  | .none => walRestAt a i .none
  | .made md [] m => iprop(⌜m = 0⌝ ∗ walNilAtN a i md)
  | .made _ (_ :: _) _ => iprop(False)

instance walRestAtN_timeless (a : WalA GF) (i : Nat) (w : WalAbs) : Timeless (walRestAtN a i w) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> simp only [walRestAtN] <;> infer_instance

theorem walRestAtN_rest (a : WalA GF) (i : Nat) (w : WalAbs) : walRestAtN a i w ⊢ walRestAt a i w := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · exact .rfl
  · simp only [walRestAtN, walRestAt, walNilAtN, walNilAt]
    iintro ⟨%hm, (Ha | ⟨%σ, %id, %cid, Hk, %h⟩)⟩
    · isplitr; · ipureintro; exact hm
      ileft; iexact Ha
    · isplitr; · ipureintro; exact hm
      iright; iexists σ, id, cid
      icases walFilesKN_KP a id cid i σ $$ Hk with ⟨Hk, #Hpl⟩
      iframe Hk Hpl
      ipureintro; exact h
  · simp only [walRestAtN]; exact .rfl

/-- **Raising the WAL at rest's area D view** (`walFilesK_raise`). -/
theorem walRestAt_raise (a : WalA GF) (i : Nat) (w : WalAbs) (E : CoPset) (hE : (↑WalFs.walN : CoPset) ⊆ E) :
    walAreaInv a ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walRestAt a i w ⊢
      |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walRestAtN a i w := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · iintro ⟨-, Hnc, H⟩; imodintro; iframe Hnc; simp only [walRestAtN]; iexact H
  · simp only [walRestAt, walRestAtN, walNilAt, walNilAtN]
    iintro ⟨#Hai, Hnc, %hm, (Ha | ⟨%σ, %id, %cid, Hk, %h, #Hpl⟩)⟩
    · imodintro; iframe Hnc
      isplitr; · ipureintro; exact hm
      ileft; iexact Ha
    · imod walFilesK_raise a id cid i σ E hE $$ [Hai Hnc Hk] with ⟨Hnc, Hk⟩
      · iframe Hai Hnc Hk Hpl
      imodintro; iframe Hnc
      isplitr; · ipureintro; exact hm
      iright; iexists σ, id, cid
      iframe Hk
      ipureintro; exact h
  · simp only [walRestAt]; iintro ⟨-, -, H⟩; iexfalso; iexact H

/-- (Exist's commit on a view it cannot answer `false` on, not area D) **The WAL at rest at `i`, named and clean**: a
WAL with nothing saved whose view is named (`¬ wal.ExistFalseOk`), clean; at `none` or `made md [] 0` (its metadata). What
`Unsaved` answers `(true, nil)` on at a clean incarnation, the file system not failing. -/
def walRestNC (a : WalA GF) (i : Nat) : WalAbs → IProp GF
  | .none => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗ ⌜walNoSaveD d ∧ d.named = true⌝)
  | .made md [] m => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(⌜m = 0⌝ ∗ ∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗
        ⌜walNoSaveD d ∧ d.metadata = md ∧ d.named = true⌝)
  | .made _ (_ :: _) _ => iprop(False)

instance walRestNC_timeless (a : WalA GF) (i : Nat) (w : WalAbs) : Timeless (walRestNC a i w) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> simp only [walRestNC] <;> infer_instance

theorem walRestNC_rest (a : WalA GF) (i : Nat) (w : WalAbs) : walRestNC a i w ⊢ walRestAtN a i w := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestNC, walRestAtN, walRestAt]
    iintro ⟨%d, Hd, #Hcl, %h⟩
    iexists some d
    iunfold WalFs.walDiskAtI at Hd
    iframe Hd
    isplitr
    · ipureintro; intro d' hd'; cases hd'; exact h.1
    iright; iexact Hcl
  · simp only [walRestNC, walRestAtN, walNilAtN]
    iintro ⟨%hm, %d, Hd, #Hcl, %h⟩
    isplitr; · ipureintro; exact hm
    ileft; iexists d; iframe Hd Hcl
    ipureintro; exact ⟨h.1, h.2.1⟩
  · simp only [walRestNC]; iintro H; iexfalso; iexact H

/-- (#92 H7-gnm, 2026-12-09) **Area D's files with the view raised, alone** (`walRestAtN`'s area-D disjunct at a `.made`
state): the probed content at `ic = (0, 2)`, where the probe puts a minted store's area-D WAL (its view named, so
`Exist` cannot answer `false` on it). -/
def walRestDN (a : WalA GF) (i : Nat) : WalAbs → IProp GF
  | .made md [] m => iprop(⌜m = 0⌝ ∗ ∃ (σ : StorContents) (id cid : w64), walFilesKN a id cid i σ ∗
      ⌜md = walMetaEnc id cid⌝)
  | _ => iprop(False)

instance walRestDN_timeless (a : WalA GF) (i : Nat) (w : WalAbs) : Timeless (walRestDN a i w) := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> simp only [walRestDN] <;> infer_instance

theorem walRestDN_rest (a : WalA GF) (i : Nat) (w : WalAbs) : walRestDN a i w ⊢ walRestAtN a i w := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestDN]; iintro H; iexfalso; iexact H
  · simp only [walRestDN, walRestAtN, walNilAtN]
    iintro ⟨%hm, %σ, %id, %cid, Hk, %h⟩
    isplitr; · ipureintro; exact hm
    iright; iexists σ, id, cid
    iframe Hk; ipureintro; exact h
  · simp only [walRestDN]; iintro H; iexfalso; iexact H

/-- (#92 tornwin stage 2, 2026-12-10; ledger "#92 tornwin stage 2") **The unnamed WAL at the incarnation `i`**, with
nothing saved, not known clean: what a crash in `wal.Discard`'s window (`unsaved.go:114-117`) leaves at the WAL's path
(`walNoneU`'s WAL, at a fixed incarnation). (#92 tornwin-md, 2026-12-10; ledger "#92 tornwin-md") Of the metadata
`walMetaEnc id cid` (pinned, for data2-torn's lent forms at fixed ids). -/
def walUnnAt (a : WalA GF) (i : Nat) (id cid : w64) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗
    ⌜walNoSaveD d ∧ d.named = false ∧ d.metadata = walMetaEnc id cid⌝ ∗ walPreOk a)

instance walUnnAt_timeless (a : WalA GF) (i : Nat) (id cid : w64) : Timeless (walUnnAt a i id cid) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold walUnnAt; infer_instance

/-- (#92 tornwin stage 2; tornwin-md) **The unnamed WAL at the state `.none`**, of the metadata `walMetaEnc id cid`
(`walUnnAt`). At the `(2, 0)` probe the ids are the ones the store's key records in its op slot (`walUnnPT`): **at
`(2, 0)` the op slot records the ids; elsewhere it is the operation** (coordinator-E #92 7590385723). -/
def walUnnP (a : WalA GF) (i : Nat) (id cid : w64) (w : WalAbs) : IProp GF :=
  iprop(⌜w = .none⌝ ∗ walUnnAt a i id cid)

instance walUnnP_timeless (a : WalA GF) (i : Nat) (id cid : w64) (w : WalAbs) :
    Timeless (walUnnP a i id cid w) := by
  unfold walUnnP; infer_instance

/-- (#92 tornwin-md) **The unnamed WAL at `.none`, of some ids** (the unpinned arm's third disjunct, the pins at
`ic.1 = 2`, the crash rows: where no key records the ids). -/
def walUnnPE (a : WalA GF) (i : Nat) (w : WalAbs) : IProp GF :=
  iprop(∃ id cid : w64, walUnnP a i id cid w)

instance walUnnPE_timeless (a : WalA GF) (i : Nat) (w : WalAbs) : Timeless (walUnnPE a i w) := by
  unfold walUnnPE; infer_instance

/-- (#92 tornwin-md, 2026-12-10; ledger "#92 tornwin-md", coordinator-E #92 7590385723) **The `(2, 0)` probe's content**:
the unnamed WAL at `.none` of the ids the probe's op `t` records, `t = .drop ⟨id, cid, 0⟩` (at `(2, 0)` the op slot
records the ids; elsewhere it is the operation). Code's probe witness (`walRWP`) holds a quarter of the key, so the ids
agree at every reopening. -/
def walUnnPT (a : WalA GF) (i : Nat) (t : WalOp) (w : WalAbs) : IProp GF :=
  iprop(∃ id cid : w64, ⌜t = .drop ⟨id, cid, W64 0⟩⌝ ∗ walUnnP a i id cid w)

instance walUnnPT_timeless (a : WalA GF) (i : Nat) (t : WalOp) (w : WalAbs) : Timeless (walUnnPT a i t w) := by
  unfold walUnnPT; infer_instance

theorem walUnnPT_E (a : WalA GF) (i : Nat) (t : WalOp) (w : WalAbs) : walUnnPT a i t w ⊢ walUnnPE a i w := by
  unfold walUnnPT walUnnPE
  iintro ⟨%id, %cid, -, H⟩
  iexists id, cid; iexact H

/-- (#92 tornwin-md) **The unnamed WAL's ids**: a WAL with nothing saved is of a server's metadata (`walNoSaveD`), so
the unnamed WAL of some view `d` is `walUnnAt` at its ids. -/
theorem walUnnAt_of (a : WalA GF) (i : Nat) (d : WalDur) (hd : walNoSaveD d) (hn : d.named = false) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walDiskAtI a.dir i d) ∗ walPreOk a ⊢
      ∃ id cid : w64, walUnnAt a i id cid := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  obtain ⟨id, cid, hm⟩ := hd.2.2.1
  iintro ⟨Hd, #Hpl⟩
  iexists id, cid
  unfold walUnnAt
  iexists d
  iframe Hd Hpl
  ipureintro; exact ⟨hd, hn, hm⟩

/-- (#92 tornwin stage 2) **The unnamed WAL is a `walNoneU`** (for the crash's row, `walFreshK_row`). -/
theorem walUnnP_U (a : WalA GF) (i : Nat) (w : WalAbs) : walUnnPE a i w ⊢ walNoneU a := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walUnnPE walUnnP walUnnAt walNoneU
  iintro ⟨%id, %cid, -, %d, Hd, %hd, #Hpl⟩
  iexists i, some d
  iframe Hpl
  isplitl [Hd]
  · iunfold WalFs.walDiskAtI at Hd; iexact Hd
  ipureintro; intro d' h; cases h; exact ⟨hd.1, hd.2.1⟩

/-- (#92 tornwin stage 2) **`walNoneU` is `walRepC .none` or the unnamed WAL** (`walUnnPE`): no WAL, or an unnamed one
with nothing saved. The boot's split of `walRepCF_boot`'s third case (`compWalStore_first`). -/
theorem walNoneU_split (a : WalA GF) : walNoneU a ⊢ walRepC a .none ∨ ∃ i, walUnnPE a i .none := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walNoneU
  iintro ⟨%i, %o, Hd, %ho, #Hpl⟩
  cases o with
  | none =>
    ileft; simp only [walRepC]
    iexists i, none
    iframe Hd
    isplitr
    · ipureintro; intro d hd; cases hd
    ileft; ipureintro; rfl
  | some d =>
    iright; iexists i
    obtain ⟨hd, hn⟩ := ho d rfl
    ihave Hd : WalFs.walDiskAtI a.dir i d $$ [Hd]
    · iunfold WalFs.walDiskAtI; iexact Hd
    icases walUnnAt_of a i d hd hn $$ [Hd] with ⟨%id, %cid, Hu⟩
    · iframe Hd Hpl
    unfold walUnnPE walUnnP
    iexists id, cid
    iframe Hu
    ipureintro; rfl

/-- **The probed phase's content** (ledger "the fresh arm's probed phase", 2026-12-09): `b = true`, the WAL at rest at
the incarnation `i` with area D's view raised to named (`walRestAtN`), or, at `ic.1 = 1` (after `Exist`'s update on a view
it cannot answer `false` on, not area D, or the probe of a minted store's clean WAL), named and clean (`walRestNC`), or,
at `ic.2 = 2` (#92 H7-gnm: the probe of a minted store's area-D WAL), area D's files alone (`walRestDN`); `b = false`,
**torn**: the area D files (`walRepC`'s `[]` arm 2) at `(i, ic)` and the
abstract state `made (walMetaEnc ic) [] 0` (WT-1, `nonissues/etcd-wal-torn-type-byte-unbootable.md`).
(#92 tornwin stage 2, 2026-12-10) At `b = true` and `ic.1 = 2` (the probe at `(2, 0)`): the unnamed WAL with nothing
saved, not known clean, at `w = .none` (`walUnnPT`), that a crash in `wal.Discard`'s window leaves; not the WAL at rest
(`walProbeC_restU`), so the restart-side lemmas over `walRestAt` do not see it. (#92 tornwin-md) The probe's op `t` (the
key's) records that WAL's ids there; elsewhere `t` is not read. -/
def walProbeC (a : WalA GF) (i : Nat) (b : Bool) (ic : w64 × w64) (t : WalOp) (w : WalAbs) : IProp GF :=
  match b with
  | true => if ic.1 = W64 1 then walRestNC a i w else if ic.1 = W64 2 then walUnnPT a i t w
      else if ic.2 = W64 2 then walRestDN a i w else walRestAtN a i w
  | false => iprop(⌜w = .made (walMetaEnc ic.1 ic.2) [] 0⌝ ∗ ∃ σ : StorContents, walFilesK a ic.1 ic.2 i σ [] false ∗
      walPreLone a)

instance walProbeC_timeless (a : WalA GF) (i : Nat) (b : Bool) (ic : w64 × w64) (t : WalOp) (w : WalAbs) :
    Timeless (walProbeC a i b ic t w) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  cases b
  · simp only [walProbeC]; infer_instance
  · simp only [walProbeC]; split
    · infer_instance
    · split
      · infer_instance
      · split <;> infer_instance

/-- **The probed content is the WAL at rest at `i`** (`walRestAt`), off the `(2, 0)` probe (`walProbeC_restU`). -/
theorem walProbeC_rest (a : WalA GF) (i : Nat) (b : Bool) (ic : w64 × w64) (t : WalOp) (w : WalAbs)
    (h2 : b = true → ic.1 ≠ W64 2) :
    walProbeC a i b ic t w ⊢ walRestAt a i w := by
  cases b
  · simp only [walProbeC]
    iintro ⟨%hw, %σ, Hk, #Hpl⟩
    subst hw
    simp only [walRestAt, walNilAt]
    isplitr; · ipureintro; simp
    iright; iexists σ, ic.1, ic.2; iframe Hk Hpl; ipureintro; rfl
  · simp only [walProbeC]
    rw [if_neg (h2 rfl)]
    split
    · exact (walRestNC_rest a i w).trans (walRestAtN_rest a i w)
    · split
      · exact (walRestDN_rest a i w).trans (walRestAtN_rest a i w)
      · exact walRestAtN_rest a i w

/-- (#92 tornwin stage 2) **The probed content is the WAL at rest at `i`, or the unnamed WAL at `.none`** (the probe
at `ic.1 = 2`, `walUnnPT`). -/
theorem walProbeC_restU (a : WalA GF) (i : Nat) (b : Bool) (ic : w64 × w64) (t : WalOp) (w : WalAbs) :
    walProbeC a i b ic t w ⊢ walRestAt a i w ∨ walUnnPT a i t w := by
  by_cases h : b = true ∧ ic.1 = W64 2
  · obtain ⟨rfl, h2⟩ := h
    simp only [walProbeC]
    rw [if_neg (by rw [h2]; decide), if_pos h2]
    iintro H; iright; iexact H
  · iintro H
    ileft
    iapply walProbeC_rest a i b ic t w (fun hb h2 => h ⟨hb, h2⟩) $$ H

/-- (Gap 4, ruling (b)) **The abstract states a checked pin admits, with the view `o`**: no WAL, or an unsaved one whose
view is a WAL of its metadata (the unnamed WAL `Exist` answered `false` on). -/
def walCheckedW (w : WalAbs) (o : Option WalDur) : Prop :=
  w = .none ∨ ∃ md d, w = .made md [] 0 ∧ o = some d ∧ d.metadata = md

/-- (H7-tornstore, 2026-12-09; ledger "#92 H7-tornstore") **The window's tag**: `ic = (2, 1)`, a `.made md [] 0` state
and an unnamed WAL. The checked pin at this tag is `wal.Discard`'s window on area D's torn WAL (after `AU₁`'s rename),
the one checked content that is not clean; no other step pins `(2, 1)` (`Exist`'s pins are at `ic.1 ∈ {0, 1}`,
`walPinIc`); `ic.2 = 1` marks a pin made by `Discard` (the γnm fix (A), 2026-12-09: the WAL `Discard` renames may be
durably named, so the store's checked arm need not hold `walNoNamedG` there). Its crash is `walNoneT`, not `walRepC` (`walFreshPin_win_crash`).
(#92 tornwin stage 2, 2026-12-10) Any `ic.1 = 2`, at `.none` too: `Discard`'s window from the `.none` state (the unnamed
WAL a crash in the window left, `(2, 1)`), and `Exist`'s pin on it (`(2, 0)`). -/
def walWinTag (ic : w64 × w64) (w : WalAbs) (o : Option WalDur) : Prop :=
  ic.1 = W64 2 ∧ (w = .none ∨ ∃ md, w = .made md [] 0) ∧ ∃ d, o = some d ∧ d.named = false

/-- **The fresh arm's pinned content** (walarm, `wal.Create`'s store step, 2026-12-09) at the incarnation `i`:
- `b = true`, **checked**, at `w = .none`, or (gap 4, ruling (b), ledger 2026-12-09) at `w = .made md [] 0` with the
  view the unnamed WAL of metadata `md`: the directory's fragment at `i` holds no WAL or `Exist`'s `false` view
  (`wal.ExistFalseOk`), nothing saved, clean if any: `Create`'s rename may run; at `ic.1 = 1` there is a WAL (`o ≠ none`:
  `Exist`'s update pins so when its view is a WAL, which `Exist` may still answer `true` on; #92 tornwin stage 2: at
  every `ic.1 ≠ 0`, so that the window's tags `ic.1 = 2` hold a WAL);
- `b = false`, **renamed**, at `w = .made (walMetaEnc ic.1 ic.2) [] 0`: `Create`'s rename committed, the fresh WAL
  `walDurFresh` at `i`, clean: `Create`'s end update may run.
(H7-tornstore, 2026-12-09) At `b = true` the WAL may also be unnamed and not clean at the window's tag (`walWinTag`):
`Discard`'s window on a torn WAL. -/
def walFreshPin (a : WalA GF) (i : Nat) (b : Bool) (ic : w64 × w64) (w : WalAbs) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  match b with
  | true => iprop(∃ o : Option WalDur, WalFs.walDirIsI a.dir i o ∗
      ⌜walCheckedW w o ∧ wal.ExistFalseOk o ∧ (∀ d, o = some d → walNoSaveD d) ∧ (ic.1 ≠ W64 0 → o ≠ none)⌝ ∗
      (⌜o = none⌝ ∨ WalFs.walCleanI a.dir i ∨ (⌜walWinTag ic w o⌝ ∗ walPreOk a)))
  | false => iprop(⌜w = .made (walMetaEnc ic.1 ic.2) [] 0⌝ ∗
      WalFs.walDiskAtI a.dir i (walDurFresh (walMetaEnc ic.1 ic.2)) ∗ WalFs.walCleanI a.dir i)

instance walFreshPin_timeless (a : WalA GF) (i : Nat) (b : Bool) (ic : w64 × w64) (w : WalAbs) :
    Timeless (walFreshPin a i b ic w) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  cases b <;> simp only [walFreshPin] <;> infer_instance

/-- (#92 H7-gnm, 2026-12-09) **The store's mark minted at the incarnation `i`, whose WAL is durably named** (persistent):
what a minted unpinned or probed store holds beside its content. -/
def walMintedAt (a : WalA GF) (γnm : GName) (i : Nat) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(walNamedMark γnm i ∗ WalFs.walNamed a.dir i)

instance walMintedAt_persistent (a : WalA GF) (γnm : GName) (i : Nat) : Persistent (walMintedAt a γnm i) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walMintedAt; infer_instance

instance walMintedAt_timeless (a : WalA GF) (γnm : GName) (i : Nat) : Timeless (walMintedAt a γnm i) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walMintedAt; infer_instance

/-- (#92 H7-gnm, 2026-12-09, fix (A)) **The fresh arm's named-mark state at the pin value `v`**: at a pinned value
(`[]`), `walNoNamedG` unless renamed (`b = false`) or made by `Discard` (`ic.2 = 1`), so `Exist`'s checked pins (`ic.2 =
0`) refute a mark (`walCheckedF_noMark`), (F12 T6, F2) and a renamed or `Discard`-made pin holds the generation's
backend-removed shot `walRmShot γds` (or the unminted mark), so the boot's mark with the flag unshot refutes it
(`walNmC_pin_named`); at a probed value (`[t]`), `walNoNamedG`, or the mark minted at the probe's
incarnation with its WAL durably named, the content then a named one (`ic.1 = 1`, `walRestNC`; `ic.2 = 2`, `walRestDN`)
or torn (`b = false`), at a `.made` state. -/
def walNmC (a : WalA GF) (γnm γds : GName) : Nat × WalHist × Bool × (w64 × w64) → WalAbs → IProp GF
  | (_, [], b, ic), _ => iprop((⌜b = false ∨ ic.2 = W64 1⌝ ∗ walRmShot γds) ∨ walNoNamedG γnm)
  | (i, [_], b, ic), w => iprop(walNoNamedG γnm ∨
      (walMintedAt a γnm i ∗ ⌜(ic.1 = W64 1 ∨ ic.2 = W64 2 ∨ b = false) ∧ ∃ md, w = .made md [] 0⌝))
  | _, _ => iprop(False)

instance walNmC_timeless (a : WalA GF) (γnm γds : GName) (v : Nat × WalHist × Bool × (w64 × w64)) (w : WalAbs) :
    Timeless (walNmC a γnm γds v w) := by
  obtain ⟨i, Hs, b, ic⟩ := v
  rcases Hs with _ | ⟨t, _ | ⟨t2, Hs⟩⟩ <;> simp only [walNmC] <;> infer_instance

/-- **A pin `Discard` or `Create`'s rename makes** (`ic.2 = 1`, or renamed), from the backend-removed shot (F12 T6). -/
theorem walNmC_pin1 (a : WalA GF) (γnm γds : GName) (i : Nat) (b : Bool) (ic : w64 × w64) (w : WalAbs)
    (h : b = false ∨ ic.2 = W64 1) : walRmShot γds ⊢ walNmC a γnm γds (i, [], b, ic) w := by
  simp only [walNmC]
  iintro #Hs
  ileft; iframe Hs; ipureintro; exact h

/-- (F12 T6, F2) **A pin's mark state moves to another pin's** of the same kind (renamed or `Discard`-made, `h'`): the
shot or the unminted mark carries over (`Create`'s rename, `Discard`'s second update). -/
theorem walNmC_pin_move (a : WalA GF) (γnm γds : GName) (i i' : Nat) (b b' : Bool) (ic ic' : w64 × w64) (w w' : WalAbs)
    (h' : b' = false ∨ ic'.2 = W64 1) :
    walNmC a γnm γds (i, [], b, ic) w ⊢ walNmC a γnm γds (i', [], b', ic') w' := by
  simp only [walNmC]
  iintro (⟨-, #Hs⟩ | Hn)
  · ileft; iframe Hs; ipureintro; exact h'
  · iright; iexact Hn

/-- (F12 T6, F2) **The boot's mark with the flag unshot refutes every pin** (`[]`): the unminted mark against the mark
(`walNoNamedG_mark`), the shot against the unshot flag (`walRmNot_shot`). -/
theorem walNmC_pin_named (a : WalA GF) (γnm γds : GName) (i j : Nat) (b : Bool) (ic : w64 × w64) (w : WalAbs) :
    walNamedMark γnm j ∗ walRmNot γds ∗ walNmC a γnm γds (i, [], b, ic) w ⊢ False := by
  simp only [walNmC]
  iintro ⟨#Hm, Hn, (⟨-, #Hs⟩ | Hnn)⟩
  · iapply walRmNot_shot γds; iframe Hn Hs
  · iapply walNoNamedG_mark γnm j; iframe Hnn Hm

/-- **The fresh arm's unpinned content** (#92 H7-gnm): the WAL at rest with the mark unminted, or, minted at `walBootF`
on a durably named blank WAL, the mark and the WAL at rest at its incarnation; (#92 tornwin stage 2) or, unminted, at
`.none`, the unnamed WAL a crash in `wal.Discard`'s window left (`walUnnP`). -/
def walUnpinC (a : WalA GF) (γnm : GName) (w : WalAbs) : IProp GF :=
  iprop((walNoNamedG γnm ∗ walRepC a w) ∨
    (∃ i : Nat, walMintedAt a γnm i ∗ walRestAt a i w ∗ ⌜∃ md, w = .made md [] 0⌝) ∨
    (walNoNamedG γnm ∗ ∃ i : Nat, walUnnPE a i w))

instance walFilesH_timeless' (a : WalA GF) : Timeless (walFilesH a) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold walFilesH; infer_instance

instance walRepC_timeless (a : WalA GF) (w : WalAbs) : Timeless (walRepC a w) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> simp only [walRepC] <;> infer_instance

instance walUnpinC_timeless (a : WalA GF) (γnm : GName) (w : WalAbs) : Timeless (walUnpinC a γnm w) := by
  unfold walUnpinC; infer_instance

theorem walUnpinC_rest (a : WalA GF) (γnm : GName) (w : WalAbs) (k : WalFresh) (hk : w.fresh? = some k) :
    walUnpinC a γnm w ⊢ walRepC a w ∨ ∃ i : Nat, walUnnPE a i w := by
  unfold walUnpinC
  iintro (⟨-, Hc⟩ | ⟨%i, -, Hc, -⟩ | ⟨-, Hc⟩)
  · ileft; iexact Hc
  · ileft
    iapply (walRepC_restAt a w k hk).2
    iexists i; iexact Hc
  · iright; iexact Hc

/-- **The WAL fresh and not opened** (walBootF, 2026-12-09): at a fresh phase (`w.fresh? = some k`: no WAL, a WAL with
nothing saved, a pending birth), the store's quarter of the handle's one-shot unshot (S0 reshape R3) (`compSrvCrash.law`'s "not opened";
`wal.Create` shoots it) and (P-C6 point 1, ruled 2026-12-09 on #92) the area's crash token `walCrashTok a.W`, as the
closed arm holds it (ruling (A)): the store keeps it until `wal.Create`'s end lends it to the run's `srvWalKeep`. And one
of two phases, matching code's witness `walRWF` (walarm, approved by H7 2026-12-09):
(#92 D22 part 3, item 6, A1 step 5) In every phase, the generation's start fact of the WAL directory (`walPreOk`: a
lone history, or no WAL at the start), persistent, which `walBootF` takes from the crash and every crash of a fresh
state carries (`walPreOk_crash`):
- **unpinned** (code's `walRWF … none`, from `walBootF`): the WAL at rest `walRepC a w`, and three quarters of the
  restart pins' name `γk` at `walUnpinV` (code's `walRWF … none` holds the last quarter, which refutes a pinned or
  probed store: ledger "the fresh arm's probed phase", 2026-12-09); a restart witness of code's (`γk`'s half) is refuted
  by the three quarters (`walFreshK_pins`);
- **pinned** (code's `walRWF … (some (i, b, ic))`): three quarters of `γk` at `(i, [], b, ic)` (a half and a quarter;
  code holds the last quarter) and the pinned content `walFreshPin a i b ic w` (checked at `b = true`, renamed at
  `b = false`); a restart witness's half is refuted by the three quarters (`walFreshK_pins`). The pinned content is
  the WAL at rest too (`walFreshPin_rest`), so a crash in either phase returns `walRepC a w` (`walFreshK_rest`);
- **probed** (ledger "the fresh arm's probed phase", 2026-12-09; code's probe witness, `walExistF`'s first step to
  `wal.Discard`): three quarters of `γk` at `(i, [t], b, ic)`, the one-op history `[t]` a tag no `walRWF` names
  (its pins are at `[]`), and `walProbeC a i b ic t w`: at `b = true` the WAL at rest at the incarnation `i`
  (`walRestAt`), which code's `Exist`, `Unsaved` and `Discard` read at `i`; at `b = false` (**torn**, after `Unsaved`'s
  `false`/error, WT-1) the area D files at `(i, ic)`. `Create`'s rename (code's checked quarter at `[]`) and a restart
  witness are refuted. -/
def walFreshK (a : WalA GF) (γk γhw γnm γds : GName) (w : WalAbs) : IProp GF :=
  iprop(∃ k : WalFresh, ⌜w.fresh? = some k⌝ ∗ walHdlQ γhw ∗ WalFs.walCrashTok (W := a.W) ∗ walPreOk a ∗
    ((walUnpinC a γnm w ∗ ghostVar γk (1 : Qp).half walUnpinV ∗ ghostVar γk (1 : Qp).half.half walUnpinV) ∨
     (∃ (i : Nat) (b : Bool) (ic : w64 × w64), ghostVar γk (1 : Qp).half (i, ([] : WalHist), b, ic) ∗
       ghostVar γk (1 : Qp).half.half (i, ([] : WalHist), b, ic) ∗ walFreshPin a i b ic w ∗
       walNmC a γnm γds (i, ([] : WalHist), b, ic) w) ∨
     (∃ (i : Nat) (ic : w64 × w64) (b : Bool) (t : WalOp), ghostVar γk (1 : Qp).half (i, [t], b, ic) ∗
       ghostVar γk (1 : Qp).half.half (i, [t], b, ic) ∗ walProbeC a i b ic t w ∗ walNmC a γnm γds (i, [t], b, ic) w)))

instance walFreshK_timeless (a : WalA GF) (γk γhw γnm γds : GName) (w : WalAbs) :
    Timeless (walFreshK a γk γhw γnm γds w) := by
  unfold walFreshK; infer_instance

/-- (F12 T6) **The fresh arm refutes `Create`'s end** (the handle's one-shot unshot quarter against the shot). -/
theorem walFreshK_hdlS (a : WalA GF) (γk γhw γnm γds : GName) (w : WalAbs) (h : WalH GF) :
    walFreshK a γk γhw γnm γds w ∗ walHdlS γhw h ⊢ False := by
  unfold walFreshK
  iintro ⟨⟨%k, -, Hp, -, -⟩, #Hs⟩
  iapply walHdl_QS γhw h
  iframe Hp Hs

/-- (4(b), G3/P4, coordinator-E #84 7596960459) **`walRep` at the pins `v`**: `walRep h w`, its closed disjunct at
`v`'s incarnation, history and metadata (what `Close(.shared)` leaves, `v.dr = false`), its lent disjunct only while
`v.dr` (the first open's dropped phase). -/
def walRepPin (h : WalH GF) (v : Nat × WalHist × Bool × (w64 × w64)) : WalAbs → IProp GF
  | .made md (c :: H) m => letI := h.ext; letI := h.semOk; letI := h.has
      iprop((⌜v.2.2.1 = true⌝ ∗ walLentAt h md m) ∨
        (∃ σ : StorContents, ⌜v.2.2.1 = false⌝ ∗ walFilesK h.toWalA v.2.2.2.1 v.2.2.2.2 v.1 σ v.2.1 false ∗
          ⌜h.md = md ∧ md = walMetaEnc v.2.2.2.1 v.2.2.2.2 ∧ m = v.2.1.length ∧ c :: H = walReadsOf v.2.1⌝))
  | w => walRep h w

instance walRepPin_timeless (h : WalH GF) (v : Nat × WalHist × Bool × (w64 × w64)) (w : WalAbs) :
    Timeless (walRepPin h v w) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> unfold walRepPin <;> infer_instance

/-- The pinned form is `walRep`. -/
theorem walRepPin_rep (h : WalH GF) (v : Nat × WalHist × Bool × (w64 × w64)) (w : WalAbs) :
    walRepPin h v w ⊢ walRep h w := by
  letI := h.ext; letI := h.semOk; letI := h.has
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · unfold walRepPin; exact .rfl
  · unfold walRepPin; exact .rfl
  · unfold walRepPin walRep
    iintro (⟨-, Hl⟩ | ⟨%σ, -, HK, %hp⟩)
    · ileft; iexact Hl
    · iright; iexists v.1, σ, v.2.2.2.1, v.2.2.2.2, v.2.1
      iframe HK
      ipureintro; exact hp

/-- Off a saved WAL (`w` not `.made _ (_ :: _) _`) the pinned form is `walRep`. -/
theorem walRepPin_of_rep (h : WalH GF) (v : Nat × WalHist × Bool × (w64 × w64)) (w : WalAbs)
    (hw : ∀ md c H m, w ≠ .made md (c :: H) m) : walRep h w ⊢ walRepPin h v w := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · unfold walRepPin; exact .rfl
  · unfold walRepPin; exact .rfl
  · exact absurd rfl (hw md c H m)

/-- The lent WAL at pins whose drop flag is set. -/
theorem walRepPin_lent (h : WalH GF) (v : Nat × WalHist × Bool × (w64 × w64)) (md : WalMeta) (c : StorContents)
    (H : List StorContents) (m : Nat) (hv : v.2.2.1 = true) :
    walLentAt h md m ⊢ walRepPin h v (.made md (c :: H) m) := by
  unfold walRepPin
  iintro Hl; ileft; iframe Hl; ipureintro; exact hv

/-- (4(b), G3/P4, coordinator-E #84 7596960459) **The open arm's body**: at the final handle (`γhw2` shot at `h`)
`walRep h w`; before (the first open's handle, `γhw2` unshot) the store's half of the pins `γk` at `v` and `walRep` at
`v` (`walRepPin`), so the reopen's lens (`walStoreR_lentRe`) reads the files `Close` left at code's pins, as the first
open's reads the closed arm's. -/
def walRepK (γk γhw2 : GName) (h : WalH GF) (w : WalAbs) : IProp GF :=
  iprop((walHdlS γhw2 h ∗ walRep h w) ∨
    (∃ v : Nat × WalHist × Bool × (w64 × w64), ghostVar γk (1 : Qp).half v ∗ walRepPin h v w))

instance walRepK_timeless (γk γhw2 : GName) (h : WalH GF) (w : WalAbs) : Timeless (walRepK γk γhw2 h w) := by
  unfold walRepK; infer_instance

/-- The open arm's body is `walRep`. -/
theorem walRepK_rep (γk γhw2 : GName) (h : WalH GF) (w : WalAbs) : walRepK γk γhw2 h w ⊢ walRep h w := by
  unfold walRepK
  iintro (⟨-, Hr⟩ | ⟨%v, -, Hr⟩)
  · iexact Hr
  · iapply walRepPin_rep h v w $$ Hr

/-- At the final handle, `walRep` is the open arm's body. -/
theorem walRepK_of_S (γk γhw2 : GName) (h : WalH GF) (w : WalAbs) :
    walHdlS γhw2 h ∗ walRep h w ⊢ walRepK γk γhw2 h w := by
  unfold walRepK; iintro H; ileft; iexact H

/-- Before the final handle: the store's half of the pins and `walRep` at them. -/
theorem walRepK_pin (γk γhw2 : GName) (h : WalH GF) (w : WalAbs) (v : Nat × WalHist × Bool × (w64 × w64)) :
    ghostVar γk (1 : Qp).half v ∗ walRepPin h v w ⊢ walRepK γk γhw2 h w := by
  unfold walRepK; iintro ⟨Hk, Hr⟩; iright; iexists v; iframe Hk Hr

/-- **The restart's representation** (see the file header). -/
def walRepR (a : WalA GF) (γk γhw γhw2 γnm γds : GName) (w : WalAbs) : IProp GF :=
  iprop((∃ (iw : Nat) (Hs : WalHist) (dr : Bool) (ic : w64 × w64), ghostVar γk (1 : Qp).half (iw, Hs, dr, ic) ∗
      walClosedK a iw Hs dr ic w ∗ walHdlQ γhw ∗ walHdlQ γhw2) ∨
    (∃ h : WalH GF, walHdlCur γhw γhw2 h ∗ ⌜h.toWalA = a⌝ ∗ walRepK γk γhw2 h w) ∨
    (walFreshK a γk γhw γnm γds w ∗ walHdlQ γhw2))

instance walRepR_timeless (a : WalA GF) (γk γhw γhw2 γnm γds : GName) (w : WalAbs) :
    Timeless (walRepR a γk γhw γhw2 γnm γds w) := by
  unfold walRepR; infer_instance

/-- **The fresh arm refutes code's restart witness**: the restart pins' half against the unpinned arm's whole, or
against the pinned arm's three quarters. -/
theorem walFreshK_pins (a : WalA GF) (γk γhw γnm γds : GName) (w : WalAbs) (v : Nat × WalHist × Bool × (w64 × w64)) :
    ghostVar (GF := GF) γk (1 : Qp).half v ∗ walFreshK a γk γhw γnm γds w ⊢ False := by
  unfold walFreshK
  iintro ⟨Hk, ⟨%k, -, -, -, -, (⟨-, Hk2, Hk4⟩ | ⟨%i, %b, %ic, Hk2, Hk4, -⟩ | ⟨%i, %ic, %b, %t, Hk2, Hk4, -⟩)⟩⟩
  · icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    subst he
    ihave Hk1 := (ghostVar_split_half γk 1 _).2 $$ [Hk Hk2]
    · isplitl [Hk]
      · iexact Hk
      · iexact Hk2
    icases ghostVar_valid_2 γk _ _ _ _ $$ Hk1 Hk4 with %hq
    exact absurd hq.1 (Qp_one_add_not_le _)
  · icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    subst he
    ihave Hk1 := (ghostVar_split_half γk 1 _).2 $$ [Hk Hk2]
    · isplitl [Hk]
      · iexact Hk
      · iexact Hk2
    icases ghostVar_valid_2 γk _ _ _ _ $$ Hk1 Hk4 with %hq
    exact absurd hq.1 (Qp_one_add_not_le _)
  · icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    subst he
    ihave Hk1 := (ghostVar_split_half γk 1 _).2 $$ [Hk Hk2]
    · isplitl [Hk]
      · iexact Hk
      · iexact Hk2
    icases ghostVar_valid_2 γk _ _ _ _ $$ Hk1 Hk4 with %hq
    exact absurd hq.1 (Qp_one_add_not_le _)

/-- **The fresh arm refutes a chosen handle** (its quarter of the one-shot unshot). -/
theorem walFreshK_shot (a : WalA GF) (γk γhw γnm γds : GName) (w : WalAbs) (h : WalH GF) :
    walHdlS (GF := GF) γhw h ∗ walFreshK a γk γhw γnm γds w ⊢ False := by
  unfold walFreshK
  iintro ⟨#HS, ⟨%k, -, Hp, -, -⟩⟩
  iapply walHdl_QS γhw h
  iframe Hp HS

/-- **The pinned content is the WAL at rest**: checked, `walRepC a .none`; renamed, `walRepC`'s closed disjunct at
`made md [] 0` (`walDurFresh` has nothing saved). -/
theorem walFreshPin_rest (a : WalA GF) (i : Nat) (b : Bool) (ic : w64 × w64) (w : WalAbs)
    (h2 : b = true → ic.1 ≠ W64 2) :
    walFreshPin (GF := GF) a i b ic w ⊢ walRepC a w := by
  letI := a.ext; letI := a.semOk; letI := a.has
  cases b
  · simp only [walFreshPin]
    iintro ⟨%hw, Hd, #Hcl⟩
    subst hw
    unfold walRepC
    dsimp only
    isplitr
    · ipureintro; rfl
    ileft
    iexists i, walDurFresh (walMetaEnc ic.1 ic.2)
    iframe Hd Hcl
    ipureintro
    exact ⟨⟨rfl, rfl, ⟨ic.1, ic.2, rfl⟩, rfl, rfl⟩, rfl⟩
  · simp only [walFreshPin]
    iintro ⟨%o, Hd, %ho, Hcl⟩
    obtain ⟨hw, -, hns, -⟩ := ho
    rcases hw with rfl | ⟨md, d, rfl, rfl, hmd⟩
    · unfold walRepC
      dsimp only
      iexists i, o
      iframe Hd
      isplitr
      · ipureintro; exact hns
      icases Hcl with (%hn | #Hcl | ⟨%ht, #Hpl⟩)
      · ileft; ipureintro; exact hn
      · iright; iexact Hcl
      · exact absurd ht.1 (h2 rfl)
    · unfold walRepC
      dsimp only
      isplitr
      · ipureintro; rfl
      ileft
      icases Hcl with (%hn | Hcl | ⟨%ht, #Hpl⟩)
      · cases hn
      rotate_left
      · exact absurd ht.1 (h2 rfl)
      iexists i, d
      iframe Hcl
      isplitl [Hd]
      · iunfold WalFs.walDiskAtI; iexact Hd
      ipureintro; exact ⟨hns d rfl, hmd⟩

/-- (H7-tornstore, 2026-12-09; ledger "#92 H7-tornstore") **The pinned content is the WAL at rest, or `Discard`'s window**
(`walFreshPin_rest` without its premise): at the window's tags (`walWinTag`) the unnamed WAL with nothing saved at the
pin's incarnation, at a `.made` state (`walUnnTornAt`) or (#92 tornwin stage 2) at `.none` (`walUnnP`), whose crash is
`walNoneT` (`walUnnTornAt_crash`, `walNoneU_crash`), not `walRepC`. -/
theorem walFreshPin_restW (a : WalA GF) (i : Nat) (b : Bool) (ic : w64 × w64) (w : WalAbs) :
    walFreshPin (GF := GF) a i b ic w ⊢
      walRepC a w ∨ (∃ md : WalMeta, ⌜w = .made md [] 0⌝ ∗ walUnnTornAt a i md) ∨ walUnnPE a i w := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  cases b
  · iintro H
    ileft
    iapply walFreshPin_rest a i false ic w (fun h => by cases h) $$ H
  · simp only [walFreshPin]
    iintro ⟨%o, Hd, %ho, Hcl⟩
    obtain ⟨hw, -, hns, -⟩ := ho
    rcases hw with rfl | ⟨md, d, rfl, rfl, hmd⟩
    · icases Hcl with (%hn | #Hcl | ⟨%ht, #Hpl⟩)
      · ileft
        unfold walRepC
        dsimp only
        iexists i, o
        iframe Hd
        isplitr
        · ipureintro; exact hns
        ileft; ipureintro; exact hn
      · ileft
        unfold walRepC
        dsimp only
        iexists i, o
        iframe Hd
        isplitr
        · ipureintro; exact hns
        iright; iexact Hcl
      · iright; iright
        obtain ⟨-, -, d', hd', hn⟩ := ht
        subst hd'
        ihave Hd : WalFs.walDiskAtI a.dir i d' $$ [Hd]
        · iunfold WalFs.walDiskAtI; iexact Hd
        icases walUnnAt_of a i d' (hns d' rfl) hn $$ [Hd] with ⟨%id, %cid, Hu⟩
        · iframe Hd Hpl
        unfold walUnnPE walUnnP
        iexists id, cid
        iframe Hu
        ipureintro; rfl
    · icases Hcl with (%hn | #Hcl | ⟨%ht, #Hpl⟩)
      · cases hn
      · ileft
        unfold walRepC
        dsimp only
        isplitr
        · ipureintro; rfl
        ileft
        iexists i, d
        iframe Hcl
        isplitl [Hd]
        · iunfold WalFs.walDiskAtI; iexact Hd
        ipureintro; exact ⟨hns d rfl, hmd⟩
      · iright; ileft
        iexists md
        isplitr
        · ipureintro; rfl
        iunfold walUnnTornAt
        obtain ⟨-, -, d', hd', hn⟩ := ht
        cases hd'
        iexists d
        iframe Hpl
        isplitl [Hd]
        · iunfold WalFs.walDiskAtI; iexact Hd
        ipureintro; exact ⟨hns d rfl, hmd, hn⟩

/-- **The fresh arm's WAL at rest** (its crash is `walRepC`'s at rest): `walRepC a w` at a fresh phase, and the area's
crash token (P-C6 point 1), in either phase; (H7-tornstore) or, at the checked pin's window tag, `Discard`'s window on a
torn WAL (`walUnnTornAt`, crash `walUnnTornAt_crash`); (#92 tornwin stage 2) or, at `.none`, the unnamed WAL a crash in
the window left (`walUnnPE`: the unpinned arm's third disjunct, the probe and the pins at `ic.1 = 2`). -/
theorem walFreshK_rest (a : WalA GF) (γk γhw γnm γds : GName) (w : WalAbs) :
    walFreshK (GF := GF) a γk γhw γnm γds w ⊢
      ∃ k : WalFresh, ⌜w.fresh? = some k⌝ ∗
        (walRepC a w ∨ (∃ (i : Nat) (md : WalMeta), ⌜w = .made md [] 0⌝ ∗ walUnnTornAt a i md) ∨
          ∃ i : Nat, walUnnPE a i w) ∗
        WalFs.walCrashTok (W := a.W) := by
  unfold walFreshK
  iintro ⟨%k, %hk, -, Ht, -, (⟨Hc, -, -⟩ | ⟨%i, %b, %ic, -, -, Hc, -⟩ | ⟨%i, %ic, %b, %t, -, -, Hc, -⟩)⟩
  · iexists k
    iframe Ht
    isplitr
    · ipureintro; exact hk
    icases walUnpinC_rest a γnm w k hk $$ Hc with (Hc | Hc)
    · ileft; iexact Hc
    · iright; iright; iexact Hc
  · iexists k
    iframe Ht
    isplitr
    · ipureintro; exact hk
    icases walFreshPin_restW a i b ic w $$ Hc with (Hc | ⟨%md, Hc⟩ | Hc)
    · ileft; iexact Hc
    · iright; ileft; iexists i, md; iexact Hc
    · iright; iright; iexists i; iexact Hc
  · iexists k
    iframe Ht
    isplitr
    · ipureintro; exact hk
    icases walProbeC_restU a i b ic t w $$ Hc with (Hc | Hc)
    · ileft
      iapply (walRepC_restAt a w k hk).2
      iexists i; iexact Hc
    · iright; iright; iexists i; iapply walUnnPT_E; iexact Hc

/-- **The restart's phase**: the abstract state and the pins (any two phases are ordered: the lens's own updates
say what moves). -/
structure WalRPh where
  w : WalAbs
  iw : Nat
  Hs : WalHist
  dr : Bool
  ic : w64 × w64

instance : LE WalRPh := ⟨fun _ _ => True⟩

instance : Std.IsPreorder WalRPh where
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

/-- **Code's witness at the phase `o`**: the caller's half of the abstract state, code's half of the pins and of the
handle's one-shot. -/
def walRW (γw γk γhw γhw2 : GName) (o : WalRPh) : IProp GF :=
  iprop(ghostVar γw (1 : Qp).half o.w ∗ ghostVar γk (1 : Qp).half (o.iw, o.Hs, o.dr, o.ic) ∗ walHdlP γhw ∗
    walHdlP γhw2)

/-- **Code's witness at the fresh phase** (walarm, 2026-12-09; the fresh counterpart of `walRW`, what `wal.Create`'s
store step consumes): code's half of the abstract state at a fresh phase `w` (`w.fresh? = some k`) and code's half of
the handle's one-shot, unshot; and, at a pinned phase `p = some (i, b, ic)`, code's quarter of the restart pins' name
`γk` at `(i, [], b, ic)` (the store's fresh arm holds the other three quarters there, so no restart witness of code's,
a half, can meet it). The phases:
- `p = none` (from `walBootF` on): no pin; the store's fresh arm owns `γk` whole and the WAL at rest (`walRepC a w`).
- `p = some (i, true, ic)`, at `w = .none` or an unnamed `.made md [] 0` (`walCheckedW`): **checked** (`Create` may run): the store's directory fragment at the
  incarnation `i` holds no WAL or `Exist`'s `false` view (`wal.ExistFalseOk`), from `Exist`'s `false` or `Discard`'s
  rename (`bootstrap.go:76-101`), or at a first start with no WAL.
- `p = some (i, false, (id, cid))`, at `w = .made (walMetaEnc id cid) [] 0`: **renamed** (`Create`'s rename committed,
  its end update pending): the store holds the fresh WAL `walDurFresh` at the incarnation `i`, clean.
`Create`'s end update shoots the one-shot with code's half, the store's quarter and the run's keep slot's quarter
(`walHdl_shootQ`, S0 reshape R3), and the witness becomes the open arm's
(`walHdlS`, code's half of `γw`). -/
def walRWF (γw γk γhw γhw2 : GName) (w : WalAbs) (p : Option (Nat × Bool × (w64 × w64))) : IProp GF :=
  iprop(ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ walHdlP γhw2 ∗ ⌜∃ k : WalFresh, w.fresh? = some k⌝ ∗
    match p with
    | none => ghostVar γk (1 : Qp).half.half walUnpinV
    | some (i, b, ic) => ghostVar γk (1 : Qp).half.half (i, ([] : WalHist), b, ic))

/-- The lent rows at the phase `o`. -/
def walClosedRows (a : WalA GF) (o : WalRPh) : IProp GF := walClosedK a o.iw o.Hs o.dr o.ic o.w

/-- **Allocating the restart's store** from the closed state at the generation's start (any mask): the store, code's
witness at the closed state's pins, and code's `walFilesH`; and this generation's birth mark `walBornG` at a new name
(the image's store is born), one of the two points that mint it. (S0 reshape R3) The handle's one-shot goes three
ways: code's half (in `walRW`), the store's closed arm's quarter, and the run's keep slot's quarter (`walHdlQ γhw`, out). -/
theorem walStoreR_alloc (a : WalA GF) (tok : IProp GF) (E : CoPset) (md : WalMeta) (c : StorContents)
    (H : List StorContents) (m : Nat) :
    walClosedC a (.made md (c :: H) m) ∗ WalFs.walCrashTok (W := a.W) ⊢ |={E}=> ∃ (γw γk γhw γhw2 γnm γds : GName) (iw : Nat) (Hs : WalHist) (ic : w64 × w64),
      walStore (L := hG.goose_localGS) walStoreN γw (walRepR a γk γhw γhw2 γnm γds) tok ∗
      walRW γw γk γhw γhw2 ⟨.made md (c :: H) m, iw, Hs, false, ic⟩ ∗ walFilesH a ∗ (∃ γbn, walBornG γbn) ∗
      walHdlQ γhw ∗ walHdlQ γhw2 := by
  iintro Hc
  icases walClosedC_split a md c H m $$ Hc with ⟨%iw, %Hs, %ic, HK, Hh⟩
  imod ghostVar_alloc (GF := GF) (WalAbs.made md (c :: H) m) with ⟨%γw, Hw⟩
  imod ghostVar_alloc (GF := GF) (iw, Hs, false, ic) with ⟨%γk, Hk⟩
  imod walHdl_allocQ (GF := GF) with ⟨%γhw, Hp2, Hp1, Hq⟩
  imod walHdl_allocQ (GF := GF) with ⟨%γhw2, Hr2, Hr1, Hrq⟩
  imod walBornG_alloc (GF := GF) with ⟨%γbn, #Hbn⟩
  imod walNoNamedG_alloc (GF := GF) with ⟨%γnm, -⟩
  imod walRmNot_alloc (GF := GF) with ⟨%γds, -⟩
  icases (ghostVar_split_half γw 1 _).1 $$ Hw with ⟨Hw1, Hw2⟩
  icases (ghostVar_split_half γk 1 _).1 $$ Hk with ⟨Hk1, Hk2⟩
  imod inv_alloc walStoreN E iprop((∃ w : WalAbs, ghostVar γw (1 : Qp).half w ∗ walRepR a γk γhw γhw2 γnm γds w) ∨
      crashed ∗ tok) $$ [Hw1 Hk1 HK Hp1 Hr1] with Hinv
  · inext; ileft; iexists (WalAbs.made md (c :: H) m)
    iframe Hw1
    unfold walRepR
    ileft
    iexists iw, Hs, false, ic
    iframe Hk1 HK Hp1 Hr1
  imodintro
  iexists γw, γk, γhw, γhw2, γnm, γds, iw, Hs, ic
  unfold walStore walRW
  iframe Hinv Hh Hw2 Hk2 Hp2 Hq Hr2 Hrq
  iexists γbn
  iexact Hbn


/-- (#92 H7-gnm) **The unpinned content at `walBootF`**: the boot's content and the unminted mark give the unpinned
arm and the tie: the first disjunct's fact `P`, or, on a durably named blank WAL, the mark minted. -/
theorem walUnpinC_mint (a : WalA GF) (γnm : GName) (w : WalAbs) (P : Prop) (E : CoPset) :
    ((walRepC a w ∗ ⌜P⌝) ∨
      (∃ i : Nat, (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walNamed a.dir i) ∗
        walRestAt a i w ∗ ⌜∃ md, w = .made md [] 0⌝) ∨
      ((∃ i : Nat, walUnnPE a i w) ∗ ⌜P⌝)) ∗ walNoNamedG γnm ⊢
      |={E}=> walUnpinC a γnm w ∗ (⌜P⌝ ∨ ∃ i : Nat, walNamedMark γnm i) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨Hc, Hnn⟩
  icases Hc with (⟨Hc, %hP⟩ | ⟨%i, #Hn, Hc, %hm⟩ | ⟨Hc, %hP⟩)
  · imodintro
    isplitl [Hc Hnn]
    · unfold walUnpinC; ileft; iframe Hnn Hc
    · ileft; ipureintro; exact hP
  rotate_right
  · imodintro
    isplitl [Hc Hnn]
    · unfold walUnpinC; iright; iright; iframe Hnn Hc
    · ileft; ipureintro; exact hP
  · imod walNoNamedG_mint γnm i $$ Hnn with #Hm
    imodintro
    isplitl [Hc]
    · unfold walUnpinC; iright; ileft; iexists i
      isplitr
      · unfold walMintedAt; iframe Hm Hn
      iframe Hc; ipureintro; exact hm
    · iright; iexists i; iexact Hm

/-- **walBootF: allocating the WAL store at a fresh WAL** (2026-12-09, a theorem): the WAL at rest at a fresh phase
and the store's payload `Q w` give the store over `walRepR a γk γhw γnm ∗ Q` in its fresh arm (`walFreshK`), the caller's
half of the abstract state, and code's half of the handle's one-shot (which `wal.Create` shoots with the store's quarter and the slot's): code's
witness `walRWF … w none`, the unpinned phase. (P-C6 point 1) The area's crash token goes into the fresh arm.
(#92 H7-gnm, 2026-12-09, fix (A)) It allocates the store's named mark `γnm` and, on a durably named blank WAL (the
input's second disjunct: `walRepCF`'s named arm or area D's files), mints it; the output's tie is the first disjunct's
fact `P` or the mark. (F12 T6, F2) It allocates the generation's backend-removed flag `γds`, unshot, for the member
invariant. (S0 reshape R3) The handle's one-shot goes three ways: code's half (in `walRWF`), the fresh arm's quarter, and
the run's keep slot's quarter (`walHdlQ γhw`, out). (#92 tornwin stage 2) The input's third disjunct, the unnamed WAL at
`.none` a crash in `wal.Discard`'s window left (`walUnnP`), goes to the unpinned arm's third disjunct, unminted.
(#92 D22 part 3, item 6, A1 step 5) The generation's start fact `walPreOk` goes into the fresh arm. -/
theorem walBootF (a : WalA GF) (Q : WalAbs → IProp GF) (tok : IProp GF) (E : CoPset) (w : WalAbs) (k : WalFresh)
    (hk : w.fresh? = some k) (P : Prop) :
    ((walRepC a w ∗ ⌜P⌝) ∨
      (∃ i : Nat, (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walNamed a.dir i) ∗
        walRestAt a i w ∗ ⌜∃ md, w = .made md [] 0⌝) ∨
      ((∃ i : Nat, walUnnPE a i w) ∗ ⌜P⌝)) ∗
      WalFs.walCrashTok (W := a.W) ∗ walPreOk a ∗ Q w ⊢ |={E}=> ∃ (γw γk γhw γhw2 γnm γds : GName),
      walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ Q w)) tok ∗
      walRWF γw γk γhw γhw2 w none ∗ (⌜P⌝ ∨ ∃ i : Nat, walNamedMark γnm i) ∗ walRmNot γds ∗ walHdlQ γhw ∗
      walHdlQ γhw2 := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨Hc, Ht, #Hpo, HQ⟩
  imod ghostVar_alloc (GF := GF) w with ⟨%γw, Hw⟩
  imod ghostVar_alloc (GF := GF) walUnpinV with ⟨%γk, Hk⟩
  imod walHdl_allocQ (GF := GF) with ⟨%γhw, Hp2, Hp1, Hq⟩
  imod walHdl_allocQ (GF := GF) with ⟨%γhw2, Hr2, Hr1, Hrq⟩
  imod walNoNamedG_alloc (GF := GF) with ⟨%γnm, Hnn⟩
  imod walRmNot_alloc (GF := GF) with ⟨%γds, Hrn⟩
  imod walUnpinC_mint a γnm w P E $$ [Hc Hnn] with ⟨Hc, Htie⟩
  · iframe Hc Hnn
  icases (ghostVar_split_half γw 1 _).1 $$ Hw with ⟨Hw1, Hw2⟩
  icases (ghostVar_split_half γk 1 _).1 $$ Hk with ⟨Hk2, Hk⟩
  icases (ghostVar_split_half γk (1 : Qp).half _).1 $$ Hk with ⟨Hk4, Hkc⟩
  imod inv_alloc walStoreN E iprop((∃ w : WalAbs, ghostVar γw (1 : Qp).half w ∗
      iprop(walRepR a γk γhw γhw2 γnm γds w ∗ Q w)) ∨ crashed ∗ tok) $$ [Hw1 Hk2 Hk4 Hc Hp1 HQ Ht Hr1] with Hinv
  · inext; ileft; iexists w
    iframe Hw1 HQ
    unfold walRepR
    iright; iright
    iframe Hr1
    unfold walFreshK
    iexists k
    iframe Hp1 Ht Hpo
    isplitr
    · ipureintro; exact hk
    ileft
    iframe Hc Hk2 Hk4
  imodintro
  iexists γw, γk, γhw, γhw2, γnm, γds
  unfold walStore walRWF
  iframe Hinv Hw2 Hp2 Hkc Htie Hrn Hq Hr2 Hrq
  ipureintro; exact ⟨k, hk⟩

/-- **The lent rows with the store's extra body** `X` (round 2: the store's representation is
`walRepR a γk γhw γnm w ∗ X w`, e.g. `compKeepX`'s lifecycle half `compWalLife`), at the phase's abstract state. -/
def walClosedRowsX (a : WalA GF) (X : WalAbs → IProp GF) (o : WalRPh) : IProp GF :=
  iprop(walClosedRows a o ∗ X o.w)

/-- **The extra body survives the restart's abstract change** (only the drop record moves the abstract state, to
`walAbsDrop Hs w`; the other ops keep it). -/
def walDropStable (X : WalAbs → IProp GF) : Prop := ∀ (Hs : WalHist) (w : WalAbs), X w ⊢ X (walAbsDrop Hs w)

theorem walDropStable_true : walDropStable (GF := GF) (fun _ => iprop(True)) := fun _ _ => by
  iintro -; itrivial

/-- (4(b) R6-3, ledger 2026-12-10 "`bootRestartS.kept`: the extra body survives the case (B) close") **The extra body
survives a born WAL's growth** (catch-up's case (B) `Close(.shared)` moves the store's abstract state to the closed
history's reads, synced to its end: `walStoreR_closeMove`'s `hX2`). -/
def walGrowStable (X : WalAbs → IProp GF) : Prop :=
  ∀ (md : WalMeta) (H : List StorContents) (m : Nat) (H' : List StorContents) (m' : Nat),
    (WalAbs.made md H m).born → H <+: H' → m ≤ m' → X (.made md H m) ⊢ X (.made md H' m')

theorem walGrowStable_true : walGrowStable (GF := GF) (fun _ => iprop(True)) := fun _ _ _ _ _ _ _ _ => by
  iintro -; itrivial

/-- (4(b) G5) A history's abstract reads are a prefix of an extension's. -/
theorem walReadsOf_append_prefix (A T : WalHist) : walReadsOf A <+: walReadsOf (A ++ T) := by
  have h := walReadsOf_take (A ++ T) A.length
  rw [List.take_left] at h
  rw [h]; exact List.take_prefix _ _

/-- (4(b) G5, `lensA_storeR`'s `hX2`) **The extra body grows from the dropped closed state to any extension of the
restart's history**: the dropped state is the restart history's reads (`walReadsOf_restartHist`), a prefix of the
extension's, born (its last read, `σ`, is not the fresh contents). -/
theorem walGrowStable_restart (X : WalAbs → IProp GF) (hXg : walGrowStable X) {Hs : WalHist} {σ : StorContents}
    (hne : Hs ≠ []) (hσ : walRead Hs = some σ) (hfr : σ ≠ EtcdGrove.walFresh) (md : WalMeta) (T : WalHist) :
    X (walAbsDrop Hs (.made md (walReadsOf Hs) Hs.length)) ⊢
      X (.made md (walReadsOf (walRestartHist Hs ++ T)) (walRestartHist Hs ++ T).length) := by
  have hd : walAbsDrop Hs (.made md (walReadsOf Hs) Hs.length) =
      .made md (walReadsOf (walRestartHist Hs)) Hs.length := by
    simp only [walAbsDrop, walReadsOf_restartHist hne hσ]
  rw [hd]
  have hpos : 0 < Hs.length := List.length_pos_iff.mpr hne
  apply hXg
  · refine ⟨σ, ?_, hfr⟩
    have hlen : Hs.length ≤ (walRestartHist Hs).length := walRestartHist_length_ge Hs
    have hget : (walReadsOf (walRestartHist Hs))[Hs.length - 1]? = some σ := by
      rw [walReadsOf_getElem?, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), Nat.sub_add_cancel hpos,
        walRestartHist_take, hσ]
      rfl
    apply List.mem_iff_getElem?.mpr
    refine ⟨Hs.length - 1, ?_⟩
    rw [List.getElem?_take, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), hget]
  · exact walReadsOf_append_prefix _ _
  · have := walRestartHist_length_ge Hs
    simp only [List.length_append]; omega

/-- **The store gives B4-R's lens** (`srvFilesLent`) over the phases `WalRPh`: opened with code's witness at `o`
(the token refuting the crashed arm, code's one-shot half the open arm), the rows at `o` (with the extra body `X o.w`)
out; put back at any `o'`, the store's and code's halves updated together. -/
theorem walStoreR_lent (a : WalA GF) (X : WalAbs → IProp GF) [hX : ∀ w, Timeless (X w)]
    (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) [Timeless tok] :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ⊢
      srvFilesLent walStoreN (walRW γw γk γhw γhw2) (walClosedRowsX a X) (fun _ => iprop(True)) := by
  iintro #Hinv
  unfold srvFilesLent
  imodintro
  iintro %E %o %hE Hw Hnc
  iunfold walRW at Hw
  icases Hw with ⟨Hw, Hk, Hp, Hp2⟩
  unfold walStore
  dsimp only
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w, Hw', Hrep, HX⟩ | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases ghostVar_agree γw _ _ _ _ $$ Hw Hw' with %hw
  subst hw
  unfold walRepR
  icases Hrep with (⟨%iw, %Hs, %dr, %ic, Hk', HK, Hp', Hq2⟩ | ⟨%h, Hcur, -, -⟩ | ⟨Hf, -⟩)
  rotate_left
  · iexfalso; unfold walHdlCur
    icases Hcur with (⟨#Hs, -⟩ | ⟨%h0, #Hs, -⟩)
    · iapply walHdl_PS $$ [Hp Hs]; iframe Hp Hs
    · iapply walHdl_PS $$ [Hp Hs]; iframe Hp Hs
  · iexfalso; iapply walFreshK_pins a γk γhw γnm γds _ _ $$ [Hk Hf]; iframe Hk Hf
  icases ghostVar_agree γk _ _ _ _ $$ Hk Hk' with %hk
  simp only [Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hk
  imodintro
  iframe Hnc
  isplitl [HK HX]
  · unfold walClosedRowsX walClosedRows; iframe HK HX
  isplitr
  · inext; imodintro; ipureintro; trivial
  iintro %o' - HK -
  iunfold walClosedRowsX at HK
  icases HK with ⟨HK, HX⟩
  imod ghostVar_update_halves o'.w γw _ _ $$ Hw Hw' with ⟨Hw, Hw'⟩
  imod ghostVar_update_halves (o'.iw, o'.Hs, o'.dr, o'.ic) γk _ _ $$ Hk Hk' with ⟨Hk, Hk'⟩
  imod Hclose $$ [Hw' Hk' HK Hp' Hq2 HX] with -
  · inext; ileft; iexists o'.w
    iframe Hw' HX
    ileft
    iexists o'.iw, o'.Hs, o'.dr, o'.ic
    iframe Hk' Hp' Hq2
    iunfold walClosedRows at HK
    iexact HK
  imodintro
  unfold walRW
  iframe Hw Hk Hp Hp2

/-- (4(b) G3) **The closed rows' facts** at a closed phase with no drop record written: the files' facts at the
read history and the abstract state's pins. -/
theorem walClosedRows_facts (a : WalA GF) (o : WalRPh) (md : WalMeta) (c : StorContents) (H : List StorContents)
    (m : Nat) (ho : o.w = .made md (c :: H) m) (hdr : o.dr = false) :
    walClosedRows a o ⊢ walClosedRows a o ∗
      ⌜∃ (d : WalDur) (σ0 : StorContents), walFilesFactsC o.ic.1 o.ic.2 σ0 o.Hs d ∧ md = walMetaEnc o.ic.1 o.ic.2 ∧
        m = o.Hs.length ∧ c :: H = walReadsOf o.Hs⌝ := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walClosedRows
  rcases o with ⟨w, iw, Hs, dr, ic⟩
  simp only at ho hdr ⊢
  subst ho hdr
  simp only [walClosedK, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨%d, %σ', Hd, Hn, Hsy, Ht, %hf⟩
  isplitl
  · iexists d, σ'
    iframe Hd Hn Hsy Ht
    ipureintro; exact hf
  ipureintro
  exact ⟨d, σ', hf.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩

/-- (4(b) G3) **The store's closed facts, read with code's witness** (the lens opened and closed at the same phase):
what `bootRestartG.lensA_storeR` takes as Lean facts (`hHf`, `hX2`'s inputs). -/
theorem walStoreR_closedFacts (a : WalA GF) (X : WalAbs → IProp GF) [hX : ∀ w, Timeless (X w)]
    (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) [Timeless tok] (o : WalRPh) (md : WalMeta)
    (c : StorContents) (H : List StorContents) (m : Nat) (ho : o.w = .made md (c :: H) m) (hdr : o.dr = false)
    (E : CoPset) (hE : (↑walStoreN : CoPset) ⊆ E) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
      walRW γw γk γhw γhw2 o ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ⊢
    |={E}=> walRW γw γk γhw γhw2 o ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      ⌜∃ (d : WalDur) (σ0 : StorContents), walFilesFactsC o.ic.1 o.ic.2 σ0 o.Hs d ∧ md = walMetaEnc o.ic.1 o.ic.2 ∧
        m = o.Hs.length ∧ c :: H = walReadsOf o.Hs⌝ := by
  iintro ⟨Hst, Hw, Hnc⟩
  ihave #Hl := walStoreR_lent a X γw γk γhw γhw2 γnm γds tok $$ Hst
  iunfold srvFilesLent at Hl
  imod Hl $$ %E %o %hE Hw Hnc with ⟨Hnc, HR, HP, Hback⟩
  iunfold walClosedRowsX at HR
  icases HR with ⟨HK, HX⟩
  icases walClosedRows_facts a o md c H m ho hdr $$ HK with ⟨HK, %hf⟩
  imod Hback $$ %o %(show o ≤ o from trivial) [HK HX] HP with Hw
  · iunfold walClosedRowsX; iframe HK HX
  imodintro
  iframe Hw Hnc
  ipureintro; exact hf

/-- (S0 reshape R3) **A lens with a frame beside the witness**: the witness `Wt o ∗ F` (`F` carried through
untouched). -/
theorem srvFilesLent_frameW {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (F : IProp GF) :
    srvFilesLent Nk Wt RowsT RowsP ⊢ srvFilesLent Nk (fun o => iprop(Wt o ∗ F)) RowsT RowsP := by
  unfold srvFilesLent
  iintro #Hl
  imodintro
  iintro %E %o %hE ⟨Hw, HF⟩ Hnc
  imod Hl $$ %E %o %hE Hw Hnc with ⟨Hnc, HR, HP, Hback⟩
  imodintro
  iframe Hnc HR HP
  iintro %o' %ho HR' HP'
  imod Hback $$ %o' %ho HR' HP' with Hw
  imodintro
  dsimp only
  iframe Hw HF

/-- (S0 reshape R3) **Code's restart witness with the run's keep slot's quarter** of the handle's one-shot: what the
handle step (`walStoreR_handle`) shoots with the store's closed arm's quarter; the restart lens's witness
(`walStoreR_lentQ`, `bootRestartG.lens_storeR`). -/
def walRWQ (γw γk γhw γhw2 : GName) (o : WalRPh) : IProp GF := iprop(walRW γw γk γhw γhw2 o ∗ walHdlQ γhw)

/-- (S0 reshape R3) **`walStoreR_lent` at the witness `walRWQ`** (the slot's quarter carried through). -/
theorem walStoreR_lentQ (a : WalA GF) (X : WalAbs → IProp GF) [hX : ∀ w, Timeless (X w)]
    (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) [Timeless tok] :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ⊢
      srvFilesLent walStoreN (walRWQ γw γk γhw γhw2) (walClosedRowsX a X) (fun _ => iprop(True)) :=
  (walStoreR_lent a X γw γk γhw γhw2 γnm γds tok).trans
    (srvFilesLent_frameW walStoreN (walRW γw γk γhw γhw2) (walClosedRowsX a X) (fun _ => iprop(True)) (walHdlQ γhw))

/-- (4(b), H1/P4, coordinator-E #84 7596960459) **Code's witness for catch-up's reopen** at the closed phase `o` of the
first open's handle `h` (after `Close(.shared)`): code's half of the abstract state and of the pins at `o`, the first
one-shot's shot at `h`, code's half of the second one-shot and the slot's quarter of it (unshot). -/
def walRWQ2 (γw γk γhw γhw2 : GName) (h : WalH GF) (o : WalRPh) : IProp GF :=
  iprop(ghostVar γw (1 : Qp).half o.w ∗ ghostVar γk (1 : Qp).half (o.iw, o.Hs, o.dr, o.ic) ∗ walHdlS γhw h ∗
    walHdlP γhw2 ∗ walHdlQ γhw2)

/-- (4(b), H1/P4) **The reopen's lent rows** at the phase `o`: the open arm's body at `h` at `o`'s pins (`walRepPin`:
at `o.dr = false` the files `Close` left), with the store's extra body. -/
def walClosedRowsH (h : WalH GF) (X : WalAbs → IProp GF) (o : WalRPh) : IProp GF :=
  iprop(walRepPin h (o.iw, o.Hs, o.dr, o.ic) o.w ∗ X o.w)

/-- (4(b), H1, coordinator-E #84 7595595651; P4, 7596960459) **The store lends the closed files of the open handle
`h`** (catch-up's reopen, bootstrap.go:812-817: after `Close(.shared)` the open arm's body is at its closed pinned
disjunct), as `walStoreR_lentQ` lends the closed arm's, to `openWALFromSnapshot.wp_filesLentG`, at the witness
`walRWQ2`. -/
theorem walStoreR_lentRe (a : WalA GF) (X : WalAbs → IProp GF) [hX : ∀ w, Timeless (X w)]
    (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) [Timeless tok] (h : WalH GF) (ha : h.toWalA = a) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ⊢
      srvFilesLent walStoreN (walRWQ2 γw γk γhw γhw2 h) (walClosedRowsH h X) (fun _ => iprop(True)) := by
  iintro #Hinv
  unfold srvFilesLent
  imodintro
  iintro %E %o %hE Hw Hnc
  iunfold walRWQ2 at Hw
  icases Hw with ⟨Hw, Hk, #HS, Hp2, Hq2⟩
  unfold walStore
  dsimp only
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w, Hw', Hrep, HX⟩ | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases ghostVar_agree γw _ _ _ _ $$ Hw Hw' with %hw
  subst hw
  unfold walRepR
  icases Hrep with (⟨%iw, %Hs, %dr, %ic, -, -, Hq, -⟩ | ⟨%h1, Hcur, %ha1, Hrk⟩ | ⟨Hf, -⟩)
  · iexfalso; iapply walHdl_QS $$ [Hq HS]; iframe Hq HS
  rotate_left
  · iexfalso; iapply walFreshK_hdlS a γk γhw γnm γds _ h $$ [Hf HS]; iframe Hf HS
  unfold walHdlCur
  icases Hcur with (⟨#HS1, Hq2s⟩ | ⟨%h0, -, #HS2⟩)
  rotate_left
  · iexfalso; iapply walHdl_PS $$ [Hp2 HS2]; iframe Hp2 HS2
  icases walHdl_SS γhw h h1 (ha.trans ha1.symm) $$ [HS HS1] with %e
  · iframe HS HS1
  subst e
  unfold walRepK
  icases Hrk with (⟨#HS2, -⟩ | ⟨%v, Hk', Hr⟩)
  · iexfalso; iapply walHdl_PS $$ [Hp2 HS2]; iframe Hp2 HS2
  icases ghostVar_agree γk _ _ _ _ $$ Hk Hk' with %hk
  subst hk
  imodintro
  iframe Hnc
  isplitl [Hr HX]
  · unfold walClosedRowsH; iframe Hr HX
  isplitr
  · inext; imodintro; ipureintro; trivial
  iintro %o' - HR -
  iunfold walClosedRowsH at HR
  icases HR with ⟨Hr, HX⟩
  imod ghostVar_update_halves o'.w γw _ _ $$ Hw Hw' with ⟨Hw, Hw'⟩
  imod ghostVar_update_halves (o'.iw, o'.Hs, o'.dr, o'.ic) γk _ _ $$ Hk Hk' with ⟨Hk, Hk'⟩
  imod Hclose $$ [Hw' Hk' Hr Hq2s HX] with -
  · inext; ileft; iexists o'.w
    iframe Hw' HX
    iright; ileft
    iexists h
    isplitl [Hq2s]
    · ileft; iframe HS Hq2s
    isplitr
    · ipureintro; exact ha
    iright; iexists (o'.iw, o'.Hs, o'.dr, o'.ic)
    iframe Hk' Hr
  imodintro
  unfold walRWQ2
  iframe Hw Hk HS Hp2 Hq2

/-- **A lens fact framed**: rows that hold the WAL (`walRowUnl`) still do with a frame `F` beside them. -/
theorem walRowUnl_frame {Ph : Type} (R F : Ph → IProp GF) (a : WalA GF) (iw : Nat) (P : WalDur → Prop) (o : Ph)
    (h : walRowUnl R a iw P o) : walRowUnl (fun o => iprop(R o ∗ F o)) a iw P o := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowUnl at h ⊢
  dsimp only
  iintro ⟨HR, HF⟩
  ihave ⟨%d, Hd, %hd, Hback⟩ := h $$ HR
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact hd
  iintro %u Hd
  ihave HR := Hback $$ %u Hd
  iframe HR HF

/-- **The drop's lens fact framed**: the frame `F` is carried from `o` to `o'` by `hF`. -/
theorem walRowDrop_frame {Ph : Type} (R F : Ph → IProp GF) (a : WalA GF) (iw : Nat) (Hs : WalHist) (o o' : Ph)
    (h : walRowDrop R a iw Hs o o') (hF : F o ⊢ F o') : walRowDrop (fun o => iprop(R o ∗ F o)) a iw Hs o o' := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowDrop at h ⊢
  dsimp only
  iintro ⟨HR, HF⟩
  ihave ⟨%d, Hd, %hd, Hback⟩ := h $$ HR
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact hd
  isplit
  · iintro Hd
    icases Hback with ⟨Hl, -⟩
    ihave HR := Hl $$ Hd
    iframe HR HF
  · iintro Hd
    icases Hback with ⟨-, Hr⟩
    ihave HR := Hr $$ Hd
    ihave HF := hF $$ HF
    iframe HR HF

/-! ## The lenses -/

/-- **The closed rows hold the WAL** at the pinned incarnation, with the files' facts (`walRowUnl`). -/
theorem walClosedRows_unl (a : WalA GF) (o : WalRPh) :
    walRowUnl (walClosedRows a) a o.iw
      (fun d => ∃ σ : StorContents,
        walFilesFactsC o.ic.1 o.ic.2 σ (if o.dr then walRestartHist o.Hs else o.Hs) d) o := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowUnl walClosedRows
  rcases o with ⟨w, iw, Hs, dr, ic⟩
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walClosedK]; iintro H; iexfalso; iexact H
  · simp only [walClosedK]; iintro H; iexfalso; iexact H
  simp only [walClosedK]
  iintro ⟨%d, %σ, Hd, Hn, #Hsy, Ht, %hf⟩
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact ⟨σ, hf.1⟩
  iintro %u Hd
  iexists { d with unl := u }, σ
  iframe Hd Hn Hsy Ht
  ipureintro; exact hf

/-- **The closed rows' lens with the read pinned** (undropped, the read `σ` of the history): the facts at the pinned
member and cluster and at `σ`, nothing purged (B4-R's composites read these). -/
theorem walClosedRows_unlF (a : WalA GF) (o : WalRPh) (σ : StorContents) (hdr : o.dr = false)
    (hσ : walRead o.Hs = some σ) :
    walRowUnl (walClosedRows a) a o.iw
      (fun d => walFilesFactsC o.ic.1 o.ic.2 σ o.Hs d ∧ d.cut = 0 ∧ d.pur = 0) o := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowUnl walClosedRows
  rcases o with ⟨w, iw, Hs, dr, ic⟩
  simp only at hdr hσ ⊢
  subst hdr
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walClosedK]; iintro H; iexfalso; iexact H
  · simp only [walClosedK]; iintro H; iexfalso; iexact H
  simp only [walClosedK, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨%d, %σ', Hd, Hn, #Hsy, Ht, %hf⟩
  have he : σ' = σ := Option.some.inj (hf.1.2.1.symm.trans hσ)
  subst he
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1⟩
  iintro %u Hd
  iexists { d with unl := u }, σ'
  iframe Hd Hn Hsy Ht
  ipureintro; exact hf

/-- The facts the lens reads give `ReadAll`'s monotone commits. -/
theorem walClosedRows_mono {id cid : w64} {Hs : WalHist} {d : WalDur}
    (h : ∃ σ : StorContents, walFilesFactsC id cid σ Hs d) :
    walCommitMono (d.H.map WalOpG.toM) := by
  obtain ⟨σ, h⟩ := h
  exact walFilesFactsC_commitMono h

/-- The phase after the drop record. -/
abbrev WalRPh.drop (o : WalRPh) : WalRPh := ⟨walAbsDrop o.Hs o.w, o.iw, o.Hs, true, o.ic⟩

/-- **The drop record's lens** (`walRowDrop`), from the undropped closed rows to the dropped ones at the
abstract state `walAbsDrop`. -/
theorem walClosedRows_drop (a : WalA GF) (o : WalRPh) (hdr : o.dr = false) :
    walRowDrop (walClosedRows a) a o.iw o.Hs o o.drop := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowDrop walClosedRows WalRPh.drop
  rcases o with ⟨w, iw, Hs, dr, ic⟩
  simp only at hdr
  subst hdr
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walClosedK]; iintro H; iexfalso; iexact H
  · simp only [walClosedK]; iintro H; iexfalso; iexact H
  simp only [walClosedK, walAbsDrop]
  iintro ⟨%d, %σ, Hd, #Hn, #Hsy, Ht, %hf⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hf
  obtain ⟨hfc, hcut, hpur, hmd, hm, hab⟩ := hf
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact ⟨hfc.2.2.2.2.2.2.1, hfc.1⟩
  isplit
  · iintro Hd
    iexists d, σ
    iframe Hd Hn Hsy Ht
    ipureintro
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hfc, hcut, hpur, hmd, hm, hab⟩
  · iintro Hd
    have hne : Hs ≠ [] := by
      intro he; subst he; simp [walReadsOf] at hab
    have hab' : (if walNeedsDrop Hs then (c :: H) ++ (c :: H).getLast?.toList else c :: H) =
        walReadsOf (walRestartHist Hs) := by
      rw [hab]; exact (walReadsOf_restartHist hne hfc.2.1).symm
    have hfc' := walFilesFactsC_restartHist hfc (walSrvHist_dropOps hfc.1) (d' := { d with H := d.H ++ walDropOps (walPendDrop Hs) })
      rfl hfc.2.2.2.2.2.2.1 (walEntsSized_dropOps hfc.2.2.2.2.2.2.2 _)
    cases hb : walNeedsDrop Hs <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.cons_append] at hab' ⊢ <;>
      iexists { d with H := d.H ++ walDropOps (walPendDrop Hs) }, σ <;>
      iframe Hd Hn Hsy Ht <;>
      ipureintro <;>
      simp only [↓reduceIte] <;>
      exact ⟨hfc', hcut, hpur, hmd, hm, hab'⟩

/-- `walClosedRows_unl` with the extra body. -/
theorem walClosedRowsX_unl (a : WalA GF) (X : WalAbs → IProp GF) (o : WalRPh) :
    walRowUnl (walClosedRowsX a X) a o.iw
      (fun d => ∃ σ : StorContents,
        walFilesFactsC o.ic.1 o.ic.2 σ (if o.dr then walRestartHist o.Hs else o.Hs) d) o :=
  walRowUnl_frame (walClosedRows a) (fun o => X o.w) a o.iw _ o (walClosedRows_unl a o)

/-- `walClosedRows_unlF` with the extra body. -/
theorem walClosedRowsX_unlF (a : WalA GF) (X : WalAbs → IProp GF) (o : WalRPh) (σ : StorContents)
    (hdr : o.dr = false) (hσ : walRead o.Hs = some σ) :
    walRowUnl (walClosedRowsX a X) a o.iw
      (fun d => walFilesFactsC o.ic.1 o.ic.2 σ o.Hs d ∧ d.cut = 0 ∧ d.pur = 0) o :=
  walRowUnl_frame (walClosedRows a) (fun o => X o.w) a o.iw _ o (walClosedRows_unlF a o σ hdr hσ)

/-- `walClosedRows_drop` with the extra body, carried by its drop law. -/
theorem walClosedRowsX_drop (a : WalA GF) (X : WalAbs → IProp GF) (hX : walDropStable X) (o : WalRPh)
    (hdr : o.dr = false) :
    walRowDrop (walClosedRowsX a X) a o.iw o.Hs o o.drop :=
  walRowDrop_frame (walClosedRows a) (fun o => X o.w) a o.iw o.Hs o o.drop (walClosedRows_drop a o hdr)
    (hX o.Hs o.w)

/-- (4(b) steps 5-6, A3) **The closed phase after catch-up's `Close(.shared)`** of the first open's handle `h`:
the WAL at the history `Hs2` closed (`walReadsOf Hs2 = c2 :: H2`), synced to its end, not dropped. -/
abbrev WalRPh.closedAt (o : WalRPh) (md : WalMeta) (Hs2 : WalHist) (c2 : StorContents) (H2 : List StorContents) :
    WalRPh := ⟨.made md (c2 :: H2) Hs2.length, o.iw, Hs2, false, o.ic⟩

/-- (4(b) steps 5-6, A3, ledger 2026-12-10 "4(b) run 6") **The open arm's lent body moves to its closed pinned
disjunct after `Close(.shared)`** (catch-up's case (B), bootstrap.go:812-817): with the files `Close` left at the
history `Hs2` (`walFilesK … false`, built by the caller from code's `walHistH`), code's halves of the abstract state
(at the dropped phase `o.drop`) and of the pins (at `o`, dropped), the store's open arm at `h` (first handle,
`γhw2` unshot) moves both to the closed phase `o.closedAt md Hs2 c2 H2`, and code's witness becomes `walRWQ2`, what
`walStoreR_lentRe` lends for the reopen. The store's extra body moves by `hX2`. -/
theorem walStoreR_closeMove (a : WalA GF) (X : WalAbs → IProp GF) [hX : ∀ w, Timeless (X w)]
    (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) [Timeless tok] (h : WalH GF) (ha : h.toWalA = a)
    (o : WalRPh) (md : WalMeta) (σ2 : StorContents) (Hs2 : WalHist) (c2 : StorContents) (H2 : List StorContents)
    (hmd : h.md = md ∧ md = walMetaEnc o.ic.1 o.ic.2) (hr : c2 :: H2 = walReadsOf Hs2)
    (hX2 : X o.drop.w ⊢ X (o.closedAt md Hs2 c2 H2).w) (E : CoPset) (hE : (↑walStoreN : CoPset) ⊆ E) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walHdlS γhw h ∗
      ghostVar γw (1 : Qp).half o.drop.w ∗ ghostVar γk (1 : Qp).half (o.iw, o.Hs, true, o.ic) ∗
      walHdlP γhw2 ∗ walHdlQ γhw2 ∗ walFilesK a o.ic.1 o.ic.2 o.iw σ2 Hs2 false ⊢
      |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
        walRWQ2 γw γk γhw γhw2 h (o.closedAt md Hs2 c2 H2) := by
  iintro ⟨#Hinv, Hnc, #HS, Hw, Hk, Hp2, Hq2, HK⟩
  unfold walStore
  dsimp only
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w, Hw', Hrep, HX⟩ | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases ghostVar_agree γw _ _ _ _ $$ Hw Hw' with %hw
  subst hw
  unfold walRepR
  icases Hrep with (⟨%iw, %Hs, %dr, %ic, -, -, Hq, -⟩ | ⟨%h1, Hcur, %ha1, Hrk⟩ | ⟨Hf, -⟩)
  · iexfalso; iapply walHdl_QS $$ [Hq HS]; iframe Hq HS
  rotate_left
  · iexfalso; iapply walFreshK_hdlS a γk γhw γnm γds _ h $$ [Hf HS]; iframe Hf HS
  unfold walHdlCur
  icases Hcur with (⟨#HS1, Hq2s⟩ | ⟨%h0, -, #HS2⟩)
  rotate_left
  · iexfalso; iapply walHdl_PS $$ [Hp2 HS2]; iframe Hp2 HS2
  icases walHdl_SS γhw h h1 (ha.trans ha1.symm) $$ [HS HS1] with %e
  · iframe HS HS1
  subst e
  unfold walRepK
  icases Hrk with (⟨#HS2, -⟩ | ⟨%v, Hk', -⟩)
  · iexfalso; iapply walHdl_PS $$ [Hp2 HS2]; iframe Hp2 HS2
  icases ghostVar_agree γk _ _ _ _ $$ Hk Hk' with %hk
  subst hk
  ihave HX := hX2 $$ HX
  imod ghostVar_update_halves (o.closedAt md Hs2 c2 H2).w γw _ _ $$ Hw Hw' with ⟨Hw, Hw'⟩
  imod ghostVar_update_halves (o.iw, Hs2, false, o.ic) γk _ _ $$ Hk Hk' with ⟨Hk, Hk'⟩
  imod Hclose $$ [Hw' Hk' HK Hq2s HX] with -
  · inext; ileft; iexists (o.closedAt md Hs2 c2 H2).w
    iframe Hw' HX
    iright; ileft
    iexists h
    isplitl [Hq2s]
    · ileft; iframe HS Hq2s
    isplitr
    · ipureintro; exact ha
    iright; iexists (o.iw, Hs2, false, o.ic)
    iframe Hk'
    unfold walRepPin
    iright; iexists σ2
    isplitr
    · ipureintro; rfl
    rw [ha]
    iframe HK
    ipureintro; exact ⟨hmd.1, hmd.2, rfl, hr⟩
  imodintro
  iframe Hnc
  unfold walRWQ2
  iframe Hw Hk HS Hp2 Hq2

/-- (4(b) A3, run 14) **No drop pending, no drop record**: a history the restart's drop leaves alone has none
pending. -/
theorem walPendDrop_none_of_restartHist {Hs : WalHist} (hnd : walRestartHist Hs = Hs) : walPendDrop Hs = none := by
  unfold walRestartHist at hnd; unfold walPendDrop
  split
  · next hb =>
    simp only [hb, ↓reduceIte] at hnd
    have := congrArg List.length hnd
    simp at this
  · rfl

/-- (4(b) G4) **A history needing no drop leaves the abstract state's drop unchanged** (case (A)'s settle at catch-up's
history, `walRestartPostRA_settle`'s `ho'`; case (B)'s `o.closedAt`). -/
theorem walNeedsDrop_false_of_restartHist {Hs : WalHist} (hnd : walRestartHist Hs = Hs) : walNeedsDrop Hs = false := by
  unfold walRestartHist at hnd
  cases hb : walNeedsDrop Hs
  · rfl
  · simp only [hb, ↓reduceIte] at hnd
    have := congrArg List.length hnd
    simp at this

theorem walAbsDrop_of_restartHist {Hs : WalHist} (hnd : walRestartHist Hs = Hs) (w : WalAbs) :
    walAbsDrop Hs w = w := by
  have hb := walNeedsDrop_false_of_restartHist hnd
  cases w with
  | none => rfl
  | made md H m => simp only [walAbsDrop, hb, Bool.false_eq_true, ↓reduceIte]

/-- (4(b) A3, run 14; catch-up's reopen, `lensA_storeR`'s `reopenK`) **The reopen's rows hold the WAL**
(`walRowUnl`, the twin of `walClosedRows_unlF`): at a closed undropped phase `o`, the open arm's body at `h`
pinned closed (`walRepPin`'s second disjunct, `walStoreR_closeMove`) holds the files `Close` left, with their facts
at `o`'s read. -/
theorem walClosedRowsH_unlF (h : WalH GF) (X : WalAbs → IProp GF) (a : WalA GF) (ha : h.toWalA = a) (o : WalRPh)
    (md : WalMeta) (c : StorContents) (H : List StorContents) (m : Nat) (ho : o.w = .made md (c :: H) m)
    (σ : StorContents) (hdr : o.dr = false) (hσ : walRead o.Hs = some σ) :
    walRowUnl (walClosedRowsH h X) a o.iw
      (fun d => walFilesFactsC o.ic.1 o.ic.2 σ o.Hs d ∧ d.cut = 0 ∧ d.pur = 0) o := by
  subst ha
  letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W
  unfold walRowUnl walClosedRowsH
  rcases o with ⟨w, iw, Hs, dr, ic⟩
  simp only at ho hdr hσ ⊢
  subst ho hdr
  simp only [walRepPin]
  iintro ⟨(⟨%hdt, -⟩ | ⟨%σ', %-, HK, %hp⟩), HX⟩
  · exact absurd hdt Bool.false_ne_true
  unfold walFilesK
  icases HK with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hf
  have he : σ' = σ := Option.some.inj (hf.1.2.1.symm.trans hσ)
  subst he
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact hf
  iintro %u Hd
  iframe HX
  iright
  iexists σ'
  isplitr
  · ipureintro; trivial
  isplitl [Hd]
  · iexists { d with unl := u }
    iframe Hd Hn Hsy
    ipureintro; exact hf
  ipureintro; exact hp

/-- (4(b) A3, run 14; catch-up's reopen) **The reopen's drop writes nothing** (`walRowDrop` from `o` to itself): the
history `Close` left has no drop pending (`walRestartHist o.Hs = o.Hs`, `catchUpRes_restartHist`), so the drop
record's commit puts the files back unchanged. -/
theorem walClosedRowsH_drop0 (h : WalH GF) (X : WalAbs → IProp GF) (a : WalA GF) (ha : h.toWalA = a) (o : WalRPh)
    (md : WalMeta) (c : StorContents) (H : List StorContents) (m : Nat) (ho : o.w = .made md (c :: H) m)
    (hdr : o.dr = false) (hnd : walRestartHist o.Hs = o.Hs) :
    walRowDrop (walClosedRowsH h X) a o.iw o.Hs o o := by
  subst ha
  letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W
  have hpd := walPendDrop_none_of_restartHist hnd
  unfold walRowDrop walClosedRowsH
  rcases o with ⟨w, iw, Hs, dr, ic⟩
  simp only at ho hdr hpd ⊢
  subst ho hdr
  rw [hpd]
  simp only [walRepPin, walDropOps, List.append_nil]
  iintro ⟨(⟨%hdt, -⟩ | ⟨%σ', %-, HK, %hp⟩), HX⟩
  · exact absurd hdt Bool.false_ne_true
  unfold walFilesK
  icases HK with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hf
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact ⟨hf.1.2.2.2.2.2.2.1, hf.1.1⟩
  isplit <;>
  · iintro Hd
    iframe HX
    iright
    iexists σ'
    isplitr
    · ipureintro; trivial
    isplitl [Hd]
    · iexists d
      iframe Hd Hn Hsy
      ipureintro; exact hf
    ipureintro; exact hp

end rep

end Robust
end EtcdGrove
end Perennial
