/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4's WAL restart; branch `robust-m4-wal/2026-12-09`, not for landing).** The WAL store during
a restart: from the closed saved WAL a crash leaves (the disjunct n4b adds to `walRep`'s non-empty arm, locally
`walClosedC`) to the open handle (`walRep h`), through `wal.Open`, `ReadAll`, `Repair` and `RecordSnapshotDrop`.

- `walRepR a γk γhw`: the restart's representation. Closed (`walClosedK`, at the incarnation `iw` and history `Hs`
  pinned by `γk`, `dr` whether the drop record is written; the lock token and the half call permission are code's,
  `walFilesH`), or open (`walRep h` at the handle `h` chosen by the one-shot `γhw`). Timeless.
- `walStoreR_alloc`: a store over it from the closed state.
- `walStoreR_lent`: the store gives B4-R's lens `srvFilesLent walStoreN (walRW …) (walClosedRows a) (fun _ => True)`
  over the phase `WalRPh` (the abstract state with the pins), so B4-R's lent forms apply.
- `walClosedRows_unl`, `walClosedRows_drop`: the lenses (`walRowUnl`, `walRowDrop`).
- The drop moves the abstract state by `walAbsDrop Hs` (one op appended, its contents the last ones, when the read left
  a drop pending; `m` unchanged: the drop record is not synced in the store).
- `walStoreR_handle`: the closed→open step (`bootstrap.walHandleStepK.law`), after which the store is
  `walStore walStoreN γw (walRep h) tok` (`inv_iff`, the one-shot refuting the closed arm).

Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalStoreCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalOpenLent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalDropLent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CrashCoreLaws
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

theorem walHistAbs_restartHist {Hs : WalHist} {c : StorContents} {H : List StorContents}
    (h : walHistAbs Hs (c :: H)) :
    walHistAbs (walRestartHist Hs)
      (if walNeedsDrop Hs then (c :: H) ++ (c :: H).getLast?.toList else c :: H) := by
  have hrd := walRead_restartHist Hs
  cases hd : walNeedsDrop Hs
  · simp only [walRestartHist, hd, Bool.false_eq_true, ↓reduceIte]; exact h
  simp only [walRestartHist, hd, ↓reduceIte] at hrd ⊢
  obtain ⟨hl, hr⟩ := h
  have hL : (c :: H).getLast?.toList.length = 1 := by simp
  refine ⟨?_, ?_⟩
  · rw [List.length_append, List.length_append, hL, hl, List.length_singleton]
  intro j h1 h2
  simp only [List.length_append, List.length_singleton] at h2
  rcases Nat.lt_or_ge j (Hs.length + 1) with hj | hj
  · rw [List.take_append_of_le_length (by omega), hr j h1 (by omega),
      List.getElem?_append_left (by omega)]
  · have hjj : j = Hs.length + 1 := by omega
    subst hjj
    have hlast := hr Hs.length (by simp only [List.length_cons] at hl; omega) (Nat.le_refl _)
    rw [List.take_of_length_le (Nat.le_refl _)] at hlast
    rw [List.take_of_length_le (by simp), hrd, hlast, Nat.add_sub_cancel,
      List.getElem?_append_right (Nat.le_of_eq hl), ← hl, Nat.sub_self, List.getLast?_eq_getElem?]
    simp

/-- `walHistOk` survives the drop record. -/
theorem walHistOk_restartHist {Hs : WalHist} (h : walHistOk Hs) : walHistOk (walRestartHist Hs) := by
  have hall := h Hs.length (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_refl _)] at hall
  obtain ⟨hcl, hmo, hix⟩ := hall
  intro j hj
  cases hd : walNeedsDrop Hs
  · simp only [walRestartHist, hd, Bool.false_eq_true, ↓reduceIte] at hj ⊢; exact h j hj
  have e : Hs ++ [WalOpG.drop (walLastHS Hs)] = walRestartHist Hs := by
    simp [walRestartHist, hd]
  simp only [walRestartHist, hd, ↓reduceIte, List.length_append, List.length_singleton] at hj ⊢
  rcases Nat.lt_or_ge j (Hs.length + 1) with hj' | hj'
  · rw [List.take_append_of_le_length (by omega)]
    exact h j (by omega)
  · have hjj : j = Hs.length + 1 := by omega
    subst hjj
    rw [List.take_of_length_le (by simp), e]
    exact ⟨(walCommitLe_restartHist Hs).2 hcl, walCommitMono_restartHist hmo, walIdxLe_restartHist.2 hix⟩

theorem walRestartHist_length_ge (Hs : WalHist) : Hs.length ≤ (walRestartHist Hs).length := by
  unfold walRestartHist; split <;> simp

end pure

/-! ## The handle's one-shot, in halves -/

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The handle's key type (`walHKey`). -/
abbrev WalHKeyT := Loc × (GName × GName × Nat) × List w8 × GName

/-- **The restart's handle not chosen yet**, a half (code's and the store's closed arm's). -/
def walHdlP (γ : GName) : IProp GF := dghostVar γ (DFrac.own (1 : Qp).half) (none : Option WalHKeyT)

/-- **The restart's handle is `h`** (persistent). -/
def walHdlS (γ : GName) (h : WalH GF) : IProp GF := dghostVar γ DFrac.discard (some (walHKey h))

instance walHdlS_persistent (γ : GName) (h : WalH GF) : Persistent (walHdlS (GF := GF) γ h) := by
  unfold walHdlS; infer_instance

instance walHdlP_timeless (γ : GName) : Timeless (walHdlP (GF := GF) γ) := by
  unfold walHdlP; infer_instance

instance walHdlS_timeless (γ : GName) (h : WalH GF) : Timeless (walHdlS (GF := GF) γ h) := by
  unfold walHdlS; infer_instance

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

end ghost

/-! ## The closed state and the restart's representation -/

section rep
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The closed saved WAL a crash leaves** (a local copy of the disjunct n4b adds to `walRep`'s non-empty arm and
`walRepC`'s saved arm, #92 7557804750, with `walFilesC` unfolded), **plus `d.cut = 0 ∧ d.pur = 0`**, which
`walFilesC` does not carry and the open handle needs (`walHistH`, `walFilesK`): a gap of the disjunct, reported.
`walClosedC_files` forgets it. Only the non-empty arm (`made md [] m` is not a restart). -/
def walClosedC (a : WalA GF) : WalAbs → IProp GF
  | .made md (c :: H) m => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ (i : Nat) (d : WalDur) (σ : StorContents) (id cid : w64) (Hs : WalHist),
        WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗ walFilesH a ∗
        ⌜walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0 ∧ md = walMetaEnc id cid ∧ m = Hs.length ∧
          walHistAbs Hs (c :: H) ∧ walHistOk Hs⌝)
  | _ => iprop(False)

/-- The local copy is the proposed disjunct and the two facts. -/
theorem walClosedC_files (a : WalA GF) (md : WalMeta) (c : StorContents) (H : List StorContents) (m : Nat) :
    walClosedC a (.made md (c :: H) m) ⊢
      ∃ (Hs : WalHist) (σ : StorContents) (id cid : w64), walFilesC a id cid σ Hs true ∗
        ⌜md = walMetaEnc id cid ∧ m = Hs.length ∧ walHistAbs Hs (c :: H) ∧ walHistOk Hs⌝ := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [walClosedC]
  iintro ⟨%i, %d, %σ, %id, %cid, %Hs, Hd, Hn, Hh, %hf⟩
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, -, -, hmd, hm, hab, hok⟩ := hf
  iexists Hs, σ, id, cid
  unfold walFilesH
  icases Hh with ⟨Hu, Hc⟩
  isplitl [Hd Hn Hu Hc]
  · unfold walFilesC
    iexists i, d
    iframe Hd Hn Hu Hc
    ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7, fun _ => h8⟩
  · ipureintro; exact ⟨hmd, hm, hab, hok⟩

/-- **The gap between n4b's closed state and the restart's, as one statement** (NOT true of today's `walRepC`, whose
saved arm's `walFilesC` lacks `d.cut = 0 ∧ d.pur = 0` and `walHistOk Hs`; true once the saved arm carries them,
which n4b is adding: `walFilesC_crash` leaves `cut ≤ min pur _` and a WAL the server opened has `pur = 0`,
`walHistH`). The synced mark `walSyncedLb … |Hs|` is the third missing fact; the closed→open step takes it as a premise
(`walStoreR_handle`'s `hsy`), so it is not needed here. -/
abbrev walRepC_closed.law (a : WalA GF) : Prop :=
  ∀ (md : WalMeta) (c : StorContents) (H : List StorContents) (m : Nat),
    walRepC a (.made md (c :: H) m) ⊢ walClosedC a (.made md (c :: H) m)

/-- `walRepC`'s saved arm gives the restart's closed state, under the gap's statement. -/
theorem walClosedC_of_walRepC (a : WalA GF) (hlaw : walRepC_closed.law a) (md : WalMeta) (c : StorContents)
    (H : List StorContents) (m : Nat) :
    walRepC a (.made md (c :: H) m) ⊢ walClosedC a (.made md (c :: H) m) :=
  hlaw md c H m

/-- **The closed WAL during the restart** (the store's): at the pinned incarnation `iw` and read history `Hs`, the
durable state named, its facts at `Hs` or, once the drop record is written (`dr`), at `walRestartHist Hs`; the
abstract history against the same, its mark `|Hs|`. `walClosedC` less code's `walFilesH`, the incarnation pinned. -/
def walClosedK (a : WalA GF) (iw : Nat) (Hs : WalHist) (dr : Bool) (ic : w64 × w64) : WalAbs → IProp GF
  | .made md (c :: H) m => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ (d : WalDur) (σ : StorContents),
        WalFs.walDiskAtI a.dir iw d ∗ WalFs.walNamed a.dir iw ∗
        ⌜walFilesFactsC ic.1 ic.2 σ (if dr then walRestartHist Hs else Hs) d ∧ d.cut = 0 ∧ d.pur = 0 ∧
          md = walMetaEnc ic.1 ic.2 ∧ m = Hs.length ∧
          walHistAbs (if dr then walRestartHist Hs else Hs) (c :: H) ∧
          walHistOk (if dr then walRestartHist Hs else Hs)⌝)
  | _ => iprop(False)

instance walClosedK_timeless (a : WalA GF) (iw : Nat) (Hs : WalHist) (dr : Bool) (ic : w64 × w64) (w : WalAbs) :
    Timeless (walClosedK a iw Hs dr ic w) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> unfold walClosedK <;> infer_instance

/-- The closed state at a generation's start splits into the store's part and code's. -/
theorem walClosedC_split (a : WalA GF) (md : WalMeta) (c : StorContents) (H : List StorContents) (m : Nat) :
    walClosedC a (.made md (c :: H) m) ⊢
      ∃ (iw : Nat) (Hs : WalHist) (ic : w64 × w64), walClosedK a iw Hs false ic (.made md (c :: H) m) ∗
        walFilesH a := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [walClosedC, walClosedK]
  iintro ⟨%i, %d, %σ, %id, %cid, %Hs, Hd, Hn, Hh, %hf⟩
  iexists i, Hs, (id, cid)
  iframe Hh
  iexists d, σ
  iframe Hd Hn
  ipureintro
  simpa using hf

/-- **The restart's representation** (see the file header). -/
def walRepR (a : WalA GF) (γk γhw : GName) (w : WalAbs) : IProp GF :=
  iprop((∃ (iw : Nat) (Hs : WalHist) (dr : Bool) (ic : w64 × w64), ghostVar γk (1 : Qp).half (iw, Hs, dr, ic) ∗
      walClosedK a iw Hs dr ic w ∗ walHdlP γhw) ∨
    (∃ h : WalH GF, walHdlS γhw h ∗ ⌜h.toWalA = a⌝ ∗ walRep h w))

instance walRepR_timeless (a : WalA GF) (γk γhw : GName) (w : WalAbs) : Timeless (walRepR a γk γhw w) := by
  unfold walRepR; infer_instance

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
def walRW (γw γk γhw : GName) (o : WalRPh) : IProp GF :=
  iprop(ghostVar γw (1 : Qp).half o.w ∗ ghostVar γk (1 : Qp).half (o.iw, o.Hs, o.dr, o.ic) ∗ walHdlP γhw)

/-- The lent rows at the phase `o`. -/
def walClosedRows (a : WalA GF) (o : WalRPh) : IProp GF := walClosedK a o.iw o.Hs o.dr o.ic o.w

/-- **Allocating the restart's store** from the closed state at the generation's start (any mask): the store, code's
witness at the closed state's pins, and code's `walFilesH`. -/
theorem walStoreR_alloc (a : WalA GF) (tok : IProp GF) (E : CoPset) (md : WalMeta) (c : StorContents)
    (H : List StorContents) (m : Nat) :
    walClosedC a (.made md (c :: H) m) ⊢ |={E}=> ∃ (γw γk γhw : GName) (iw : Nat) (Hs : WalHist) (ic : w64 × w64),
      walStore (L := hG.goose_localGS) walStoreN γw (walRepR a γk γhw) tok ∗
      walRW γw γk γhw ⟨.made md (c :: H) m, iw, Hs, false, ic⟩ ∗ walFilesH a := by
  iintro Hc
  icases walClosedC_split a md c H m $$ Hc with ⟨%iw, %Hs, %ic, HK, Hh⟩
  imod ghostVar_alloc (GF := GF) (WalAbs.made md (c :: H) m) with ⟨%γw, Hw⟩
  imod ghostVar_alloc (GF := GF) (iw, Hs, false, ic) with ⟨%γk, Hk⟩
  imod walHdl_alloc (GF := GF) with ⟨%γhw, Hp1, Hp2⟩
  icases (ghostVar_split_half γw 1 _).1 $$ Hw with ⟨Hw1, Hw2⟩
  icases (ghostVar_split_half γk 1 _).1 $$ Hk with ⟨Hk1, Hk2⟩
  imod inv_alloc walStoreN E iprop((∃ w : WalAbs, ghostVar γw (1 : Qp).half w ∗ walRepR a γk γhw w) ∨
      crashed ∗ tok) $$ [Hw1 Hk1 HK Hp1] with Hinv
  · inext; ileft; iexists (WalAbs.made md (c :: H) m)
    iframe Hw1
    unfold walRepR
    ileft
    iexists iw, Hs, false, ic
    iframe Hk1 HK Hp1
  imodintro
  iexists γw, γk, γhw, iw, Hs, ic
  unfold walStore walRW
  iframe Hinv Hh Hw2 Hk2 Hp2

/-- **The store gives B4-R's lens** (`srvFilesLent`) over the phases `WalRPh`: opened with code's witness at `o`
(the token refuting the crashed arm, code's one-shot half the open arm), the rows at `o` out; put back at any `o'`,
the store's and code's halves updated together. -/
theorem walStoreR_lent (a : WalA GF) (γw γk γhw : GName) (tok : IProp GF) [Timeless tok] :
    walStore (L := hG.goose_localGS) walStoreN γw (walRepR a γk γhw) tok ⊢
      srvFilesLent walStoreN (walRW γw γk γhw) (walClosedRows a) (fun _ => iprop(True)) := by
  iintro #Hinv
  unfold srvFilesLent
  imodintro
  iintro %E %o %hE Hw Hnc
  iunfold walRW at Hw
  icases Hw with ⟨Hw, Hk, Hp⟩
  unfold walStore
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w, Hw', Hrep⟩ | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases ghostVar_agree γw _ _ _ _ $$ Hw Hw' with %hw
  subst hw
  unfold walRepR
  icases Hrep with (⟨%iw, %Hs, %dr, %ic, Hk', HK, Hp'⟩ | ⟨%h, #Hs, -, -⟩)
  rotate_left
  · iexfalso; iapply walHdl_PS $$ [Hp Hs]; iframe Hp Hs
  icases ghostVar_agree γk _ _ _ _ $$ Hk Hk' with %hk
  simp only [Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hk
  imodintro
  iframe Hnc
  isplitl [HK]
  · unfold walClosedRows; iexact HK
  isplitr
  · inext; imodintro; ipureintro; trivial
  iintro %o' -  HK -
  imod ghostVar_update_halves o'.w γw _ _ $$ Hw Hw' with ⟨Hw, Hw'⟩
  imod ghostVar_update_halves (o'.iw, o'.Hs, o'.dr, o'.ic) γk _ _ $$ Hk Hk' with ⟨Hk, Hk'⟩
  imod Hclose $$ [Hw' Hk' HK Hp'] with -
  · inext; ileft; iexists o'.w
    iframe Hw'
    ileft
    iexists o'.iw, o'.Hs, o'.dr, o'.ic
    iframe Hk' Hp'
    iunfold walClosedRows at HK
    iexact HK
  imodintro
  unfold walRW
  iframe Hw Hk Hp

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
  iintro ⟨%d, %σ, Hd, Hn, %hf⟩
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact ⟨σ, hf.1⟩
  iintro %u Hd
  iexists { d with unl := u }, σ
  iframe Hd Hn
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
  iintro ⟨%d, %σ', Hd, Hn, %hf⟩
  have he : σ' = σ := Option.some.inj (hf.1.2.1.symm.trans hσ)
  subst he
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1⟩
  iintro %u Hd
  iexists { d with unl := u }, σ'
  iframe Hd Hn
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
  iintro ⟨%d, %σ, Hd, #Hn, %hf⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hf
  obtain ⟨hfc, hcut, hpur, hmd, hm, hab, hok⟩ := hf
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact ⟨hfc.2.2.2.2.2.2.1, hfc.1⟩
  isplit
  · iintro Hd
    iexists d, σ
    iframe Hd Hn
    ipureintro
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hfc, hcut, hpur, hmd, hm, hab, hok⟩
  · iintro Hd
    have hab' := walHistAbs_restartHist hab
    have hok' := walHistOk_restartHist hok
    have hfc' := walFilesFactsC_restartHist hfc (walSrvHist_dropOps hfc.1) (d' := { d with H := d.H ++ walDropOps (walPendDrop Hs) })
      rfl hfc.2.2.2.2.2.2.1 (walEntsSized_dropOps hfc.2.2.2.2.2.2.2 _)
    cases hb : walNeedsDrop Hs <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.cons_append, walClosedK] at hab' ⊢ <;>
      iexists { d with H := d.H ++ walDropOps (walPendDrop Hs) }, σ <;>
      iframe Hd Hn <;>
      ipureintro <;>
      simp only [↓reduceIte] <;>
      exact ⟨hfc', hcut, hpur, hmd, hm, hab', hok'⟩

end rep

end Robust
end EtcdGrove
end Perennial
