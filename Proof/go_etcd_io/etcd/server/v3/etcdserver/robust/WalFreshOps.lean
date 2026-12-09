/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M1's WAL component; H7-discard, 2026-12-09).** The WAL store's first-start steps on a WAL a
crashed earlier attempt left (`bootstrap.go:76-101` at etcd `94728676f`: `Exist`, and on `true` `Unsaved`, then
`Discard` or, WT-1, the `haveWAL` path to `Fatal`), served from the store's fresh arm (`walFreshK`) in its **probed**
phase (ledger "the fresh arm's probed phase", 2026-12-09):

- `walRWP`: code's probe witness, its half of the abstract state and of the handle's one-shot, and its quarter of the
  restart pins' name `γk` at the probed value `(i, [t], b, ic)` (`b = true` probed, `b = false` torn).
- `walStoreF_probe`: from code's unpinned witness (`walRWF … none`, whose quarter at `walUnpinV` finds the store
  unpinned), the store moves to the probed phase at the incarnation its WAL at rest holds (`walRestAt`), so that code
  can name it to `Exist`, `Unsaved` and `Discard` (the generation running, `notCrashed`; area D's view raised to named).
- `wal.ValidSnapshotEntries.tornLawF.law`: an OPEN law (a hypothesis, never an axiom), the fresh store's analogue of
  `tornLawL.law`: at area D's files `ValidSnapshotEntries` returns only index-0 snapshot pairs.

Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalCreateOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalOpenLent
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries
public import Proof.go_etcd_io.etcd.server.v3.storage.WalAreaFresh
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeft
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalStoreCrash

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc WalFs go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.etcdserver

section probe
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **Code's probe witness** at the probed phase `(i, b, ic)` (`walFreshK`'s third arm): code's half of the abstract
state at a fresh phase `w` and of the handle's one-shot, unshot, and its quarter of `γk` at `(i, [t], b, ic)` (some tag
`t`). -/
def walRWP (γw γk γhw : GName) (w : WalAbs) (i : Nat) (b : Bool) (ic : w64 × w64) : IProp GF :=
  iprop(ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ ⌜∃ k : WalFresh, w.fresh? = some k⌝ ∗
    ∃ t : WalOp, ghostVar γk (1 : Qp).half.half (i, [t], b, ic))

instance walRWP_timeless (γw γk γhw : GName) (w : WalAbs) (i : Nat) (b : Bool) (ic : w64 × w64) :
    Timeless (walRWP (GF := GF) γw γk γhw w i b ic) := by
  unfold walRWP; infer_instance

/-- `walProbeC` at `Exist`'s and the probe's `ic = (0, 0)`: the WAL at rest with area D's view raised (`walRestAtN`). -/
theorem walProbeC_true0 (a : WalA GF) (i : Nat) (w : WalAbs) :
    walProbeC a i true (W64 0, W64 0) w = walRestAtN a i w := by
  simp only [walProbeC]
  rw [if_neg (by decide)]

/-- **The probe step** (ledger "the fresh arm's probed phase", 2026-12-09; any mask holding the store's): code's
unpinned witness and the store give code's probe witness at the incarnation `i` the store's WAL at rest holds
(`walRepC_restAt`), the store moved to its probed phase there (`walProbeC … true`, the WAL at rest unchanged, area D's view raised to named,
`walRestAt_raise`); the generation running (`notCrashed`), the store is not crashed. The tag is the probed value's (`[.drop 0]`); `ic` is unused (`0`). -/
theorem walStoreF_probe (a : WalA GF) (Q : WalAbs → IProp GF) [∀ w, Timeless (Q w)] (tok : IProp GF)
    [Timeless tok] (γw γk γhw : GName) (w : WalAbs) (E : CoPset) (hE : (↑walStoreN : CoPset) ⊆ E)
    (hEw : (↑WalFs.walN : CoPset) ⊆ E \ ↑walStoreN) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ Q w)) tok ∗
      walRWF γw γk γhw w none ∗ walAreaInv a ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ⊢ |={E}=>
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ∃ i : Nat, walRWP γw γk γhw w i true (W64 0, W64 0) := by
  iintro ⟨#Hinv, Hw, #Hai, Hnc⟩
  unfold walStore
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w', Hw', Hrep, HQ⟩ | ⟨#Hcr, Ht⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  simp only [walRWF]
  icases Hw with ⟨Hg, Hp, %hfr, Hk⟩
  icases ghostVar_agree γw _ _ _ _ $$ Hg Hw' with %hw
  subst hw
  obtain ⟨k0, hk0⟩ := hfr
  iunfold walRepR at Hrep
  icases Hrep with (⟨%iw, %Hs, %dr, %ic', -, HK, -⟩ | ⟨%h, #HS, -, -⟩ | Hf)
  · iexfalso; iapply walClosedK_fresh a iw Hs dr ic' w k0 hk0 $$ HK
  · iexfalso; iapply walHdl_PS $$ [Hp HS]; iframe Hp HS
  iunfold walFreshK at Hf
  icases Hf with ⟨%k, %hk, Hp', Ht, (⟨Hc, Hk2, Hk4⟩ | ⟨%i', %b, %ic', Hk2, -, -⟩ | ⟨%i', %ic', %b', %t, Hk2, -, -⟩)⟩
  rotate_left
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    simp [walUnpinV] at he
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    simp [walUnpinV] at he
  icases (walRepC_restAt a w k hk).1 $$ Hc with ⟨%i, Hc⟩
  imod walRestAt_raise a i w _ hEw $$ [Hai Hnc Hc] with ⟨Hnc, Hc⟩
  · iframe Hai Hnc Hc
  ihave Hk3 := (ghostVar_split_half γk (1 : Qp).half _).2 $$ [Hk4 Hk]
  · isplitl [Hk4]
    · iexact Hk4
    · iexact Hk
  ihave Hk1 := (ghostVar_split_half γk 1 _).2 $$ [Hk2 Hk3]
  · isplitl [Hk2]
    · iexact Hk2
    · iexact Hk3
  imod ghostVar_update ((i, [.drop ⟨W64 0, W64 0, W64 0⟩], true, (W64 0, W64 0)) : Nat × WalHist × Bool × (w64 × w64))
    γk _ $$ Hk1 with Hk1
  icases (ghostVar_split_half γk 1 _).1 $$ Hk1 with ⟨Hk2, Hk⟩
  icases (ghostVar_split_half γk (1 : Qp).half _).1 $$ Hk with ⟨Hk4, Hkc⟩
  imod Hclose $$ [Hw' Hp' Ht Hk2 Hk4 Hc HQ] with -
  · inext; ileft; iexists w
    iframe Hw' HQ
    unfold walRepR
    iright; iright
    unfold walFreshK
    iexists k
    iframe Hp' Ht
    isplitr
    · ipureintro; exact hk
    iright; iright
    iexists i, (W64 0, W64 0), true, (.drop ⟨W64 0, W64 0, W64 0⟩)
    iframe Hk2 Hk4
    simp only [walProbeC_true0]
    iexact Hc
  imodintro
  iframe Hnc
  iexists i
  unfold walRWP
  iframe Hg Hp
  isplitr
  · ipureintro; exact ⟨k0, hk0⟩
  iexists (.drop ⟨W64 0, W64 0, W64 0⟩)
  iexact Hkc

/-- **The unprobe step** (H7-discard, 2026-12-09; for `walUnsavedLensF.law`, whose witness is `walRWF`): code's probe
witness at `(i, b, ic)` and the store give code's unpinned witness back, the store moved to its unpinned arm with the
WAL at rest (`walProbeC_rest`, `walRepC_restAt`); nothing else changes. -/
theorem walStoreF_unprobe (a : WalA GF) (Q : WalAbs → IProp GF) [∀ w, Timeless (Q w)] (tok : IProp GF)
    [Timeless tok] (γw γk γhw : GName) (w : WalAbs) (i : Nat) (b : Bool) (ic : w64 × w64) (E : CoPset)
    (hE : (↑walStoreN : CoPset) ⊆ E) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ Q w)) tok ∗
      walRWP γw γk γhw w i b ic ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ⊢ |={E}=>
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walRWF γw γk γhw w none := by
  iintro ⟨#Hinv, Hw, Hnc⟩
  unfold walStore
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w', Hw', Hrep, HQ⟩ | ⟨#Hcr, Ht⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  unfold walRWP
  icases Hw with ⟨Hg, Hp, %hfr, %t, Hk⟩
  icases ghostVar_agree γw _ _ _ _ $$ Hg Hw' with %hw
  subst hw
  obtain ⟨k0, hk0⟩ := hfr
  iunfold walRepR at Hrep
  icases Hrep with (⟨%iw, %Hs, %dr, %ic', -, HK, -⟩ | ⟨%h, #HS, -, -⟩ | Hf)
  · iexfalso; iapply walClosedK_fresh a iw Hs dr ic' w k0 hk0 $$ HK
  · iexfalso; iapply walHdl_PS $$ [Hp HS]; iframe Hp HS
  iunfold walFreshK at Hf
  icases Hf with ⟨%k, %hk, Hp', Ht, (⟨-, -, Hk4⟩ | ⟨%i', %b', %ic', -, Hk4, -⟩ | ⟨%i', %ic', %b', %t', Hk2, Hk4, Hc⟩)⟩
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk4 with %he
    simp [walUnpinV] at he
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk4 with %he
    simp at he
  icases ghostVar_agree γk _ _ _ _ $$ Hk Hk4 with %he
  ihave Hc := walProbeC_rest a i' b' ic' w $$ Hc
  ihave Hc := (walRepC_restAt a w k hk).2 $$ [Hc]
  · iexists i'; iexact Hc
  ihave Hk3 := (ghostVar_split_half γk (1 : Qp).half _).2 $$ [Hk4 Hk]
  · isplitl [Hk4]
    · iexact Hk4
    · rw [he]; iexact Hk
  ihave Hk1 := (ghostVar_split_half γk 1 _).2 $$ [Hk2 Hk3]
  · isplitl [Hk2]
    · iexact Hk2
    · iexact Hk3
  imod ghostVar_update walUnpinV γk _ $$ Hk1 with Hk1
  icases (ghostVar_split_half γk 1 _).1 $$ Hk1 with ⟨Hk2, Hk⟩
  icases (ghostVar_split_half γk (1 : Qp).half _).1 $$ Hk with ⟨Hk4, Hkc⟩
  imod Hclose $$ [Hw' Hp' Ht Hk2 Hk4 Hc HQ] with -
  · inext; ileft; iexists _
    isplitl [Hw']
    · iexact Hw'
    isplitr [HQ]
    rotate_left
    · iexact HQ
    unfold walRepR
    iright; iright
    unfold walFreshK
    iexists k
    iframe Hp' Ht
    isplitr
    · ipureintro; exact hk
    ileft
    iframe Hc Hk2 Hk4
  imodintro
  iframe Hnc
  simp only [walRWF]
  iframe Hg Hp Hkc
  ipureintro; exact ⟨k0, hk0⟩

end probe


section exist
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- At a program step (mask `⊤`), the WAL invariant is outside the store's namespace. -/
theorem walN_walStoreN_top : (↑WalFs.walN : CoPset) ⊆ (⊤ : CoPset) \ ↑walStoreN := by
  have h : (↑walStoreN : CoPset) ## ↑WalFs.walN := ndot_ne_disjoint nroot (by decide)
  intro p hp
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h p ⟨hn, hp⟩⟩

/-- A WAL with nothing saved that `Exist` may not answer `false` on is named. -/
theorem walNamed_of_notEFO {d : WalDur} (hne : ¬ wal.ExistFalseOk (some d)) (hns : walNoSaveD d) :
    d.named = true := by
  cases h : d.named
  · exact absurd (Or.inr ⟨d, rfl, hns.1, h⟩) hne
  · rfl

/-- The checked pin's `ic` at `Exist`'s commit on the view `o`: `(1, 0)` when there is a WAL, else `(0, 0)`. -/
def walPinIc (o : Option WalDur) : w64 × w64 :=
  match o with
  | none => (W64 0, W64 0)
  | some _ => (W64 1, W64 0)

theorem walPinIc_fact (o : Option WalDur) : (walPinIc o).1 = W64 1 → o ≠ none := by
  cases o with
  | none => intro h; exact absurd h (by decide)
  | some _ => intro _ h; cases h

theorem walProbeC_true1 (a : WalA GF) (i : Nat) (w : WalAbs) :
    walProbeC a i true (W64 1, W64 0) w = walRestNC a i w := by
  simp only [walProbeC]
  exact if_pos trivial

theorem walRestNC_none_intro (a : WalA GF) (i : Nat) (d : WalDur) (h : walNoSaveD d ∧ d.named = true) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i)) ⊢ walRestNC a i .none := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [walRestNC]
  iintro ⟨Hd, #Hc⟩
  iexists d
  iframe Hd Hc
  ipureintro; exact h

theorem walRestNC_made_intro (a : WalA GF) (i : Nat) (md : WalMeta) (m : Nat) (hm : m = 0) (d : WalDur)
    (h : walNoSaveD d ∧ d.metadata = md ∧ d.named = true) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i)) ⊢ walRestNC a i (.made md [] m) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [walRestNC]
  iintro ⟨Hd, #Hc⟩
  isplitr
  · ipureintro; exact hm
  iexists d
  iframe Hd Hc
  ipureintro; exact h

/-- **The probed content's view at the incarnation `i`** (what `Exist`'s update reads): a fresh phase with nothing
saved, and the WAL directory's fragment `o`; given back, the content again, or, on `Exist`'s `false` view
(`wal.ExistFalseOk o`), the checked pin at `i` (`walFreshPin … true`, at an `ic` whose `ic.1 = 1` only when there is a
WAL; area D's view is named, so its `false` is excluded), or, on a view `Exist` cannot answer `false` on, the WAL named
and clean (`walRestNC`) unless it is area D's (the content again). -/
theorem walRestAtN_view (a : WalA GF) (i : Nat) (w : WalAbs) :
    walRestAtN a i w ⊢ ⌜w = .none ∨ ∃ md, w = .made md [] 0⌝ ∗
      ∃ o : Option WalDur, (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
        iprop(WalFs.walDirIsI a.dir i o ∗
          (WalFs.walDirIsI a.dir i o -∗ walRestAtN a i w ∧
            (∀ ic : w64 × w64, ⌜wal.ExistFalseOk o ∧ (ic.1 = W64 1 → o ≠ none)⌝ -∗ walFreshPin a i true ic w) ∧
            (⌜¬ wal.ExistFalseOk o⌝ -∗ walRestNC a i w ∨ walRestAtN a i w)))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestAtN, walRestAt]
    iintro ⟨%o, Hd, %hns, #Hcl⟩
    isplitr
    · ipureintro; simp
    iexists o
    iframe Hd
    iintro Hd
    isplit
    · iexists o; iframe Hd Hcl; ipureintro; exact hns
    isplit
    · iintro %ic %hh
      obtain ⟨he, hic⟩ := hh
      simp only [walFreshPin]
      iexists o; iframe Hd Hcl
      ipureintro; exact ⟨Or.inl rfl, he, hns, hic⟩
    · iintro %hne
      ileft
      cases o with
      | none => exact absurd (Or.inl rfl) hne
      | some d =>
        icases Hcl with (%h | #Hcl)
        · cases h
        iapply walRestNC_none_intro a i d ⟨hns d rfl, walNamed_of_notEFO hne (hns d rfl)⟩
        iframe Hcl
        iunfold WalFs.walDiskAtI
        iexact Hd
  · simp only [walRestAtN, walNilAtN]
    iintro ⟨%hm, (⟨%d, Hd, #Hcl, %hd⟩ | ⟨%σ, %id, %cid, Hk, %hmd⟩)⟩
    · subst hm
      isplitr
      · ipureintro; exact Or.inr ⟨md, rfl⟩
      iexists some d
      iunfold WalFs.walDiskAtI at Hd
      iframe Hd
      iintro Hd
      isplit
      · isplitr; · ipureintro; rfl
        ileft; iexists d; iframe Hcl
        isplitl [Hd]
        · iunfold WalFs.walDiskAtI; iexact Hd
        ipureintro; exact hd
      isplit
      · iintro %ic %hh
        have he := hh.1
        simp only [walFreshPin]
        iexists some d; iframe Hd
        isplitr
        · ipureintro; exact ⟨Or.inr ⟨md, d, rfl, rfl, hd.2⟩, he, fun d' h' => by cases h'; exact hd.1, fun _ => by simp⟩
        iright; iexact Hcl
      · iintro %hne
        ileft
        iapply walRestNC_made_intro a i md 0 rfl d ⟨hd.1, hd.2, walNamed_of_notEFO hne hd.1⟩
        iframe Hcl
        iunfold WalFs.walDiskAtI
        iexact Hd
    · subst hm
      unfold walFilesKN
      icases Hk with ⟨%d, Hd, #Hn, #Hs, %hf⟩
      isplitr
      · ipureintro; exact Or.inr ⟨md, rfl⟩
      iexists some d
      iunfold WalFs.walDiskAtI at Hd
      iframe Hd
      iintro Hd
      isplit
      · simp only [walRestAtN, walNilAtN]
        isplitr; · ipureintro; simp
        iright; iexists σ, id, cid
        isplitl [Hd]
        · try unfold walFilesKN
          iexists d
          iframe Hn Hs
          isplitl [Hd]
          · iunfold WalFs.walDiskAtI; iexact Hd
          ipureintro; exact hf
        ipureintro; exact hmd
      isplit
      · iintro %ic %hh
        have he := hh.1
        exfalso
        rcases he with h0 | ⟨d', hd', -, hnm⟩
        · cases h0
        · cases hd'
          rw [hf.2.2.2] at hnm
          cases hnm
      · iintro -
        iright
        simp only [walRestAtN, walNilAtN]
        isplitr; · ipureintro; simp
        iright; iexists σ, id, cid
        isplitl [Hd]
        · try unfold walFilesKN
          iexists d
          iframe Hn Hs
          isplitl [Hd]
          · iunfold WalFs.walDiskAtI; iexact Hd
          ipureintro; exact hf
        ipureintro; exact hmd
  · simp only [walRestAtN]; iintro H; iexfalso; iexact H

/-- **What `Exist`'s update hands back**: the fresh phase's shape, and code's quarter of `γk`: at the checked pin
(the view was `Exist`'s `false` view, the store pinned at its commit) or at the probed phase. -/
def walExistQ (γw γk γhw : GName) (w : WalAbs) (i : Nat) (o : Option WalDur) : IProp GF :=
  iprop(ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ ⌜w = .none ∨ ∃ md, w = .made md [] 0⌝ ∗
    ((⌜wal.ExistFalseOk o⌝ ∗ ghostVar γk (1 : Qp).half.half (i, ([] : WalHist), true, walPinIc o)) ∨
     (⌜¬ wal.ExistFalseOk o⌝ ∗ ∃ (t : WalOp) (ic : w64 × w64), ghostVar γk (1 : Qp).half.half (i, [t], true, ic))))

/-- **`Exist`'s answer on the fresh store** (after `wal.Exist`): the fresh phase's shape and, at the incarnation `i`
the probe named, `false` at the checked pin (`walRWF … (some (i, true, 0))`), or `true` at the probed phase or the
checked pin (`Exist` may answer `true` on a view it could answer `false` on). -/
def walExistOut (γw γk γhw : GName) (w : WalAbs) (b : Bool) : IProp GF :=
  iprop(⌜w = .none ∨ ∃ md, w = .made md [] 0⌝ ∗ ∃ (i : Nat) (ic : w64 × w64),
    (⌜b = false⌝ ∗ walRWF γw γk γhw w (some (i, true, ic))) ∨
    (⌜b = true⌝ ∗ (walRWP γw γk γhw w i true ic ∨
      (⌜ic = (W64 1, W64 0)⌝ ∗ walRWF γw γk γhw w (some (i, true, ic))))))

/-- **`wal.Exist(dir)` on the fresh store** (`bootstrap.go:76`): the probe (`walStoreF_probe`, with the step's
`notCrashed`), then `Exist`'s update served from the probed content (`walRestAtN_view`), committing the checked pin
when the view is `Exist`'s `false` view; the area's rows (`walAreaFreshAK`) back. -/
theorem walFreshExist
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    [go.BasicIntoValInj] (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γtw : GName)
    (w : WalAbs) (dir : GoString) (hfe : @Fs.FsNoErrAt a.ext dir) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ walAreaFreshAK a dir ∗
        walRWF γw γk γhw w none ∗
        walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗
        walAreaInv a }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #dir))
    {{ (b : Bool), RET #b; walAreaFreshAK a dir ∗ walExistOut γw γk γhw w b }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, Hak, Hw, #Hs, #Hai⟩ HΦ
  iapply (wp_notCrashed_acc _ _ rfl)
  iintro Hnc
  imod walStoreF_probe a X (token γtw) γw γk γhw w ⊤ (fun _ _ => CoPset.mem_full) walN_walStoreN_top
    $$ [Hs Hw Hai Hnc] with ⟨Hnc, %i, Hp⟩
  · iframe Hs Hw Hai Hnc
  imodintro
  iframe Hnc
  iunfold walRWP at Hp
  icases Hp with ⟨Hg, Hhp, %hfr, %t, Hk⟩
  iunfold walAreaFreshAK at Hak
  icases Hak with ⟨%hpa, #Hao, #Hdd, Hpath, Hres, Hcp, Htok⟩
  obtain ⟨hdir, hia, hca, hsp⟩ := hpa
  subst hdir
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  -- `Exist`'s update: the probed content's view, the checked pin committed on a `false` view
  ihave Hau : iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI a.dir i o }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDirIsI a.dir i o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walExistQ γw γk γhw w i o }>)
      $$ [Hg Hhp Hk]
  · iintro Hnc
    iauintro
    unfold atomic_acc
    unfold walStore
    imod inv_acc walStoreN_sub_walAuMask $$ Hs with ⟨Hi, Hclose⟩
    imod Hi with (⟨%w', Hw', Hrep, HQ⟩ | ⟨#Hcr, -⟩)
    rotate_left
    · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
    icases ghostVar_agree γw _ _ _ _ $$ Hg Hw' with %hw
    subst hw
    obtain ⟨k0, hk0⟩ := hfr
    iunfold walRepR at Hrep
    icases Hrep with (⟨%iw, %Hs', %dr, %ic', -, HK, -⟩ | ⟨%h, #HS, -, -⟩ | Hf)
    · iexfalso; iapply walClosedK_fresh a iw Hs' dr ic' w k0 hk0 $$ HK
    · iexfalso; iapply walHdl_PS $$ [Hhp HS]; iframe Hhp HS
    iunfold walFreshK at Hf
    icases Hf with ⟨%k, %hk, Hp', Ht, (⟨-, Hk2, -⟩ | ⟨%i', %b, %ic', Hk2, -, -⟩ | ⟨%i', %ic', %b', %t', Hk2, Hk4, Hc⟩)⟩
    · iexfalso
      icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
      simp [walUnpinV] at he
    · iexfalso
      icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
      simp at he
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    simp only [walProbeC_true0]
    icases walRestAtN_view a i w $$ Hc with ⟨%hw, %o, Hd, Hback⟩
    iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
    iintro Hmc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iexists o
    iframe Hd
    isplit
    · -- abort: the content as it was
      iintro Hd
      imod Hmc with -
      icases Hback $$ Hd with ⟨Hc, -⟩
      imod Hclose $$ [Hw' HQ Hp' Ht Hk2 Hk4 Hc] with -
      · inext; ileft; iexists w
        iframe Hw' HQ
        unfold walRepR
        iright; iright
        unfold walFreshK
        iexists k
        iframe Hp' Ht
        isplitr
        · ipureintro; exact hk
        iright; iright
        iexists i, (W64 0, W64 0), true, t
        iframe Hk2 Hk4
        simp only [walProbeC_true0]
        iexact Hc
      imodintro
      iframe Hnc Hg Hhp Hk
    · -- commit
      iintro Hd
      imod Hmc with -
      by_cases hE : wal.ExistFalseOk o
      · icases Hback $$ Hd with ⟨-, Hpin, -⟩
        have hE' : wal.ExistFalseOk o ∧ ((walPinIc o).1 = W64 1 → o ≠ none) := ⟨hE, walPinIc_fact o⟩
        ihave Hpin := Hpin $$ %(walPinIc o) %hE'
        ihave Hk3 := (ghostVar_split_half γk (1 : Qp).half _).2 $$ [Hk4 Hk]
        · isplitl [Hk4]
          · iexact Hk4
          · iexact Hk
        ihave Hk1 := (ghostVar_split_half γk 1 _).2 $$ [Hk2 Hk3]
        · isplitl [Hk2]
          · iexact Hk2
          · iexact Hk3
        imod ghostVar_update ((i, ([] : WalHist), true, walPinIc o) : Nat × WalHist × Bool × (w64 × w64))
          γk _ $$ Hk1 with Hk1
        icases (ghostVar_split_half γk 1 _).1 $$ Hk1 with ⟨Hk2, Hk⟩
        icases (ghostVar_split_half γk (1 : Qp).half _).1 $$ Hk with ⟨Hk4, Hkc⟩
        imod Hclose $$ [Hw' HQ Hp' Ht Hk2 Hk4 Hpin] with -
        · inext; ileft; iexists w
          iframe Hw' HQ
          unfold walRepR
          iright; iright
          unfold walFreshK
          iexists k
          iframe Hp' Ht
          isplitr
          · ipureintro; exact hk
          iright; ileft
          iexists i, true, walPinIc o
          iframe Hk2 Hk4 Hpin
        imodintro
        iframe Hnc
        unfold walExistQ
        iframe Hg Hhp
        isplitr
        · ipureintro; exact hw
        ileft
        iframe Hkc
        ipureintro; exact hE
      · icases Hback $$ Hd with ⟨-, -, Hne⟩
        ihave Hc := Hne $$ %hE
        icases Hc with (Hc | Hc)
        · -- named and clean: the probed phase at `(1, 0)`
          ihave Hk3 := (ghostVar_split_half γk (1 : Qp).half _).2 $$ [Hk4 Hk]
          · isplitl [Hk4]
            · iexact Hk4
            · iexact Hk
          ihave Hk1 := (ghostVar_split_half γk 1 _).2 $$ [Hk2 Hk3]
          · isplitl [Hk2]
            · iexact Hk2
            · iexact Hk3
          imod ghostVar_update ((i, [t], true, (W64 1, W64 0)) : Nat × WalHist × Bool × (w64 × w64))
            γk _ $$ Hk1 with Hk1
          icases (ghostVar_split_half γk 1 _).1 $$ Hk1 with ⟨Hk2, Hk⟩
          icases (ghostVar_split_half γk (1 : Qp).half _).1 $$ Hk with ⟨Hk4, Hkc⟩
          imod Hclose $$ [Hw' HQ Hp' Ht Hk2 Hk4 Hc] with -
          · inext; ileft; iexists w
            iframe Hw' HQ
            unfold walRepR
            iright; iright
            unfold walFreshK
            iexists k
            iframe Hp' Ht
            isplitr
            · ipureintro; exact hk
            iright; iright
            iexists i, (W64 1, W64 0), true, t
            iframe Hk2 Hk4
            simp only [walProbeC_true1]
            iexact Hc
          imodintro
          iframe Hnc
          unfold walExistQ
          iframe Hg Hhp
          isplitr
          · ipureintro; exact hw
          iright
          isplitr
          · ipureintro; exact hE
          iexists t, (W64 1, W64 0)
          iexact Hkc
        · -- area D: the probed phase as it was
          imod Hclose $$ [Hw' HQ Hp' Ht Hk2 Hk4 Hc] with -
          · inext; ileft; iexists w
            iframe Hw' HQ
            unfold walRepR
            iright; iright
            unfold walFreshK
            iexists k
            iframe Hp' Ht
            isplitr
            · ipureintro; exact hk
            iright; iright
            iexists i, (W64 0, W64 0), true, t
            iframe Hk2 Hk4
            simp only [walProbeC_true0]
            iexact Hc
          imodintro
          iframe Hnc
          unfold walExistQ
          iframe Hg Hhp
          isplitr
          · ipureintro; exact hw
          iright
          isplitr
          · ipureintro; exact hE
          iexists t, (W64 0, W64 0)
          iexact Hk
  wp_apply (hEx a.R a.jr a.r a.dir go!"wal" (1 : Qp) (walExistQ γw γk γhw w i) i hia hnm)
    $$ [Hpath Hres Hcp Htok Hau] as %b ⟨Hpath, Hres, Hcp, Htok, %o, HQ, %hb, %hnb⟩
  · iframe; iframe #
  iapply HΦ
  isplitl [Hpath Hres Hcp Htok]
  · iunfold walAreaFreshAK
    iframe Hpath Hres Hcp Htok Hao Hdd
    ipureintro; exact ⟨rfl, hia, hca, hsp⟩
  unfold walExistQ walExistOut
  icases HQ with ⟨Hg, Hhp, %hw, (⟨%hE, Hkc⟩ | ⟨%hnE, %t', %ic, Hkc⟩)⟩
  · isplitr
    · ipureintro; exact hw
    iexists i, walPinIc o
    cases b with
    | false =>
      ileft
      isplitr
      · ipureintro; rfl
      unfold walRWF
      iframe Hg Hhp Hkc
      ipureintro; exact hfr
    | true =>
      iright
      isplitr
      · ipureintro; rfl
      iright
      have hpi : walPinIc o = (W64 1, W64 0) := by
        cases o with
        | none => exact absurd (hnb rfl hfe) (by simp)
        | some _ => rfl
      isplitr
      · ipureintro; exact hpi
      unfold walRWF
      iframe Hg Hhp Hkc
      ipureintro; exact hfr
  · isplitr
    · ipureintro; exact hw
    iexists i, ic
    cases b with
    | false => exact absurd (hb rfl) hnE
    | true =>
      iright
      isplitr
      · ipureintro; rfl
      ileft
      unfold walRWP
      iframe Hg Hhp
      isplitr
      · ipureintro; exact hfr
      iexists t'
      iexact Hkc

end exist

section tornF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`ValidSnapshotEntries` at area D's files, over lent rows** (OPEN law: a hypothesis, never an axiom; ledger
"`wal.ValidSnapshotEntries.tornLawF.law`", 2026-12-09; SCAFFOLD's open-law table, beside `tornLawL`; for M5 with
`h_tornLaw` and `tornLawL`). The fresh store's analogue of `tornLawL.law` (`WalRestartVse.lean`), its rows reading a
WAL at the incarnation `iw` with the durable history empty (`walFilesFactsC id cid σ []`: area D, a pending birth's
first `Save` written and not synced): `ValidSnapshotEntries` errs, or returns snapshot pairs all at index 0 (the base
pair `walpb.Snapshot{}`); the files are given back.

Why it is believed true (not proved; the W-SYNC argument): an unsynced snapshot record is the last non-zero op of the
history, because `SaveSnapshot` holds `w.mu` from its write through its `sync` (`wal.go`, `SaveSnapshot`: `w.mu.Lock()`,
`w.encoder.encode`, `w.sync()`; and `cut` under the same lock), and raft's `SaveSnap` precedes the next `Save`
(`etcdserver/raft.go`, `Ready` handling); so with the durable history empty, a torn snapshot record has no state
record after it to validate it, and VSE filters it (index above commit 0). The apply thread's `SaveSnapshot`
(`CreateSnapshot`/`snapshot`) needs applied entries, which a blank durable WAL at a first start does not have.
The general write-order form ("a state written after a snapshot record finds it durable") was retracted: it does not
cover a state written before the snapshot record (`logs/h7/vse-wo/scope.md`: unsynced `Save(c1)`, `Save(c2 ≥ i)`, then
`SaveSnapshot(i)`; a crash tears `c1`, and VSE returns `i`). The M5 choice between W-SYNC and the certified form
(`snapSaved ∨ ≤ backend`) is recorded in the plan by the VSE helper. -/
abbrev wal.ValidSnapshotEntries.tornLawF.law : Prop :=
  ∀ [go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (o : Ph) (lg : Loc) (a : WalA GF) (iw : Nat) (id cid : w64) (σ : StorContents) (qp : Qp) (dd : GoString),
  a.dir = srvWalDirOf dd → WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  (↑Nk : CoPset) ⊆ WalFs.walAuMask →
  walRowUnl RowsT a iw (fun d => walFilesFactsC id cid σ [] d) o →
  (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      walFilesH a ∗ Wt o ∗ srvFilesLent Nk Wt RowsT RowsP ∗ walAreaHeld a qp }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(a.dir)))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
      walAreaHeld a qp ∗ walFilesH a ∗ Wt o ∗
      (⌜err ≠ GoInterface.nil⌝ ∨
       ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
         ⌜snaps ≠ [] ∧ ∀ s ∈ snaps, s.1 = W64 0⌝) }})

end tornF

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The area's call permission whole from its two halves** (on the area root and on the WAL directory, one key:
`osPathS_callKey`, the directory `a.r/wal`), and the split back. -/
theorem walArea_permJoin (a : WalA GF) (hia : WalFs.InArea a.r a.dir go!"wal") (qp : DFrac) :
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(Fs.osPathS (L := hG.goose_localGS) a.R a.r qp a.jr ∗ Fs.osCallPerm (L := hG.goose_localGS) (Fs.callKey a.R a.r) (1 : Qp).half ∗
       Fs.osCallPerm (L := hG.goose_localGS) (Fs.callKey a.R a.dir) (1 : Qp).half)) ⊢
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(Fs.osPathS (L := hG.goose_localGS) a.R a.r qp a.jr ∗ Fs.osCallPerm (L := hG.goose_localGS) (Fs.callKey a.R a.r) 1 ∗
       (Fs.osCallPerm (L := hG.goose_localGS) (Fs.callKey a.R a.r) 1 -∗
         Fs.osCallPerm (L := hG.goose_localGS) (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osCallPerm (L := hG.goose_localGS) (Fs.callKey a.R a.dir) (1 : Qp).half))) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hp, Hc, Hc2⟩
  icases Fs.osPathS_callKey (L := hG.goose_localGS) _ _ _ _ $$ Hp with ⟨Hp, %hkc⟩
  have hk : Fs.callKey a.R a.dir = Fs.callKey a.R a.r := by
    obtain ⟨-, hd⟩ := hia
    have := hkc go!"wal"
    unfold Fs.child at this
    rw [hd]; simpa [slashB, List.append_assoc] using this
  iframe Hp
  isplitl [Hc Hc2]
  · ihave Hc2 := Fs.osCallPerm_congr (L := hG.goose_localGS) _ hk $$ Hc2
    iapply (Fs.osCallPerm_halves (L := hG.goose_localGS) _ 1).2
    iframe Hc Hc2
  · iintro Hc
    icases (Fs.osCallPerm_halves (L := hG.goose_localGS) _ 1).1 $$ Hc with ⟨Hc, Hc2⟩
    iframe Hc
    iapply Fs.osCallPerm_congr (L := hG.goose_localGS) _ hk.symm
    iexact Hc2

/-- **A blank WAL's area rows lend the fresh area's pieces** (what `wal.Exist.spec` takes), returned whole. -/
theorem walAreaBlankAK_lend (a : WalA GF) (dir : GoString) :
    walAreaBlankAK a dir ⊢ walAreaFreshAK a dir ∗ (walAreaFreshAK a dir -∗ walAreaBlankAK a dir) := by
  unfold walAreaBlankAK walAreaFreshAK walFilesRK
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨%hp, ⟨#Ho, #Hd, Hp, Hr, Hc⟩, %id, %cid, %i, %d, #Hn, Hu, Hc2, %hf, #Hcl⟩
  icases walArea_permJoin a hp.2.1 _ $$ [Hp Hc Hc2] with ⟨Hp, Hc, Hback⟩
  · iframe Hp Hc Hc2
  isplitl [Hp Hr Hc Hu]
  · isplitr; · ipureintro; exact hp
    iframe Ho Hd Hp Hr Hc Hu
  iintro ⟨-, ⟨-, -, Hp, Hr, Hc, Hu⟩⟩
  icases Hback $$ Hc with ⟨Hc, Hc2⟩
  isplitr; · ipureintro; exact hp
  iframe Ho Hd Hp Hr Hc
  iexists id, cid, i, d
  iframe Hn Hu Hc2 Hcl
  ipureintro; exact hf

/-- **An unnamed blank WAL's area rows lend the fresh area's pieces** (as `walAreaBlankAK_lend`). -/
theorem walAreaUnnamedAK_lend (a : WalA GF) (dir : GoString) :
    walAreaUnnamedAK a dir ⊢ walAreaFreshAK a dir ∗ (walAreaFreshAK a dir -∗ walAreaUnnamedAK a dir) := by
  unfold walAreaUnnamedAK walAreaFreshAK
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨%hp, ⟨#Ho, #Hd, Hp, Hr, Hc⟩, %id, %cid, %i, %d, Hu, Hc2, %hf, #Hcl⟩
  icases walArea_permJoin a hp.2.1 _ $$ [Hp Hc Hc2] with ⟨Hp, Hc, Hback⟩
  · iframe Hp Hc Hc2
  isplitl [Hp Hr Hc Hu]
  · isplitr; · ipureintro; exact hp
    iframe Ho Hd Hp Hr Hc Hu
  iintro ⟨-, ⟨-, -, Hp, Hr, Hc, Hu⟩⟩
  icases Hback $$ Hc with ⟨Hc, Hc2⟩
  isplitr; · ipureintro; exact hp
  iframe Ho Hd Hp Hr Hc
  iexists id, cid, i, d
  iframe Hu Hc2 Hcl
  ipureintro; exact hf

/-- **Area D's rows lend the fresh area's pieces** (as `walAreaBlankAK_lend`). -/
theorem walAreaTornAK_lend (a : WalA GF) (dir : GoString) :
    walAreaTornAK a dir ⊢ walAreaFreshAK a dir ∗ (walAreaFreshAK a dir -∗ walAreaTornAK a dir) := by
  unfold walAreaTornAK walAreaFreshAK walFilesH
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨%hp, ⟨#Ho, #Hd, Hp, Hr, Hc⟩, Hu, Hc2⟩
  icases walArea_permJoin a hp.2.1 _ $$ [Hp Hc Hc2] with ⟨Hp, Hc, Hback⟩
  · iframe Hp Hc Hc2
  isplitl [Hp Hr Hc Hu]
  · isplitr; · ipureintro; exact hp
    iframe Ho Hd Hp Hr Hc Hu
  iintro ⟨-, ⟨-, -, Hp, Hr, Hc, Hu⟩⟩
  icases Hback $$ Hc with ⟨Hc, Hc2⟩
  isplitr; · ipureintro; exact hp
  iframe Ho Hd Hp Hr Hc Hu Hc2

end rows

end Robust
end EtcdGrove
end Perennial
