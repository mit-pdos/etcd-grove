/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M1's WAL component; H7-discard2, 2026-12-09).** `wal.Discard` on the WAL store's fresh arm
(`bootstrap.go:89-101` at etcd `94728676f`), at a **clean** content: code's witness after `Unsaved`'s `(true, nil)` at
`ic.1 = 1` (a WAL named and clean, probed, or the checked pin at `(1, 0)`):

- `walStoreF_accW`: opening the store at code's value `v`; its closing takes any value `v'` and fresh state `w'`
  (the pins and code's half of `γw` updated), so that a commit moves the store to another phase.
- `walDiscAU1`: `Discard`'s first update (`osAUncX`, at the rename): the WAL at `i` becomes unnamed at `i+1`, and the
  store moves to the **checked pin** at `(i+1, (1, 1))` (gap 4's unnamed WAL `Exist` may answer `false` on), clean by
  the update's post's wand.
- `walDiscAU2`: the second (crash-aware, at the parent's fsync): no WAL at `i+2`, the store checked at `(i+2, (0, 1))`
  at `.none`, the payload's update (`btfDiscUpd`'s body) fired at `walAuMask ∖ walStoreN` when the state was `.made`.
- `walFreshDiscardG`: the triple, from `wal.Discard.spec`, given the two updates; `walDiscAUs`: the clean contents'.

A content that is not clean (area D's torn files, probed at `ic.1 ≠ 1`) has no store phase for the window between the
two updates (H7-discard2 to H7, 2026-12-09): not here.

Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalFreshOps
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Discard

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc WalFs go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.etcdserver

section paths
variable [GooseExts]

/-- **`wal.Discard`'s temporary directory fits** (`dir.tmp`, a premise of `wal.Discard.spec`): the WAL directory
`r/wal` of an area whose directory fits (`WalA.fits`) gives `r/wal.tmp` (its last component 7 bytes). -/
theorem pathFits_walTmp {r dir : GoString} (hin : WalFs.InArea r dir go!"wal") (hf : Fs.DirFits dir) :
    Fs.PathFits (dir ++ go!".tmp") := by
  have e1 : dir = Fs.child r go!"wal" := by rw [hin.2]; simp [Fs.child]; rfl
  have e2 : dir ++ go!".tmp" = Fs.child r (go!"wal" ++ go!".tmp") := by rw [e1]; simp [Fs.child]
  have hw : Fs.WinOk r := fun q hq hl =>
    hf.2 q (hq.trans (by rw [e1]; exact (List.prefix_append _ _).isInfix)) hl
  have hb : (go!"wal" ++ go!".tmp").length = 7 := by rfl
  have hl := hf.1
  rw [e1] at hl
  simp only [Fs.child, List.length_append, List.length_cons] at hl
  have hw3 : (go!"wal").length = 3 := by rfl
  rw [e2]
  exact Fs.pathFits_child hw (by omega) (by omega)

end paths

section acc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- The restart pins' name `γk`, three quarters and code's quarter, moved together to `v'`. -/
theorem walPins_update (γk : GName) (v v' : Nat × WalHist × Bool × (w64 × w64)) :
    ghostVar (GF := GF) γk (1 : Qp).half v ∗ ghostVar γk (1 : Qp).half.half v ∗ ghostVar γk (1 : Qp).half.half v ==∗
      ghostVar γk (1 : Qp).half v' ∗ ghostVar γk (1 : Qp).half.half v' ∗ ghostVar γk (1 : Qp).half.half v' := by
  iintro ⟨Hk2, Hk4, Hk⟩
  ihave Hk3 := (ghostVar_split_half γk (1 : Qp).half _).2 $$ [Hk4 Hk]
  · isplitl [Hk4]
    · iexact Hk4
    · iexact Hk
  ihave Hk1 := (ghostVar_split_half γk 1 _).2 $$ [Hk2 Hk3]
  · isplitl [Hk2]
    · iexact Hk2
    · iexact Hk3
  imod ghostVar_update v' γk _ $$ Hk1 with Hk1
  icases (ghostVar_split_half γk 1 _).1 $$ Hk1 with ⟨Hk2, Hk⟩
  icases (ghostVar_split_half γk (1 : Qp).half _).1 $$ Hk with ⟨Hk4, Hkc⟩
  imodintro
  iframe Hk2 Hk4 Hkc

/-- **The fresh arm at code's value `v`**, from the store's pins, the content (`walPhC`) and the named-mark state
(`walNmC`, #92 H7-gnm). -/
theorem walFreshK_mk (a : WalA GF) (γk γhw γnm γds : GName) (w : WalAbs) (v : Nat × WalHist × Bool × (w64 × w64))
    (hfr : ∃ k : WalFresh, w.fresh? = some k) :
    walHdlQ γhw ∗ WalFs.walCrashTok (W := a.W) ∗ ghostVar γk (1 : Qp).half v ∗ ghostVar γk (1 : Qp).half.half v ∗
      walPhC a v w ∗ walNmC a γnm γds v w ⊢ walFreshK a γk γhw γnm γds w := by
  obtain ⟨i, Hs, b, ic⟩ := v
  obtain ⟨k, hk⟩ := hfr
  unfold walFreshK
  rcases Hs with _ | ⟨t, _ | ⟨t2, Hs⟩⟩
  · simp only [walPhC]
    iintro ⟨Hp, Ht, Hk2, Hk4, Hc, Hm⟩
    iexists k
    iframe Hp Ht
    isplitr
    · ipureintro; exact hk
    iright; ileft
    iexists i, b, ic
    iframe Hk2 Hk4 Hc Hm
  · simp only [walPhC]
    iintro ⟨Hp, Ht, Hk2, Hk4, Hc, Hm⟩
    iexists k
    iframe Hp Ht
    isplitr
    · ipureintro; exact hk
    iright; iright
    iexists i, ic, b, t
    iframe Hk2 Hk4 Hc Hm
  · simp only [walPhC]
    iintro ⟨-, -, -, -, Hc, -⟩
    iexfalso; iexact Hc

/-- **Opening the store at code's value `v`, to move it** (any mask holding the store's): its content `walPhC a v w`
and payload `Q w` and its named-mark state (`walNmC`); the closing takes any value `v'` and fresh state `w'` with their
content, named-mark state and payload, and gives
code's half of `γw` at `w'` and its quarter of `γk` at `v'`. -/
theorem walStoreF_accW (a : WalA GF) (Q : WalAbs → IProp GF) [∀ w, Timeless (Q w)] (tok : IProp GF) [Timeless tok]
    (γw γk γhw γnm γds : GName) (w : WalAbs) (v : Nat × WalHist × Bool × (w64 × w64)) (E : CoPset)
    (hE : (↑walStoreN : CoPset) ⊆ E) (hfr : ∃ k : WalFresh, w.fresh? = some k) (hv : v.2.1.length ≤ 1) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ Q w)) tok ∗
      ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ ghostVar γk (1 : Qp).half.half v ∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ⊢ |={E, E \ ↑walStoreN}=>
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walPhC a v w ∗ walNmC a γnm γds v w ∗ Q w ∗
      (∀ (v2 : Nat × WalHist × Bool × (w64 × w64)) (w2 : WalAbs), ⌜∃ k : WalFresh, w2.fresh? = some k⌝ -∗
        walPhC a v2 w2 -∗ walNmC a γnm γds v2 w2 -∗ Q w2 -∗ |={E \ ↑walStoreN, E}=>
        ghostVar γw (1 : Qp).half w2 ∗ walHdlP γhw ∗ ghostVar γk (1 : Qp).half.half v2) := by
  iintro ⟨#Hinv, Hg, Hp, Hk, Hnc⟩
  unfold walStore
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w', Hw', Hrep, HQ⟩ | ⟨#Hcr, Ht⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases ghostVar_agree γw _ _ _ _ $$ Hg Hw' with %hw
  subst hw
  obtain ⟨k0, hk0⟩ := hfr
  iunfold walRepR at Hrep
  icases Hrep with (⟨%iw, %Hs, %dr, %ic', -, HK, -⟩ | ⟨%h, #HS, -, -⟩ | Hf)
  · iexfalso; iapply walClosedK_fresh a iw Hs dr ic' w k0 hk0 $$ HK
  · iexfalso; iapply walHdl_PS $$ [Hp HS]; iframe Hp HS
  iunfold walFreshK at Hf
  icases Hf with ⟨%k, %hk, Hp', Ht, (⟨-, Hk2, -⟩ | ⟨%i', %b, %ic', Hk2, Hk4, Hc, Hm⟩ | ⟨%i', %ic', %b', %t, Hk2, Hk4, Hc, Hm⟩)⟩
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    subst he
    simp [walUnpinV] at hv
  · icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    subst he
    imodintro
    iframe Hnc HQ
    isplitl [Hc]
    · simp only [walPhC]; iexact Hc
    iframe Hm
    iintro %v2 %w2 %hfr2 Hc Hm HQ
    imod walPins_update γk _ v2 $$ [Hk2 Hk4 Hk] with ⟨Hk2, Hk4, Hk⟩
    · iframe Hk2 Hk4 Hk
    imod ghostVar_update_halves (GF := GF) w2 γw _ _ $$ Hg Hw' with ⟨Hg, Hw'⟩
    imod Hclose $$ [Hw' Hp' Ht Hk2 Hk4 Hc Hm HQ] with -
    · inext; ileft; iexists w2
      isplitl [Hw']
      · iexact Hw'
      isplitr [HQ]
      rotate_left
      · iexact HQ
      unfold walRepR
      iright; iright
      iapply walFreshK_mk a γk γhw γnm γds w2 v2 hfr2
      iframe Hp' Ht Hk2 Hk4 Hc Hm
    imodintro
    iframe Hg Hp Hk
  · icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    subst he
    imodintro
    iframe Hnc HQ
    isplitl [Hc]
    · simp only [walPhC]; iexact Hc
    iframe Hm
    iintro %v2 %w2 %hfr2 Hc Hm HQ
    imod walPins_update γk _ v2 $$ [Hk2 Hk4 Hk] with ⟨Hk2, Hk4, Hk⟩
    · iframe Hk2 Hk4 Hk
    imod ghostVar_update_halves (GF := GF) w2 γw _ _ $$ Hg Hw' with ⟨Hg, Hw'⟩
    imod Hclose $$ [Hw' Hp' Ht Hk2 Hk4 Hc Hm HQ] with -
    · inext; ileft; iexists w2
      isplitl [Hw']
      · iexact Hw'
      isplitr [HQ]
      rotate_left
      · iexact HQ
      unfold walRepR
      iright; iright
      iapply walFreshK_mk a γk γhw γnm γds w2 v2 hfr2
      iframe Hp' Ht Hk2 Hk4 Hc Hm
    imodintro
    iframe Hg Hp Hk

/-- **The clean content's WAL** at a checked or probed `v` with `ic.1 = 1`: the WAL at `v.1`, clean, nothing saved,
of the state's metadata (`walCheckedW w (some d)`), and the content back. -/
theorem walPhC_discView (a : WalA GF) (v : Nat × WalHist × Bool × (w64 × w64)) (w : WalAbs)
    (hb : v.2.2.1 = true) (h1 : v.2.2.2.1 = W64 1) :
    walPhC a v w ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir v.1 d ∗ WalFs.walCleanI a.dir v.1 ∗
        ⌜walNoSaveD d ∧ walCheckedW w (some d)⌝ ∗ (WalFs.walDiskAtI a.dir v.1 d -∗ walPhC a v w))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  obtain ⟨i, Hs, b, ic⟩ := v
  simp only at hb h1
  subst hb
  dsimp only
  rcases Hs with _ | ⟨t, _ | ⟨t2, Hs⟩⟩
  · simp only [walPhC, walFreshPin]
    iintro ⟨%o, Hd, %ho, #Hcl⟩
    obtain ⟨hcw, hef, hns, hic⟩ := ho
    cases o with
    | none => exact absurd rfl (hic.1 (by rw [h1]; decide))
    | some d =>
      icases Hcl with (%hn | ⟨#Hcl, %hs⟩ | %ht)
      · cases hn
      rotate_left
      · exfalso
        exact absurd (h1.symm.trans ht.1) (by decide)
      iexists d
      iunfold WalFs.walDiskAtI
      isplitl [Hd]
      · iexact Hd
      isplitr
      · iexact Hcl
      isplitr
      · ipureintro; exact ⟨hs d rfl, hcw⟩
      iintro Hd
      iexists some d
      isplitl [Hd]
      · iexact Hd
      isplitr
      · ipureintro; exact ⟨hcw, hef, hns, hic⟩
      iright; ileft; iframe Hcl; ipureintro; exact hs
  · simp only [walPhC, walProbeC]
    rw [if_pos h1]
    rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
    · simp only [walRestNC]
      iintro ⟨%d, Hd, #Hcl, %h⟩
      iexists d
      isplitl [Hd]
      · iexact Hd
      isplitr
      · iexact Hcl
      isplitr
      · ipureintro; exact ⟨h.1, Or.inl rfl⟩
      iintro Hd
      iexists d
      isplitl [Hd]
      · iexact Hd
      isplitr
      · iexact Hcl
      ipureintro; exact h
    · simp only [walRestNC]
      iintro ⟨%hm, %d, Hd, #Hcl, %h⟩
      subst hm
      iexists d
      isplitl [Hd]
      · iexact Hd
      isplitr
      · iexact Hcl
      isplitr
      · ipureintro; exact ⟨h.1, Or.inr ⟨md, d, rfl, rfl, h.2.1⟩⟩
      iintro Hd
      isplitr
      · ipureintro; rfl
      iexists d
      isplitl [Hd]
      · iexact Hd
      isplitr
      · iexact Hcl
      ipureintro; exact h
    · simp only [walRestNC]; iintro H; iexfalso; iexact H
  · simp only [walPhC]; iintro H; iexfalso; iexact H

/-- **The window's content** (after `Discard`'s rename, before its fsync): the checked pin at `(i+1, (1, 1))` over the
renamed WAL, unnamed (`wal.ExistFalseOk`) and clean. -/
theorem walPhC_discWin (a : WalA GF) (i : Nat) (w : WalAbs) (d : WalDur) (hns : walNoSaveD d)
    (hcw : walCheckedW w (some d)) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walDiskAtI a.dir (i + 1) { d with named := false } ∗ WalFs.walCleanI a.dir (i + 1))) ⊢
      walPhC a (i + 1, [], true, (W64 1, W64 1)) w := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [walPhC, walFreshPin]
  iintro ⟨Hd, #Hcl⟩
  iexists some { d with named := false }
  iunfold WalFs.walDiskAtI at Hd
  isplitl [Hd]
  · iexact Hd
  isplitr
  · ipureintro
    refine ⟨?_, Or.inr ⟨_, rfl, hns.toW.1, rfl⟩, fun d' h' => ?_, ⟨fun _ h => (by cases h), fun _ => (by decide)⟩⟩
    · rcases hcw with h | ⟨md, d', hw, hd', hmd⟩
      · exact Or.inl h
      · cases hd'; exact Or.inr ⟨md, _, hw, rfl, hmd⟩
    · cases h'; exact hns.toW
  iright; ileft; iframe Hcl; ipureintro; intro d' h'; cases h'; exact hns

/-- **The end's content** (after `Discard`'s fsync): the checked pin at `(i+2, (0, 1))` at `.none`, no WAL. -/
theorem walPhC_discEnd (a : WalA GF) (i : Nat) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     WalFs.walAbsentI a.dir (i + 2)) ⊢ walPhC a (i + 2, [], true, (W64 0, W64 1)) .none := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [walPhC, walFreshPin]
  iintro Hd
  iexists none
  iunfold WalFs.walAbsentI at Hd
  isplitl [Hd]
  · iexact Hd
  isplitr
  · ipureintro
    refine ⟨Or.inl rfl, Or.inl rfl, fun d h => ?_, ⟨fun h => ?_, fun h => absurd rfl h⟩⟩
    · cases h
    · exact absurd h (by decide)
  ileft; ipureintro; rfl

/-- **`Discard`'s first update on the store** (`wal.Discard.spec`'s `AU₁`, an `osAUncX`), at a clean content
(`ic.1 = 1`): the WAL at `v.1` renamed away, unnamed at `v.1 + 1`; the store moved to the checked pin there
(`walPhC_discWin`), clean by the update's post's wand; code's witness at that pin. -/
theorem walDiscAU1 (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γnm γds γtw : GName)
    (w : WalAbs) (v : Nat × WalHist × Bool × (w64 × w64)) (hfr : ∃ k : WalFresh, w.fresh? = some k)
    (hv : v.2.1.length ≤ 1) (hb : v.2.2.1 = true) (h1 : v.2.2.2.1 = W64 1) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) (token γtw) ⊢
      walRmShot γds -∗ ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ ghostVar γk (1 : Qp).half.half v -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       osAUncX (L := hG.goose_localGS) (fun d : WalDur => WalFs.walDiskAtI a.dir v.1 d)
        (fun d (_ : Unit) => iprop(WalFs.walDiskAtI a.dir (v.1 + 1) { d with named := false } ∗
          □ (WalFs.walCleanI a.dir v.1 -∗ WalFs.walCleanI a.dir (v.1 + 1))))
        (fun _ _ => walRWF γw γk γhw w (some (v.1 + 1, true, (W64 1, W64 1)))) WalFs.walAuMask) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hs #Hrm Hc
  iapply osAUncX_coiter _ _ _
    iprop(ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ ghostVar γk (1 : Qp).half.half v) WalFs.walAuMask $$ [] Hc
  iintro !> ⟨Hg, Hp, Hk⟩
  unfold osAUncXPre
  iintro Hnc
  imod walStoreF_accW a X (token γtw) γw γk γhw γnm γds w v WalFs.walAuMask walStoreN_sub_walAuMask hfr hv
    $$ [Hs Hg Hp Hk Hnc] with ⟨Hnc, Hc, Hm, HX, Hcl⟩
  · iframe Hs Hg Hp Hk Hnc
  icases walPhC_discView a v w hb h1 $$ Hc with ⟨%d, Hd, #Hcl0, %hd, Hback⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hmc
  iexists d
  iframe Hd Hnc
  isplit
  · iintro Hd
    imod Hmc with -
    ihave Hc := Hback $$ Hd
    iapply Hcl $$ %v %w %hfr Hc Hm HX
  · iintro %o ⟨Hd, #Hw⟩
    ihave #Hcl1 := Hw $$ Hcl0
    imod Hmc with -
    imod Hcl $$ %(v.1 + 1, ([] : WalHist), true, (W64 1, W64 1)) %w %hfr [Hd] [] HX with ⟨Hg, Hp, Hk⟩
    · iapply walPhC_discWin a v.1 w d hd.1 hd.2
      iframe Hd Hcl1
    · iapply walNmC_pin1 a γnm γds (v.1 + 1) true (W64 1, W64 1) w (Or.inr rfl) $$ Hrm
    imodintro
    simp only [walRWF]
    iframe Hg Hp Hk
    ipureintro; exact hfr

/-- **`Discard`'s second update on the store** (`wal.Discard.spec`'s `AU₂`, crash-aware), from the window's checked
pin at `(i+1, (1, 1))`: no WAL at `i+2`, the store checked at `(i+2, (0, 1))` at `.none`; at `.made md [] 0` the
payload's update (`btfDiscUpd`'s body, at `walAuMask ∖ walStoreN`, borrowing `notCrashed` and the frame `Fd`). -/
theorem walDiscAU2 (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γnm γds γtw : GName)
    (w : WalAbs) (i : Nat) (Fd : IProp GF) (hw : w = .none ∨ ∃ md, w = .made md [] 0) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) (token γtw) ⊢
      walRWF γw γk γhw w (some (i + 1, true, (W64 1, W64 1))) -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ Fd -∗
      (∀ md : WalMeta, notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ Fd -∗ X (.made md [] 0)
        ={WalFs.walAuMask \ ↑walStoreN}=∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Fd ∗ X .none) -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(AU <{ ∃∃ d' : WalDur, WalFs.walDiskAtI a.dir (i + 1) d' }> @ WalFs.walAuMask, ∅
        <{ WalFs.walAbsentI a.dir (i + 2), COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
          (Fd ∗ walRWF γw γk γhw .none (some (i + 2, true, (W64 0, W64 1)))) }>)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hs Hr Hnc HFd Hu
  iunfold walRWF at Hr
  icases Hr with ⟨Hg, Hp, %hfr, Hk⟩
  iauintro
  unfold atomic_acc
  imod walStoreF_accW a X (token γtw) γw γk γhw γnm γds w (i + 1, [], true, (W64 1, W64 1)) WalFs.walAuMask
    walStoreN_sub_walAuMask hfr (by simp) $$ [Hs Hg Hp Hk Hnc] with ⟨Hnc, Hc, Hm, HX, Hcl⟩
  · iframe Hs Hg Hp Hk Hnc
  icases walPhC_discView a (i + 1, [], true, (W64 1, W64 1)) w rfl rfl $$ Hc with ⟨%d, Hd, #Hcl0, %hd, Hback⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hmc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists d
  iframe Hd
  isplit
  · iintro Hd
    imod Hmc with -
    ihave Hc := Hback $$ Hd
    imod Hcl $$ %(i + 1, ([] : WalHist), true, (W64 1, W64 1)) %w %hfr Hc Hm HX with ⟨Hg, Hp, Hk⟩
    imodintro
    iframe Hnc HFd Hu Hg Hp Hk
  · iintro Hd
    imod Hmc with -
    rcases hw with rfl | ⟨md, rfl⟩
    · imod Hcl $$ %(i + 2, ([] : WalHist), true, (W64 0, W64 1)) %(WalAbs.none) %hfr [Hd] [Hm] HX with ⟨Hg, Hp, Hk⟩
      · iapply walPhC_discEnd a i; iexact Hd
      · iapply walNmC_pin_move a γnm γds (i + 1) (i + 2) true true (W64 1, W64 1) (W64 0, W64 1) _ WalAbs.none
          (Or.inr rfl) $$ Hm
      imodintro
      iframe Hnc HFd
      simp only [walRWF]
      iframe Hg Hp Hk
      ipureintro; exact hfr
    · imod Hu $$ %md Hnc HFd HX with ⟨Hnc, HFd, HX⟩
      imod Hcl $$ %(i + 2, ([] : WalHist), true, (W64 0, W64 1)) %(WalAbs.none) %(⟨WalFresh.none, rfl⟩ : ∃ k : WalFresh, WalAbs.none.fresh? = some k) [Hd] [Hm] HX
        with ⟨Hg, Hp, Hk⟩
      · iapply walPhC_discEnd a i; iexact Hd
      · iapply walNmC_pin_move a γnm γds (i + 1) (i + 2) true true (W64 1, W64 1) (W64 0, W64 1) _ WalAbs.none
          (Or.inr rfl) $$ Hm
      imodintro
      iframe Hnc HFd
      simp only [walRWF]
      iframe Hg Hp Hk
      ipureintro; exact ⟨WalFresh.none, rfl⟩

/-- **`wal.Discard(lg, dir)` on the fresh store, from its two updates** (`bootstrap.go:93-101`): `wal.Discard.spec` at
the incarnation `i`, with `AU₁` (result `Q₁`) and `AU₂` (given `Q₁`, returning the frame `Fd` and code's witness checked
at `.none`, `i + 2`) supplied; an error (`fmtErrorOk`), or no WAL, the area back, `Fd` and the witness. The clean
contents' updates are `walDiscAU1`/`walDiscAU2`; the others', `walDiscDirtyF.law`'s. -/
theorem walFreshDiscardG
    (hDis : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Discard.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (a : WalA GF) (γw γk γhw : GName) (i : Nat) (Q₁ : WalDur → IProp GF) (lg : Loc)
    (dir : GoString) (Fd : IProp GF) (hne : @Fs.FsNoErr a.ext) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walAreaFreshAK a dir ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(osAUncX (L := hG.goose_localGS) (fun d : WalDur => WalFs.walDiskAtI a.dir i d)
          (fun d (_ : Unit) => iprop(WalFs.walDiskAtI a.dir (i + 1) { d with named := false } ∗
            □ (WalFs.walCleanI a.dir i -∗ WalFs.walCleanI a.dir (i + 1))))
          (fun d _ => Q₁ d) WalFs.walAuMask ∗
        (∀ d : WalDur, Q₁ d -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
          AU <{ ∃∃ d' : WalDur, WalFs.walDiskAtI a.dir (i + 1) d' }> @ WalFs.walAuMask, ∅
            <{ WalFs.walAbsentI a.dir (i + 2), COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
              (Fd ∗ walRWF γw γk γhw .none (some (i + 2, true, (W64 0, W64 1)))) }>))) }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Discard)) (Val #lg)) (Val #dir))
    {{ (err : GoInterface), RET #err;
        (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) ∨
        (⌜err = GoInterface.nil⌝ ∗ walAreaFreshAK a dir ∗ Fd ∗
          walRWF γw γk γhw .none (some (i + 2, true, (W64 0, W64 1)))) }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hlg, Hak, Hau1, Hau2⟩ HΦ
  iunfold walAreaFreshAK at Hak
  icases Hak with ⟨%hpa, #Hao, #Hdd, Hpath, Hres, Hcp, Htok⟩
  obtain ⟨hdir, hia, hca, hsp⟩ := hpa
  subst hdir
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  have hf := a.fits
  wp_apply (hDis lg a.R a.jr a.r a.dir go!"wal" (1 : Qp) i Q₁
      (iprop(Fd ∗ walRWF γw γk γhw .none (some (i + 2, true, (W64 0, W64 1)))))
      hia hnm (by have := hf.1; omega) hca
      ⟨@Fs.FsNoErr.on a.ext _ hne, pathFits_walTmp hia hf, ⟨by have := hf.1; omega, hf.2⟩⟩)
    $$ [Hpath Hres Hcp Htok Hau1 Hau2] as %err ⟨Hpath, Hcp, Hq⟩
  · iframe Hpath Hres Hcp Htok Hau1 Hau2
    iframe #
  iapply HΦ
  icases Hq with (⟨%he, #Hf, -⟩ | ⟨%he, Hres, Htok, HFd, Hr⟩ | ⟨%he, #Hf, -⟩)
  · ileft; iframe Hf; ipureintro; exact he
  · iright
    isplitr
    · ipureintro; exact he
    iframe HFd Hr
    iunfold walAreaFreshAK
    iframe Hpath Hres Hcp Htok Hao Hdd
    ipureintro; exact ⟨rfl, hia, hca, hsp⟩
  · ileft; iframe Hf; ipureintro; exact he

/-- **The clean contents' two updates** (`walDiscAU1`, `walDiscAU2`) in `walFreshDiscardG`'s form: code's witness at
a value `v` with `ic.1 = 1`, the frame `Fd` and the payload's update. -/
theorem walDiscAUs (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γnm γds γtw : GName)
    (w : WalAbs) (v : Nat × WalHist × Bool × (w64 × w64)) (hfr : ∃ k : WalFresh, w.fresh? = some k)
    (hv : v.2.1.length ≤ 1) (hb : v.2.2.1 = true) (h1 : v.2.2.2.1 = W64 1) (Fd : IProp GF)
    (hw : w = .none ∨ ∃ md, w = .made md [] 0) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) (token γtw) ⊢
      walRmShot γds -∗ ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ ghostVar γk (1 : Qp).half.half v -∗ Fd -∗
      (∀ md : WalMeta, notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ Fd -∗ X (.made md [] 0)
        ={WalFs.walAuMask \ ↑walStoreN}=∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Fd ∗ X .none) -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(osAUncX (L := hG.goose_localGS) (fun d : WalDur => WalFs.walDiskAtI a.dir v.1 d)
          (fun d (_ : Unit) => iprop(WalFs.walDiskAtI a.dir (v.1 + 1) { d with named := false } ∗
            □ (WalFs.walCleanI a.dir v.1 -∗ WalFs.walCleanI a.dir (v.1 + 1))))
          (fun _ _ => walRWF γw γk γhw w (some (v.1 + 1, true, (W64 1, W64 1)))) WalFs.walAuMask ∗
        (∀ d : WalDur, walRWF γw γk γhw w (some (v.1 + 1, true, (W64 1, W64 1))) -∗
          notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
          AU <{ ∃∃ d' : WalDur, WalFs.walDiskAtI a.dir (v.1 + 1) d' }> @ WalFs.walAuMask, ∅
            <{ WalFs.walAbsentI a.dir (v.1 + 2), COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
              (Fd ∗ walRWF γw γk γhw .none (some (v.1 + 2, true, (W64 0, W64 1)))) }>))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hs #Hrm Hc HFd Hu
  isplitl [Hc]
  · iapply walDiscAU1 a X γw γk γhw γnm γds γtw w v hfr hv hb h1 $$ Hs Hrm Hc
  iintro %d Hq Hnc
  iapply walDiscAU2 a X γw γk γhw γnm γds γtw w v.1 Fd hw $$ Hs Hq Hnc HFd Hu

/-- **The WAL's name is free at a checked pin with no WAL** (`ic.1 = 0`: after `Discard`'s fsync), at a program step
(zp3-walcreate, 2026-12-28): the store's fragment says that the directory names no WAL (`walFreshPin_true`), so the
program's part of the area has the name free (`walAreaFreshAK_free`), what `wal.Create.specSrv` starts from. -/
theorem walStoreF_free (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (tok : IProp GF) [Timeless tok]
    (γw γk γhw γnm γds : GName) (w0 : WalAbs) (i : Nat) (ic : w64 × w64) (hic : ic.1 = W64 0) (dir : GoString) :
    ⊢ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) tok -∗
      walRWF γw γk γhw w0 (some (i, true, ic)) -∗ walAreaFreshAK a dir -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walRWF γw γk γhw w0 (some (i, true, ic)) ∗
        walAreaFreshFree a dir := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hinv Hw Hak Hnc
  unfold walStore
  imod inv_acc (show (↑walStoreN : CoPset) ⊆ ⊤ from fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w, Hw', Hrep, HQ⟩ | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases (walRWF_some γw γk γhw w0 i true ic).1 $$ Hw with ⟨Hg, Hp, %hfr, Hk⟩
  icases ghostVar_agree γw _ _ _ _ $$ Hg Hw' with %hw
  subst hw
  obtain ⟨k0, hk0⟩ := hfr
  iunfold walRepR at Hrep
  icases Hrep with (⟨%iw, %Hs, %dr, %ic', -, HK, -⟩ | ⟨%h, #HS, -, -⟩ | Hf)
  · iexfalso; iapply walClosedK_fresh a iw Hs dr ic' w0 k0 hk0 $$ HK
  · iexfalso; iapply walHdl_PS $$ [Hp HS]; iframe Hp HS
  iunfold walFreshK at Hf
  icases Hf with ⟨%k, %hk, Hp', Ht, (⟨-, Hk1, -⟩ | ⟨%i', %b, %ic', Hk2, Hk4, Hpin, Hm⟩ | ⟨%i', %ic', %b', %t, Hk2, -, -⟩)⟩
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk1 with %he
    simp [walUnpinV] at he
  rotate_left
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    simp at he
  icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
  cases he
  icases (walFreshPin_true a i ic w0).1 $$ Hpin with ⟨%o, Hd, %ho, Hcl⟩
  have hon : o = none := by
    by_cases h : o = none
    · exact h
    · exact absurd hic (ho.2.2.2.2 h)
  subst hon
  have hsh : (↑Fs.osShN : CoPset) ⊆ ((⊤ : CoPset) \ ↑walStoreN) \ ↑WalFs.walN := by
    have h1 : (↑walStoreN : CoPset) ## ↑Fs.osShN := ndot_ne_disjoint nroot (by decide)
    have h2 : (↑WalFs.walN : CoPset) ## ↑Fs.osShN := ndot_ne_disjoint nroot (by decide)
    intro q hq
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h1 q ⟨hn, hq⟩⟩,
      fun hn => h2 q ⟨hn, hq⟩⟩
  imod walAreaFreshAK_free a dir i ((⊤ : CoPset) \ ↑walStoreN) walN_walStoreN_top hsh $$ Hak Hnc [Hd]
    with ⟨Hnc, Hd, Hfree⟩
  · iunfold WalFs.walAbsentI; iexact Hd
  iunfold WalFs.walAbsentI at Hd
  imod Hclose $$ [Hw' HQ Hp' Ht Hk2 Hk4 Hd Hcl Hm] with -
  · inext; ileft; iexists w0
    simp only []
    iframe Hw' HQ
    unfold walRepR
    iright; iright
    unfold walFreshK
    iexists k
    iframe Hp' Ht
    isplitr
    · ipureintro; exact hk
    iright; ileft
    iexists i, true, ic
    iframe Hk2 Hk4 Hm
    iapply (walFreshPin_true a i ic w0).2
    iexists none
    isplitl [Hd]
    · iexact Hd
    isplitr
    · ipureintro; exact ho
    ileft; ipureintro; rfl
  imodintro
  iframe Hnc Hfree
  iapply (walRWF_some γw γk γhw w0 i true ic).2
  iframe Hg Hp Hk
  ipureintro; exact ⟨k0, hk0⟩

end acc

end Robust
end EtcdGrove
end Perennial
