/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M1's WAL component; H7-tornstore, 2026-12-09; ledger "#92 H7-tornstore").** `wal.Discard` on the
WAL store's fresh arm at a content that is **not known clean**: code's probed witness after `Unsaved`'s `(true, nil)` at
`ic.1 ≠ 1` (`walWu`'s probed arm at a `.made md [] 0` state: area D's torn files, or a clean WAL), `bootstrap.go:89-101`
at etcd `94728676f`. The clean contents' updates are `WalFreshDiscard.lean`'s.

- `walPhC_probeView`: the probed content's WAL at `i` (nothing saved, the state's metadata), and the content back.
- `walPhC_win`: **the window** (after `AU₁`'s rename, before `AU₂`'s fsync): the checked pin at the window's tag
  `(i+1, (2, 1))` (`walWinTag`) over the renamed WAL, unnamed and not known clean. The abstract state stays
  `.made md [] 0`: moving it to `none` changes the payload (`btfDiscUpd`), which needs `notCrashed`, and `AU₁`'s
  `osAUncX` hands it back before its commit (`osAUncXPre`); `AU₂` moves it, as at a clean content (`walDiscAU2`).
  The window's crash is `walNoneT` (`walFreshPin_restW`, `walUnnTornAt_crash`).
- `walDiscAU1D`, `walDiscAU2D`: the two updates, with a frame `R` carried from the first to the second.

Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalFreshDiscard

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc WalFs go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.etcdserver

section dirty
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The probed content's WAL** at `ic.1 ≠ 1` and a `.made md [] 0` state (`walRestAtN`'s `.made` arm: clean, or
area D's files with the view raised), or (#92 tornwin stage 2) at `.none` and the `(2, 0)` probe (`walUnnP`): the WAL at
`i`, nothing saved, of the state's metadata, and the content back. -/
theorem walPhC_probeView (a : WalA GF) (i : Nat) (t : WalOp) (ic : w64 × w64) (w : WalAbs)
    (h1 : ic.1 ≠ W64 1) (hw : (∃ md, w = .made md [] 0) ∨ (w = .none ∧ ic = (W64 2, W64 0))) :
    walPhC a (i, [t], true, ic) w ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ ⌜walNoSaveD d ∧ ∀ md, w = .made md [] 0 → d.metadata = md⌝ ∗
        (WalFs.walDiskAtI a.dir i d -∗ walPhC a (i, [t], true, ic) w))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases hw with ⟨md, rfl⟩ | ⟨rfl, rfl⟩
  rotate_left
  · -- (#92 tornwin stage 2) the `(2, 0)` probe: the unnamed WAL
    simp only [walPhC]
    rw [walProbeC_true20]
    iintro Hc
    icases walUnnP_view a i t .none $$ Hc with ⟨-, %d, Hd, %hd, -, Hback⟩
    iexists d
    iunfold WalFs.walDiskAtI
    iframe Hd
    isplitr
    · ipureintro; exact ⟨hd.1, fun md h => by cases h⟩
    iexact Hback
  simp only [walPhC, walProbeC]
  rw [if_neg h1]
  by_cases h2' : ic.1 = W64 2
  · rw [if_pos h2']
    unfold walUnnPT walUnnP
    iintro ⟨%id, %cid, -, %h, -⟩
    cases h
  rw [if_neg h2']
  by_cases h2 : ic.2 = W64 2
  · -- (#92 H7-gnm) a minted store's area-D probe: `walRestDN`
    rw [if_pos h2]
    iintro Hc
    icases walRestDN_view a i (.made md [] 0) $$ Hc with ⟨%d, Hd, %hd, Hback⟩
    obtain ⟨-, hns, md', hw, hmd⟩ := hd
    cases hw
    iexists d
    iframe Hd
    isplitr
    · ipureintro; exact ⟨hns, fun md h => by cases h; exact hmd⟩
    iexact Hback
  rw [if_neg h2]
  simp only [walRestAtN, walNilAtN]
  iintro ⟨%hm, (⟨%d, Hd, #Hcl, %hd⟩ | ⟨%σ, %id, %cid, Hk, %hmd⟩)⟩
  · iexists d
    iframe Hd
    isplitr
    · ipureintro; exact ⟨hd.1, fun md' h => by cases h; exact hd.2⟩
    iintro Hd
    isplitr
    · ipureintro; exact hm
    ileft
    iexists d
    iframe Hd Hcl
    ipureintro; exact hd
  · unfold walFilesKN
    icases Hk with ⟨%d, Hd, #Hn, #Hs, %hf, #Hpl⟩
    iexists d
    iframe Hd
    isplitr
    · ipureintro
      exact ⟨⟨by simpa [walSrvHist] using hf.1.1, hf.2.1, ⟨id, cid, hf.1.2.2.2.2.2.1⟩, hf.1.2.2.2.2.2.2.1,
        hf.2.2.1⟩, fun md' h => by cases h; exact hf.1.2.2.2.2.2.1.trans hmd.symm⟩
    iintro Hd
    isplitr
    · ipureintro; exact hm
    iright
    iexists σ, id, cid
    isplitl [Hd]
    · try unfold walFilesKN
      iexists d
      iframe Hd Hn Hs Hpl
      ipureintro; exact hf
    ipureintro; exact hmd

/-- **The window's content** (after `Discard`'s rename, before its fsync, at a content not known clean): the checked
pin at the window's tag `(j, (2, 1))` (`walWinTag`) over the renamed WAL, unnamed (`wal.ExistFalseOk`), nothing saved,
of the state's metadata, at a `.made` state or (#92 tornwin stage 2) at `.none`; no cleanliness asked. -/
theorem walPhC_win (a : WalA GF) (j : Nat) (w : WalAbs) (d : WalDur)
    (hd : walNoSaveD d ∧ ∀ md, w = .made md [] 0 → d.metadata = md) (hw : w = .none ∨ ∃ md, w = .made md [] 0) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     WalFs.walDiskAtI a.dir j { d with named := false }) ∗ walPreOk a ⊢
      walPhC a (j, [], true, (W64 2, W64 1)) w := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [walPhC, walFreshPin]
  iintro ⟨Hd, #Hpo⟩
  iexists some { d with named := false }
  iunfold WalFs.walDiskAtI at Hd
  isplitl [Hd]
  · iexact Hd
  isplitr
  · ipureintro
    refine ⟨?_, Or.inr ⟨_, rfl, hd.1.1, rfl⟩, fun d' h' => by cases h'; exact hd.1, fun _ h => by cases h⟩
    rcases hw with rfl | ⟨md, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨md, _, rfl, rfl, hd.2 md rfl⟩
  iright; iright
  iframe Hpo
  ipureintro
  unfold walWinTag
  exact ⟨rfl, hw, _, rfl, rfl⟩

/-- **The window's WAL** (`AU₂`'s view): the WAL at `j` the window's checked pin holds (`ic.1 ≠ 0`), and the content
back. -/
theorem walPhC_winView (a : WalA GF) (j : Nat) (w : WalAbs) :
    walPhC a (j, [], true, (W64 2, W64 1)) w ⊢ (letI := a.ext; letI := a.semOk; letI := a.has;
      letI := a.W
      iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir j d ∗
        (WalFs.walDiskAtI a.dir j d -∗ walPhC a (j, [], true, (W64 2, W64 1)) w))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [walPhC, walFreshPin]
  iintro ⟨%o, Hd, %ho, #Hcl⟩
  obtain ⟨hcw, hef, hns, hic⟩ := ho
  cases o with
  | none => exact absurd rfl (hic (by decide))
  | some d =>
    iexists d
    iunfold WalFs.walDiskAtI
    isplitl [Hd]
    · iexact Hd
    iintro Hd
    iexists some d
    iframe Hd Hcl
    ipureintro; exact ⟨hcw, hef, hns, hic⟩

/-- **`Discard`'s first update on the store at a content not known clean** (`wal.Discard.spec`'s `AU₁`, an `osAUncX`),
from code's probed witness at `ic.1 ≠ 1` and a `.made md [] 0` state, or (#92 tornwin stage 2) at `.none` and the `(2, 0)`
probe: the WAL at `i` renamed away, unnamed at `i + 1`; the store moved to the window (`walPhC_win`, the checked pin at
`(i+1, (2, 1))`, the state unchanged); code's witness there, and the frame `R` carried through. -/
theorem walDiscAU1D (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName)
    (w : WalAbs) (i : Nat) (t : WalOp) (ic : w64 × w64) (h1 : ic.1 ≠ W64 1)
    (hw : (∃ md, w = .made md [] 0) ∨ (w = .none ∧ ic = (W64 2, W64 0))) (R : IProp GF) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ⊢
      walRmShot γds -∗ ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ walHdlP γhw2 ∗
        ghostVar γk (1 : Qp).half.half (i, [t], true, ic) -∗ R -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       osAUncX (L := hG.goose_localGS) (fun d : WalDur => WalFs.walDiskAtI a.dir i d)
        (fun d (_ : Unit) => iprop(WalFs.walDiskAtI a.dir (i + 1) { d with named := false } ∗
          □ (WalFs.walCleanI a.dir i -∗ WalFs.walCleanI a.dir (i + 1))))
        (fun _ _ => iprop(walRWF γw γk γhw γhw2 w (some (i + 1, true, (W64 2, W64 1))) ∗ R))
        WalFs.walAuMask) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  have hfr : ∃ k : WalFresh, w.fresh? = some k := by
    rcases hw with ⟨md, rfl⟩ | ⟨rfl, -⟩
    · exact ⟨WalFresh.unsaved md, rfl⟩
    · exact ⟨WalFresh.none, rfl⟩
  have hw' : w = .none ∨ ∃ md, w = .made md [] 0 := by
    rcases hw with h | ⟨h, -⟩
    · exact Or.inr h
    · exact Or.inl h
  iintro #Hs #Hrm Hc HR
  ihave HP : iprop((ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ walHdlP γhw2 ∗
      ghostVar γk (1 : Qp).half.half (i, [t], true, ic)) ∗ R) $$ [Hc HR]
  · isplitl [Hc]
    · iexact Hc
    · iexact HR
  iapply osAUncX_coiter _ _ _
    iprop((ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ walHdlP γhw2 ∗
      ghostVar γk (1 : Qp).half.half (i, [t], true, ic)) ∗ R) WalFs.walAuMask $$ [] HP
  iintro !> ⟨⟨Hg, Hp, Hp2, Hk⟩, HR⟩
  unfold osAUncXPre
  iintro Hnc
  imod walStoreF_accW a X (token γtw) γw γk γhw γhw2 γnm γds w (i, [t], true, ic) WalFs.walAuMask
    walStoreN_sub_walAuMask hfr (by simp) $$ [Hs Hg Hp Hp2 Hk Hnc] with ⟨Hnc, #Hpo, Hc, Hm, HX, Hcl⟩
  · iframe Hs Hg Hp Hp2 Hk Hnc
  icases walPhC_probeView a i t ic w h1 hw $$ Hc with ⟨%d, Hd, %hd, Hback⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hmc
  iexists d
  iframe Hd Hnc
  isplit
  · iintro Hd
    imod Hmc with -
    ihave Hc := Hback $$ Hd
    imod Hcl $$ %(i, [t], true, ic) %w %hfr Hc Hm HX with ⟨Hg, Hp, Hp2, Hk⟩
    imodintro
    try dsimp only
    iframe HR Hg Hp Hp2 Hk
  · iintro %o ⟨Hd, -⟩
    imod Hmc with -
    imod Hcl $$ %(i + 1, ([] : WalHist), true, (W64 2, W64 1)) %w %hfr [Hd] [] HX with ⟨Hg, Hp, Hp2, Hk⟩
    · iapply walPhC_win a (i + 1) w d hd hw'
      iframe Hd Hpo
    · iapply walNmC_pin1 a γnm γds (i + 1) true (W64 2, W64 1) w (Or.inr rfl) $$ Hrm
    imodintro
    simp only [walRWF]
    iframe HR Hg Hp Hp2 Hk
    ipureintro; exact hfr

/-- **`Discard`'s second update on the store from the window** (`wal.Discard.spec`'s `AU₂`, crash-aware): from code's
witness at the window's pin `(i+1, (2, 1))`, no WAL at `i+2`; the payload's update (`btfDiscUpd`'s body, at
`walAuMask ∖ walStoreN`, borrowing `notCrashed` and the frame `Fd`) takes the state from `.made md [] 0` to `none` (#92
tornwin stage 2: at `.none` it is not fired, the state already `none`); the store checked at `(i+2, (0, 1))`
(`walPhC_discEnd`). -/
theorem walDiscAU2D (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName)
    (w : WalAbs) (hw : w = .none ∨ ∃ md, w = .made md [] 0) (i : Nat) (Fd : IProp GF) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ⊢
      walRWF γw γk γhw γhw2 w (some (i + 1, true, (W64 2, W64 1))) -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ Fd -∗
      (∀ md : WalMeta, notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ Fd -∗ X (.made md [] 0)
        ={WalFs.walAuMask \ ↑walStoreN}=∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Fd ∗ X .none) -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(AU <{ ∃∃ d' : WalDur, WalFs.walDiskAtI a.dir (i + 1) d' }> @ WalFs.walAuMask, ∅
        <{ WalFs.walAbsentI a.dir (i + 2), COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
          (Fd ∗ walRWF γw γk γhw γhw2 .none (some (i + 2, true, (W64 0, W64 1)))) }>)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hs Hr Hnc HFd Hu
  iunfold walRWF at Hr
  icases Hr with ⟨Hg, Hp, Hp2, %hfr, Hk⟩
  iauintro
  unfold atomic_acc
  imod walStoreF_accW a X (token γtw) γw γk γhw γhw2 γnm γds w (i + 1, [], true, (W64 2, W64 1)) WalFs.walAuMask
    walStoreN_sub_walAuMask hfr (by simp) $$ [Hs Hg Hp Hp2 Hk Hnc] with ⟨Hnc, #Hpo, Hc, Hm, HX, Hcl⟩
  · iframe Hs Hg Hp Hp2 Hk Hnc
  icases walPhC_winView a (i + 1) w $$ Hc with ⟨%d, Hd, Hback⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hmc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists d
  iframe Hd
  isplit
  · iintro Hd
    imod Hmc with -
    ihave Hc := Hback $$ Hd
    imod Hcl $$ %(i + 1, ([] : WalHist), true, (W64 2, W64 1)) %w %hfr Hc Hm HX
      with ⟨Hg, Hp, Hp2, Hk⟩
    imodintro
    iframe Hnc HFd Hu Hg Hp Hp2 Hk
  · iintro Hd
    imod Hmc with -
    ihave HX' : iprop(|={WalFs.walAuMask \ ↑walStoreN}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Fd ∗
        X .none) $$ [Hu Hnc HFd HX]
    · rcases hw with rfl | ⟨md, rfl⟩
      · imodintro; iframe Hnc HFd HX
      · iapply Hu $$ %md Hnc HFd HX
    imod HX' with ⟨Hnc, HFd, HX⟩
    imod Hcl $$ %(i + 2, ([] : WalHist), true, (W64 0, W64 1)) %(WalAbs.none) %(⟨WalFresh.none, rfl⟩ : ∃ k : WalFresh, WalAbs.none.fresh? = some k) [Hd] [Hm] HX
      with ⟨Hg, Hp, Hp2, Hk⟩
    · iapply walPhC_discEnd a i; iexact Hd
    · iapply walNmC_pin_move a γnm γds (i + 1) (i + 2) true true (W64 2, W64 1) (W64 0, W64 1) w
        WalAbs.none (Or.inr rfl) $$ Hm
    imodintro
    iframe Hnc HFd
    simp only [walRWF]
    iframe Hg Hp Hp2 Hk
    ipureintro; exact ⟨WalFresh.none, rfl⟩

end dirty

end Robust
end EtcdGrove
end Perennial
