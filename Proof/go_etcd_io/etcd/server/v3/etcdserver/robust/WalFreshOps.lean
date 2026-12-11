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
- `wal.ValidSnapshotEntries.tornLawF.law`: the fresh store's analogue of `tornLawL.law`: at area D's files, nothing
  cut and a pre-crash history with at most a lone snapshot record (`snapLone`, #92 D22), `ValidSnapshotEntries` returns only
  index-0 snapshot pairs; proved (`tornLawF_holds`, `WalFreshTornF.lean`).

Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalCreateOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalOpenLent
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Unsaved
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
def walRWP (γw γk γhw γhw2 : GName) (w : WalAbs) (i : Nat) (b : Bool) (ic : w64 × w64) : IProp GF :=
  iprop(ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ walHdlP γhw2 ∗ ⌜∃ k : WalFresh, w.fresh? = some k⌝ ∗
    ∃ t : WalOp, ghostVar γk (1 : Qp).half.half (i, [t], b, ic))

instance walRWP_timeless (γw γk γhw γhw2 : GName) (w : WalAbs) (i : Nat) (b : Bool) (ic : w64 × w64) :
    Timeless (walRWP (GF := GF) γw γk γhw γhw2 w i b ic) := by
  unfold walRWP; infer_instance

/-- `walProbeC` at `Exist`'s and the probe's `ic = (0, 0)`: the WAL at rest with area D's view raised (`walRestAtN`). -/
theorem walProbeC_true0 (a : WalA GF) (i : Nat) (t : WalOp) (w : WalAbs) :
    walProbeC a i true (W64 0, W64 0) t w = walRestAtN a i w := by
  simp only [walProbeC]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]

theorem walProbeC_true1 (a : WalA GF) (i : Nat) (t : WalOp) (w : WalAbs) :
    walProbeC a i true (W64 1, W64 0) t w = walRestNC a i w := by
  simp only [walProbeC]
  exact if_pos trivial

/-- (#92 H7-gnm) `walProbeC` at `ic = (0, 2)`: area D's files alone, the view raised (`walRestDN`). -/
theorem walProbeC_true2 (a : WalA GF) (i : Nat) (t : WalOp) (w : WalAbs) :
    walProbeC a i true (W64 0, W64 2) t w = walRestDN a i w := by
  simp only [walProbeC]
  rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]

/-- (#92 tornwin stage 2; tornwin-md) `walProbeC` at `ic = (2, 0)`: the unnamed WAL at `.none` of the ids the op `t`
records (`walUnnPT`). -/
theorem walProbeC_true20 (a : WalA GF) (i : Nat) (t : WalOp) (w : WalAbs) :
    walProbeC a i true (W64 2, W64 0) t w = walUnnPT a i t w := by
  simp only [walProbeC]
  rw [if_neg (by decide), if_pos (by decide)]

/-- The pinned arm's named-mark state, unfolded. -/
theorem walNmC_pin (a : WalA GF) (γnm γds : GName) (i : Nat) (b : Bool) (ic : w64 × w64) (w : WalAbs) :
    walNmC a γnm γds (i, ([] : WalHist), b, ic) w ⊣⊢
      iprop((⌜b = false ∨ ic.2 = W64 1⌝ ∗ walRmShot γds) ∨ walNoNamedG γnm) := by
  first | exact .rfl | (simp only [walNmC]; done) | (simp only [walNmC]; exact .rfl)

/-- The probed arm's named-mark state, unfolded. -/
theorem walNmC_probe (a : WalA GF) (γnm γds : GName) (i : Nat) (t : WalOp) (b : Bool) (ic : w64 × w64) (w : WalAbs) :
    walNmC a γnm γds (i, [t], b, ic) w ⊣⊢ iprop(walNoNamedG γnm ∨
      (walMintedAt a γnm i ∗ ⌜(ic.1 = W64 1 ∨ ic.2 = W64 2 ∨ b = false) ∧ ∃ md, w = .made md [] 0⌝)) := by
  first | exact .rfl | (simp only [walNmC]; done) | (simp only [walNmC]; exact .rfl)

/-- A WAL whose view is named is not one `Exist` may answer `false` on. -/
theorem walNotEFO_named {d : WalDur} (h : d.named = true) : ¬ wal.ExistFalseOk (some d) := by
  rintro (h0 | ⟨d', hd', -, hn⟩)
  · cases h0
  · cases hd'
    rw [h] at hn
    cases hn

/-- (#92 H7-gnm) **Raising a minted store's WAL at rest** (the probe of a minted store, `walStoreF_probe`): a `.made`
WAL at rest at `i` whose name is durable (`walMintedAt`'s `walNamed`) has its view raised to named: clean, `walRestNC`;
area D's files, `walRestDN`. -/
theorem walRestAt_raiseM (a : WalA GF) (γnm : GName) (i : Nat) (w : WalAbs) (E : CoPset)
    (hE : (↑WalFs.walN : CoPset) ⊆ E) (hw : ∃ md, w = .made md [] 0) :
    walAreaInv a ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walMintedAt a γnm i ∗ walRestAt a i w ⊢
      |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ (walRestNC a i w ∨ walRestDN a i w) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · exfalso; obtain ⟨md, h⟩ := hw; cases h
  rotate_left
  · exfalso; obtain ⟨md', h⟩ := hw; cases h
  simp only [walRestAt, walNilAt]
  iintro ⟨#Hai, Hnc, #Hmi, %hm, (⟨%d, Hd, #Hcl, %hd⟩ | ⟨%σ, %id, %cid, Hk, %hmd, #Hpl⟩)⟩
  · iunfold walAreaInv at Hai
    icases Hai with ⟨#Hinv, -⟩
    iunfold walMintedAt at Hmi
    icases Hmi with ⟨-, #Hn⟩
    iunfold WalFs.walDiskAtI at Hd
    imod WalFs.walDirIsI_raiseNamed (L := hG.goose_localGS) walCodec walSrvMr a.R a.jr a.r E hE a.dir i d
      $$ Hinv Hnc Hn Hd with ⟨Hnc, Hd⟩
    imodintro
    iframe Hnc
    ileft
    simp only [walRestNC]
    isplitr
    · ipureintro; exact hm
    iexists { d with named := true }
    isplitl [Hd]
    · iunfold WalFs.walDiskAtI; iexact Hd
    iframe Hcl
    ipureintro; exact ⟨hd.1, hd.2, rfl⟩
  · imod walFilesK_raise a id cid i σ E hE $$ [Hai Hnc Hk] with ⟨Hnc, Hk⟩
    · iframe Hai Hnc Hk Hpl
    imodintro
    iframe Hnc
    iright
    simp only [walRestDN]
    isplitr
    · ipureintro; exact hm
    iexists σ, id, cid
    iframe Hk
    ipureintro; exact hmd

/-- **The probe step** (ledger "the fresh arm's probed phase", 2026-12-09; any mask holding the store's): code's
unpinned witness and the store give code's probe witness at the incarnation `i` the store's WAL at rest holds
(`walRepC_restAt`), the store moved to its probed phase there (`walProbeC … true`, the WAL at rest unchanged, area D's view
raised to named, `walRestAt_raise`); the generation running (`notCrashed`), the store is not crashed. The tag is the
probed value's (`[.drop 0]`). (#92 H7-gnm, 2026-12-09) Unminted, `ic = (0, 0)`; minted (`walBootF` on a durably
named blank WAL), the view raised with the WAL's `walNamed` (`walRestAt_raiseM`): clean at `(1, 0)` (`walRestNC`), area
D's files at `(0, 2)` (`walRestDN`), so `Exist` cannot answer `false` on a minted store. -/
theorem walStoreF_probe (a : WalA GF) (Q : WalAbs → IProp GF) [∀ w, Timeless (Q w)] (tok : IProp GF)
    [Timeless tok] (γw γk γhw γhw2 γnm γds : GName) (w : WalAbs) (E : CoPset) (hE : (↑walStoreN : CoPset) ⊆ E)
    (hEw : (↑WalFs.walN : CoPset) ⊆ E \ ↑walStoreN) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ Q w)) tok ∗
      walRWF γw γk γhw γhw2 w none ∗ walAreaInv a ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ⊢ |={E}=>
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ∃ (i : Nat) (ic : w64 × w64),
        ⌜ic = (W64 0, W64 0) ∨ ic = (W64 1, W64 0) ∨ ic = (W64 0, W64 2) ∨ ic = (W64 2, W64 0)⌝ ∗
        walRWP γw γk γhw γhw2 w i true ic := by
  iintro ⟨#Hinv, Hw, #Hai, Hnc⟩
  unfold walStore
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w', Hw', Hrep, HQ⟩ | ⟨#Hcr, Ht⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  simp only [walRWF]
  icases Hw with ⟨Hg, Hp, Hp2, %hfr, Hk⟩
  icases ghostVar_agree γw _ _ _ _ $$ Hg Hw' with %hw
  subst hw
  obtain ⟨k0, hk0⟩ := hfr
  iunfold walRepR at Hrep
  icases Hrep with (⟨%iw, %Hs, %dr, %ic', -, HK, -, -⟩ | ⟨%h, HS, -, -⟩ | ⟨Hf, Hq2f⟩)
  · iexfalso; iapply walClosedK_fresh a iw Hs dr ic' w k0 hk0 $$ HK
  · iexfalso; iapply walHdlCur_P $$ [Hp HS]; iframe Hp HS
  iunfold walFreshK at Hf
  icases Hf with ⟨%k, %hk, Hp', Ht, (⟨Hc, Hk2, Hk4⟩ | ⟨%i', %b, %ic', Hk2, -, -⟩ | ⟨%i', %ic', %b', %t, Hk2, -, -⟩)⟩
  rotate_left
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    simp [walUnpinV] at he
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    simp [walUnpinV] at he
  -- the probed content and its mark state, at the tag `ic` the mark decides
  ihave Hpc : iprop(|={E \ ↑walStoreN}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      ∃ (i : Nat) (ic : w64 × w64) (t : WalOp),
        ⌜ic = (W64 0, W64 0) ∨ ic = (W64 1, W64 0) ∨ ic = (W64 0, W64 2) ∨ ic = (W64 2, W64 0)⌝ ∗
        walProbeC a i true ic t w ∗ walNmC a γnm γds (i, [t], true, ic) w) $$ [Hc Hnc]
  · iunfold walUnpinC at Hc
    icases Hc with (⟨Hnn, Hc⟩ | ⟨%i, #Hmi, Hc, %hmd⟩ | ⟨Hnn, %i, Hc⟩)
    rotate_right
    · -- (#92 tornwin stage 2) the unnamed WAL at `.none`: the probe at `(2, 0)`, unminted; (tornwin-md) the op slot
      -- records its ids
      iunfold walUnnPE at Hc
      icases Hc with ⟨%id, %cid, Hc⟩
      imodintro
      iframe Hnc
      iexists i, (W64 2, W64 0), (.drop ⟨id, cid, W64 0⟩)
      isplitr
      · ipureintro; exact Or.inr (Or.inr (Or.inr rfl))
      isplitl [Hc]
      · rw [walProbeC_true20]
        unfold walUnnPT
        iexists id, cid
        iframe Hc
        ipureintro; rfl
      iapply (walNmC_probe a γnm γds i _ true (W64 2, W64 0) w).2
      ileft; iexact Hnn
    · icases (walRepC_restAt a w k hk).1 $$ Hc with ⟨%i, Hc⟩
      imod walRestAt_raise a i w _ hEw $$ [Hai Hnc Hc] with ⟨Hnc, Hc⟩
      · iframe Hai Hnc Hc
      imodintro
      iframe Hnc
      iexists i, (W64 0, W64 0), (.drop ⟨W64 0, W64 0, W64 0⟩)
      isplitr
      · ipureintro; exact Or.inl rfl
      isplitl [Hc]
      · rw [walProbeC_true0]; iexact Hc
      iapply (walNmC_probe a γnm γds i _ true (W64 0, W64 0) w).2
      ileft; iexact Hnn
    · imod walRestAt_raiseM a γnm i w _ hEw hmd $$ [Hai Hnc Hmi Hc] with ⟨Hnc, (Hc | Hc)⟩
      · iframe Hai Hnc Hmi Hc
      · imodintro
        iframe Hnc
        iexists i, (W64 1, W64 0), (.drop ⟨W64 0, W64 0, W64 0⟩)
        isplitr
        · ipureintro; exact Or.inr (Or.inl rfl)
        isplitl [Hc]
        · rw [walProbeC_true1]; iexact Hc
        iapply (walNmC_probe a γnm γds i _ true (W64 1, W64 0) w).2
        iright
        iframe Hmi
        ipureintro; exact ⟨Or.inl rfl, hmd⟩
      · imodintro
        iframe Hnc
        iexists i, (W64 0, W64 2), (.drop ⟨W64 0, W64 0, W64 0⟩)
        isplitr
        · ipureintro; exact Or.inr (Or.inr (Or.inl rfl))
        isplitl [Hc]
        · rw [walProbeC_true2]; iexact Hc
        iapply (walNmC_probe a γnm γds i _ true (W64 0, W64 2) w).2
        iright
        iframe Hmi
        ipureintro; exact ⟨Or.inr (Or.inl rfl), hmd⟩
  imod Hpc with ⟨Hnc, %i, %ic, %t, %hic, Hc, Hm⟩
  ihave Hk3 := (ghostVar_split_half γk (1 : Qp).half _).2 $$ [Hk4 Hk]
  · isplitl [Hk4]
    · iexact Hk4
    · iexact Hk
  ihave Hk1 := (ghostVar_split_half γk 1 _).2 $$ [Hk2 Hk3]
  · isplitl [Hk2]
    · iexact Hk2
    · iexact Hk3
  imod ghostVar_update ((i, [t], true, ic) : Nat × WalHist × Bool × (w64 × w64))
    γk _ $$ Hk1 with Hk1
  icases (ghostVar_split_half γk 1 _).1 $$ Hk1 with ⟨Hk2, Hk⟩
  icases (ghostVar_split_half γk (1 : Qp).half _).1 $$ Hk with ⟨Hk4, Hkc⟩
  imod Hclose $$ [Hw' Hp' Hq2f Ht Hk2 Hk4 Hc Hm HQ] with -
  · inext; ileft; iexists w
    iframe Hw' HQ
    unfold walRepR
    iright; iright
    iframe Hq2f
    unfold walFreshK
    iexists k
    iframe Hp' Ht
    isplitr
    · ipureintro; exact hk
    iright; iright
    iexists i, ic, true, t
    iframe Hk2 Hk4 Hc Hm
  imodintro
  iframe Hnc
  iexists i, ic
  isplitr
  · ipureintro; exact hic
  unfold walRWP
  iframe Hg Hp Hp2
  isplitr
  · ipureintro; exact ⟨k0, hk0⟩
  iexists t
  iexact Hkc

/-- **The unprobe step** (H7-discard, 2026-12-09; for `walUnsavedLensF.law`, whose witness is `walRWF`): code's probe
witness at `(i, b, ic)` and the store give code's unpinned witness back, the store moved to its unpinned arm with the
WAL at rest (`walProbeC_rest`, `walRepC_restAt`), the mark state kept (`walUnpinC`); nothing else changes. -/
theorem walStoreF_unprobe (a : WalA GF) (Q : WalAbs → IProp GF) [∀ w, Timeless (Q w)] (tok : IProp GF)
    [Timeless tok] (γw γk γhw γhw2 γnm γds : GName) (w : WalAbs) (i : Nat) (b : Bool) (ic : w64 × w64) (E : CoPset)
    (hE : (↑walStoreN : CoPset) ⊆ E) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ Q w)) tok ∗
      walRWP γw γk γhw γhw2 w i b ic ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ⊢ |={E}=>
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walRWF γw γk γhw γhw2 w none := by
  iintro ⟨#Hinv, Hw, Hnc⟩
  unfold walStore
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w', Hw', Hrep, HQ⟩ | ⟨#Hcr, Ht⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  unfold walRWP
  icases Hw with ⟨Hg, Hp, Hp2, %hfr, %t, Hk⟩
  icases ghostVar_agree γw _ _ _ _ $$ Hg Hw' with %hw
  subst hw
  obtain ⟨k0, hk0⟩ := hfr
  iunfold walRepR at Hrep
  icases Hrep with (⟨%iw, %Hs, %dr, %ic', -, HK, -, -⟩ | ⟨%h, HS, -, -⟩ | ⟨Hf, Hq2f⟩)
  · iexfalso; iapply walClosedK_fresh a iw Hs dr ic' w k0 hk0 $$ HK
  · iexfalso; iapply walHdlCur_P $$ [Hp HS]; iframe Hp HS
  iunfold walFreshK at Hf
  icases Hf with ⟨%k, %hk, Hp', Ht, (⟨-, -, Hk4⟩ | ⟨%i', %b', %ic', -, Hk4, -⟩ | ⟨%i', %ic', %b', %t', Hk2, Hk4, Hc, Hm⟩)⟩
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk4 with %he
    simp [walUnpinV] at he
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk4 with %he
    simp at he
  icases ghostVar_agree γk _ _ _ _ $$ Hk Hk4 with %he
  ihave Hc := walProbeC_restU a i' b' ic' t' w $$ Hc
  ihave Hu : walUnpinC a γnm w $$ [Hc Hm]
  · unfold walUnpinC
    icases (walNmC_probe a γnm γds i' t' b' ic' w).1 $$ Hm with (Hnn | ⟨#Hmi, %hm⟩)
    · icases Hc with (Hc | Hc)
      · ileft
        iframe Hnn
        iapply (walRepC_restAt a w k hk).2
        iexists i'; iexact Hc
      · -- (#92 tornwin stage 2) the probe at `(2, 0)`: the unpinned arm's third disjunct
        iright; iright
        iframe Hnn
        iexists i'; iapply walUnnPT_E; iexact Hc
    · icases Hc with (Hc | Hc)
      · iright; ileft
        iexists i'
        iframe Hmi Hc
        ipureintro; exact hm.2
      · iexfalso
        iunfold walUnnPT at Hc
        icases Hc with ⟨%id, %cid, -, Hc⟩
        iunfold walUnnP at Hc
        icases Hc with ⟨%hw, -⟩
        obtain ⟨md, hmd⟩ := hm.2
        rw [hw] at hmd; cases hmd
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
  imod Hclose $$ [Hw' Hp' Hq2f Ht Hk2 Hk4 Hu HQ] with -
  · inext; ileft; iexists _
    isplitl [Hw']
    · iexact Hw'
    isplitr [HQ]
    rotate_left
    · iexact HQ
    unfold walRepR
    iright; iright
    iframe Hq2f
    unfold walFreshK
    iexists k
    iframe Hp' Ht
    isplitr
    · ipureintro; exact hk
    ileft
    iframe Hu Hk2 Hk4
  imodintro
  iframe Hnc
  simp only [walRWF]
  iframe Hg Hp Hp2 Hkc
  ipureintro; exact ⟨k0, hk0⟩


/-- (#92 tornwin stage 2, 2026-12-10; ledger "#92 tornwin stage 2") **The reprobe step**: code's checked witness at
`Exist`'s pin `(i, true, (2, 0))` on the unnamed WAL at `.none` and the store give code's probe witness there, the store
moved back to its probed phase at `(2, 0)` (`walUnnPT`: the pin holds a WAL, `ic.1 ≠ 0`, which `wal.ExistFalseOk` makes
unnamed), unminted. For `Unsaved` after `Exist`'s `true` on that WAL (`walUnsavedF_holds`).
(#92 tornwin-md, 2026-12-10; ledger "#92 tornwin-md", coordinator-E #92 7590385723) The probe's op records the WAL's
ids, `.drop ⟨id, cid, 0⟩` with `d.metadata = walMetaEnc id cid`: **at `(2, 0)` the op slot records the ids; elsewhere
it is the operation.** Code's witness (`walRWP`, its quarter of the key) then fixes them at every reopening. -/
theorem walStoreF_reprobe (a : WalA GF) (Q : WalAbs → IProp GF) [∀ w, Timeless (Q w)] (tok : IProp GF)
    [Timeless tok] (γw γk γhw γhw2 γnm γds : GName) (w : WalAbs) (i : Nat) (E : CoPset) (hE : (↑walStoreN : CoPset) ⊆ E)
    (hw : w = .none) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ Q w)) tok ∗
      walRWF γw γk γhw γhw2 w (some (i, true, (W64 2, W64 0))) ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ⊢
      |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walRWP γw γk γhw γhw2 w i true (W64 2, W64 0) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨#Hinv, Hw, Hnc⟩
  unfold walStore
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w', Hw', Hrep, HQ⟩ | ⟨#Hcr, Ht⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  simp only [walRWF]
  icases Hw with ⟨Hg, Hp, Hp2, %hfr, Hk⟩
  icases ghostVar_agree γw _ _ _ _ $$ Hg Hw' with %hw'
  subst hw'
  obtain ⟨k0, hk0⟩ := hfr
  iunfold walRepR at Hrep
  icases Hrep with (⟨%iw, %Hs, %dr, %ic', -, HK, -, -⟩ | ⟨%h, HS, -, -⟩ | ⟨Hf, Hq2f⟩)
  · iexfalso; iapply walClosedK_fresh a iw Hs dr ic' _ k0 hk0 $$ HK
  · iexfalso; iapply walHdlCur_P $$ [Hp HS]; iframe Hp HS
  iunfold walFreshK at Hf
  icases Hf with ⟨%k, %hk, Hp', Ht, (⟨-, Hk2, -⟩ | ⟨%i', %b, %ic', Hk2, Hk4, Hc, Hm⟩ | ⟨%i', %ic', %b', %t, Hk2, -, -⟩)⟩
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    simp [walUnpinV] at he
  rotate_left
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    simp at he
  icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, rfl, rfl⟩ := he
  -- the pin's content: a WAL (`ic.1 ≠ 0`), unnamed (`Exist`'s `false` view)
  simp only [walFreshPin]
  icases Hc with ⟨%o, Hd, %ho, Hcl⟩
  obtain ⟨-, hef, hns, hne⟩ := ho
  have hne' := hne (by decide)
  obtain ⟨d, rfl, -, hn⟩ : ∃ d, o = some d ∧ d.H = [] ∧ d.named = false := by
    rcases hef with h | h
    · exact absurd h hne'
    · exact h
  icases (walNmC_pin a γnm γds i true (W64 2, W64 0) _).1 $$ Hm with (⟨%h, -⟩ | Hnn)
  · exfalso; rcases h with h | h <;> cases h
  obtain ⟨id, cid, hmd⟩ := (hns d rfl).2.2.1
  ihave Hk3 := (ghostVar_split_half γk (1 : Qp).half _).2 $$ [Hk4 Hk]
  · isplitl [Hk4]
    · iexact Hk4
    · iexact Hk
  ihave Hk1 := (ghostVar_split_half γk 1 _).2 $$ [Hk2 Hk3]
  · isplitl [Hk2]
    · iexact Hk2
    · iexact Hk3
  imod ghostVar_update ((i, [.drop ⟨id, cid, W64 0⟩], true, (W64 2, W64 0)) :
    Nat × WalHist × Bool × (w64 × w64)) γk _ $$ Hk1 with Hk1
  icases (ghostVar_split_half γk 1 _).1 $$ Hk1 with ⟨Hk2, Hk⟩
  icases (ghostVar_split_half γk (1 : Qp).half _).1 $$ Hk with ⟨Hk4, Hkc⟩
  imod Hclose $$ [Hw' Hp' Hq2f Ht Hk2 Hk4 Hd Hcl Hnn HQ] with -
  · inext; ileft; iexists _
    isplitl [Hw']
    · iexact Hw'
    isplitr [HQ]
    rotate_left
    · iexact HQ
    unfold walRepR
    iright; iright
    iframe Hq2f
    unfold walFreshK
    iexists k
    iframe Hp' Ht
    isplitr
    · ipureintro; exact hk
    iright; iright
    iexists i, (W64 2, W64 0), true, (.drop ⟨id, cid, W64 0⟩)
    iframe Hk2 Hk4
    isplitl [Hd Hcl]
    · rw [walProbeC_true20]
      unfold walUnnPT walUnnP walUnnAt
      iexists id, cid
      isplitr
      · ipureintro; rfl
      isplitr
      · ipureintro; exact hw
      iexists d
      isplitl [Hd]
      · iunfold WalFs.walDiskAtI; iexact Hd
      isplitr
      · ipureintro; exact ⟨hns d rfl, hn, hmd⟩
      unfold walPreLoneC
      icases Hcl with (%hn0 | #Hcl | ⟨-, #Hpl⟩)
      · cases hn0
      · iright; iexact Hcl
      · ileft; iexact Hpl
    iapply (walNmC_probe a γnm γds i _ true (W64 2, W64 0) _).2
    ileft; iexact Hnn
  imodintro
  iframe Hnc
  unfold walRWP
  iframe Hg Hp Hp2
  isplitr
  · ipureintro; exact ⟨k0, hk0⟩
  iexists (.drop ⟨id, cid, W64 0⟩)
  iexact Hkc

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

theorem walPinIc_fact (o : Option WalDur) : (walPinIc o).1 ≠ W64 0 → o ≠ none := by
  cases o with
  | none => intro h; exact absurd rfl h
  | some _ => intro _ h; cases h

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
            (∀ ic : w64 × w64, ⌜wal.ExistFalseOk o ∧ (ic.1 ≠ W64 0 → o ≠ none)⌝ -∗ walFreshPin a i true ic w) ∧
            (⌜¬ wal.ExistFalseOk o⌝ -∗ walRestNC a i w ∨ (⌜∃ md, w = .made md [] 0⌝ ∗ walRestAtN a i w))))) := by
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
      iexists o; iframe Hd
      isplitr
      · ipureintro; exact ⟨Or.inl rfl, he, hns, hic⟩
      icases Hcl with (%hn | #Hcl)
      · ileft; ipureintro; exact hn
      · iright; ileft; iexact Hcl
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
        iright; ileft; iexact Hcl
      · iintro %hne
        ileft
        iapply walRestNC_made_intro a i md 0 rfl d ⟨hd.1, hd.2, walNamed_of_notEFO hne hd.1⟩
        iframe Hcl
        iunfold WalFs.walDiskAtI
        iexact Hd
    · subst hm
      unfold walFilesKN
      icases Hk with ⟨%d, Hd, #Hn, #Hs, %hf, #Hpl⟩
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
          iframe Hn Hs Hpl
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
        isplitr; · ipureintro; exact ⟨md, rfl⟩
        simp only [walRestAtN, walNilAtN]
        isplitr; · ipureintro; simp
        iright; iexists σ, id, cid
        isplitl [Hd]
        · try unfold walFilesKN
          iexists d
          iframe Hn Hs Hpl
          isplitl [Hd]
          · iunfold WalFs.walDiskAtI; iexact Hd
          ipureintro; exact hf
        ipureintro; exact hmd
  · simp only [walRestAtN]; iintro H; iexfalso; iexact H

/-- (#92 H7-gnm) **Area D's files alone, viewed**: the WAL at `i`, named (so not `Exist`'s `false` view), nothing saved,
of the `.made` state's metadata, and the content back. -/
theorem walRestDN_view (a : WalA GF) (i : Nat) (w : WalAbs) :
    walRestDN a i w ⊢ ∃ d : WalDur, (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(WalFs.walDiskAtI a.dir i d ∗
        ⌜¬ wal.ExistFalseOk (some d) ∧ walNoSaveD d ∧ ∃ md, w = .made md [] 0 ∧ d.metadata = md⌝ ∗
        (WalFs.walDiskAtI a.dir i d -∗ walRestDN a i w))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestDN]; iintro H; iexfalso; iexact H
  · simp only [walRestDN]
    iintro ⟨%hm, %σ, %id, %cid, Hk, %hmd⟩
    unfold walFilesKN
    icases Hk with ⟨%d, Hd, #Hn, #Hs, %hf, #Hpl⟩
    iexists d
    iframe Hd
    isplitr
    · ipureintro
      subst hm
      exact ⟨walNotEFO_named hf.2.2.2, ⟨by simpa [walSrvHist] using hf.1.1, hf.2.1, ⟨id, cid, hf.1.2.2.2.2.2.1⟩,
        hf.1.2.2.2.2.2.2.1, hf.2.2.1⟩, md, rfl, hf.1.2.2.2.2.2.1.trans hmd.symm⟩
    iintro Hd
    isplitr
    · ipureintro; exact hm
    iexists σ, id, cid
    isplitl [Hd]
    · try unfold walFilesKN
      iexists d
      iframe Hd Hn Hs Hpl
      ipureintro; exact hf
    ipureintro; exact hmd
  · simp only [walRestDN]; iintro H; iexfalso; iexact H

/-- (#92 H7-gnm) **A named probed content's view** (`ic = (1, 0)`, `walRestNC`, or `(0, 2)`, `walRestDN`): the WAL at
`i`, a view `Exist` cannot answer `false` on, and the content back. -/
theorem walProbeC_viewN (a : WalA GF) (i : Nat) (ic : w64 × w64) (t : WalOp) (w : WalAbs)
    (hic : ic = (W64 1, W64 0) ∨ ic = (W64 0, W64 2)) :
    walProbeC a i true ic t w ⊢ ∃ o : Option WalDur, (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(WalFs.walDirIsI a.dir i o ∗
        ⌜¬ wal.ExistFalseOk o ∧ (w = .none ∨ ∃ md, w = .made md [] 0) ∧ (ic.1 = W64 1 ∨ ∃ md, w = .made md [] 0)⌝ ∗
        (WalFs.walDirIsI a.dir i o -∗ walProbeC a i true ic t w))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases hic with rfl | rfl
  · rw [walProbeC_true1]
    rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
    · simp only [walRestNC]
      iintro ⟨%d, Hd, #Hcl, %h⟩
      iexists some d
      iunfold WalFs.walDiskAtI at Hd
      iframe Hd
      isplitr
      · ipureintro; exact ⟨walNotEFO_named h.2, (by first | exact Or.inl trivial | simp | exact Or.inl rfl), (by first | exact Or.inl trivial | simp | exact Or.inl rfl)⟩
      iintro Hd
      iexists d
      iframe Hcl
      isplitl [Hd]
      · iunfold WalFs.walDiskAtI; iexact Hd
      ipureintro; exact h
    · simp only [walRestNC]
      iintro ⟨%hm, %d, Hd, #Hcl, %h⟩
      subst hm
      iexists some d
      iunfold WalFs.walDiskAtI at Hd
      iframe Hd
      isplitr
      · ipureintro; exact ⟨walNotEFO_named h.2.2, (by first | exact Or.inr ⟨md, rfl⟩ | simp), (by first | exact Or.inl trivial | simp | exact Or.inl rfl)⟩
      iintro Hd
      isplitr
      · ipureintro; rfl
      iexists d
      iframe Hcl
      isplitl [Hd]
      · iunfold WalFs.walDiskAtI; iexact Hd
      ipureintro; exact h
    · simp only [walRestNC]; iintro H; iexfalso; iexact H
  · rw [walProbeC_true2]
    iintro Hc
    icases walRestDN_view a i w $$ Hc with ⟨%d, Hd, %hd, Hback⟩
    obtain ⟨hne, -, md, hw, -⟩ := hd
    iexists some d
    iunfold WalFs.walDiskAtI at Hd
    iframe Hd
    isplitr
    · ipureintro; exact ⟨hne, Or.inr ⟨md, hw⟩, Or.inr ⟨md, hw⟩⟩
    iintro Hd
    iapply Hback
    iunfold WalFs.walDiskAtI; iexact Hd

theorem walPinIc_snd (o : Option WalDur) : (walPinIc o).2 = W64 0 := by
  cases o <;> rfl

/-- (#92 tornwin stage 2) **The `(2, 0)` probe's view**: the unnamed WAL at `i`, nothing saved, at `.none` (a view
`Exist` may answer `false` on), and the content back. -/
theorem walUnnP_view (a : WalA GF) (i : Nat) (t : WalOp) (w : WalAbs) :
    walUnnPT a i t w ⊢ ⌜w = .none⌝ ∗ ∃ d : WalDur, (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(WalFs.walDirIsI a.dir i (some d) ∗ ⌜walNoSaveD d ∧ d.named = false⌝ ∗ walPreLoneC a i ∗
        (WalFs.walDirIsI a.dir i (some d) -∗ walUnnPT a i t w))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walUnnPT walUnnP walUnnAt
  iintro ⟨%id, %cid, %ht, %hw, %d, Hd, %hd, #Hpl⟩
  isplitr
  · ipureintro; exact hw
  iexists d
  iunfold WalFs.walDiskAtI at Hd
  iframe Hd
  isplitr
  · ipureintro; exact ⟨hd.1, hd.2.1⟩
  iframe Hpl
  iintro Hd
  iexists id, cid
  isplitr
  · ipureintro; exact ht
  isplitr
  · ipureintro; exact hw
  iexists d
  isplitl [Hd]
  · iunfold WalFs.walDiskAtI; iexact Hd
  isplitr
  · ipureintro; exact hd.1
  isplitr
  · ipureintro; exact hd.2.1
  isplitr
  · ipureintro; exact hd.2.2
  iexact Hpl

/-- (#92 tornwin stage 2) **`Exist`'s pin on the `(2, 0)` probe's view**: the checked pin at `(2, 0)` (`walWinTag`). -/
theorem walUnnP_pin (a : WalA GF) (i : Nat) (w : WalAbs) (d : WalDur) (hw : w = .none)
    (hd : walNoSaveD d ∧ d.named = false) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walDirIsI a.dir i (some d)) ∗ walPreLoneC a i ⊢
      walFreshPin a i true (W64 2, W64 0) w := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  subst hw
  simp only [walFreshPin]
  iintro ⟨Hd, #Hpl⟩
  iexists some d
  iframe Hd
  isplitr
  · ipureintro
    exact ⟨Or.inl rfl, Or.inr ⟨d, rfl, hd.1.1, hd.2⟩, fun d' h => by cases h; exact hd.1, fun _ h => by cases h⟩
  unfold walPreLoneC
  icases Hpl with (#Hpl | #Hcl)
  · iright; iright
    iframe Hpl
    ipureintro
    exact ⟨rfl, Or.inl rfl, d, rfl, hd.2⟩
  iright; ileft; iexact Hcl

/-- **What `Exist`'s update hands back**: the fresh phase's shape, and code's quarter of `γk`: at the checked pin
(the view was `Exist`'s `false` view, the store pinned at its commit) or at the probed phase. -/
def walExistQ (γw γk γhw γhw2 : GName) (w : WalAbs) (i : Nat) (o : Option WalDur) : IProp GF :=
  iprop(ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ walHdlP γhw2 ∗ ⌜w = .none ∨ ∃ md, w = .made md [] 0⌝ ∗
    ((⌜wal.ExistFalseOk o⌝ ∗ ∃ ic : w64 × w64, ⌜ic = walPinIc o ∨ (ic = (W64 2, W64 0) ∧ w = .none)⌝ ∗
      ghostVar γk (1 : Qp).half.half (i, ([] : WalHist), true, ic)) ∨
     (⌜¬ wal.ExistFalseOk o⌝ ∗ ∃ (t : WalOp) (ic : w64 × w64), ⌜ic.1 = W64 1 ∨ ∃ md, w = .made md [] 0⌝ ∗
      ghostVar γk (1 : Qp).half.half (i, [t], true, ic))))

/-- **`Exist`'s answer on the fresh store** (after `wal.Exist`): the fresh phase's shape and, at the incarnation `i`
the probe named, `false` at the checked pin (`walRWF … (some (i, true, ic))`, `ic.2 = 0`: #92 H7-gnm, an `Exist` pin,
whose store holds `walNoNamedG`, `walCheckedF_noMark`), or `true` at the probed phase or the checked pin (`Exist` may
answer `true` on a view it could answer `false` on). -/
def walExistOut (γw γk γhw γhw2 : GName) (w : WalAbs) (b : Bool) : IProp GF :=
  iprop(⌜w = .none ∨ ∃ md, w = .made md [] 0⌝ ∗ ∃ (i : Nat) (ic : w64 × w64),
    (⌜b = false⌝ ∗ ⌜ic.2 = W64 0⌝ ∗ walRWF γw γk γhw γhw2 w (some (i, true, ic))) ∨
    (⌜b = true⌝ ∗ ((⌜ic.1 = W64 1 ∨ ∃ md, w = .made md [] 0⌝ ∗ walRWP γw γk γhw γhw2 w i true ic) ∨
      (⌜ic = (W64 1, W64 0) ∨ (ic = (W64 2, W64 0) ∧ w = .none)⌝ ∗ walRWF γw γk γhw γhw2 w (some (i, true, ic))))))

/-- **`wal.Exist(dir)` on the fresh store** (`bootstrap.go:76`): the probe (`walStoreF_probe`, with the step's
`notCrashed`), then `Exist`'s update served from the probed content (`walRestAtN_view` at `(0, 0)`, committing the
checked pin when the view is `Exist`'s `false` view; `walProbeC_viewN` at a minted store's named probes `(1, 0)`,
`(0, 2)`, where it cannot be); the area's rows (`walAreaFreshAK`) back. -/
theorem walFreshExist
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    [go.BasicIntoValInj] (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName)
    (w : WalAbs) (dir : GoString) (hfe : @Fs.FsNoErrAt a.ext dir) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ walAreaFreshAK a dir ∗
        walRWF γw γk γhw γhw2 w none ∗
        walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
        walAreaInv a }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #dir))
    {{ (b : Bool), RET #b; walAreaFreshAK a dir ∗ walExistOut γw γk γhw γhw2 w b }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, Hak, Hw, #Hs, #Hai⟩ HΦ
  iapply (wp_notCrashed_acc _ _ rfl)
  iintro Hnc
  imod walStoreF_probe a X (token γtw) γw γk γhw γhw2 γnm γds w ⊤ (fun _ _ => CoPset.mem_full) walN_walStoreN_top
    $$ [Hs Hw Hai Hnc] with ⟨Hnc, %i, %ic, %hic3, Hp⟩
  · iframe Hs Hw Hai Hnc
  imodintro
  iframe Hnc
  iunfold walRWP at Hp
  icases Hp with ⟨Hg, Hhp, Hhp2, %hfr, %t, Hk⟩
  iunfold walAreaFreshAK at Hak
  icases Hak with ⟨%hpa, #Hao, #Hdd, Hpath, Hres, Hcp, Htok⟩
  obtain ⟨hdir, hia, hca, hsp⟩ := hpa
  subst hdir
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  -- `Exist`'s update: the probed content's view, the checked pin committed on a `false` view
  ihave Hau : iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI a.dir i o }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDirIsI a.dir i o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walExistQ γw γk γhw γhw2 w i o }>)
      $$ [Hg Hhp Hhp2 Hk]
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
    icases Hrep with (⟨%iw, %Hs', %dr, %ic', -, HK, -, -⟩ | ⟨%h, HS, -, -⟩ | ⟨Hf, Hq2f⟩)
    · iexfalso; iapply walClosedK_fresh a iw Hs' dr ic' w k0 hk0 $$ HK
    · iexfalso; iapply walHdlCur_P $$ [Hhp HS]; iframe Hhp HS
    iunfold walFreshK at Hf
    icases Hf with ⟨%k, %hk, Hp', Ht, (⟨-, Hk2, -⟩ | ⟨%i', %b, %ic', Hk2, -, -⟩ | ⟨%i', %ic', %b', %t', Hk2, Hk4, Hc, Hm⟩)⟩
    · iexfalso
      icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
      simp [walUnpinV] at he
    · iexfalso
      icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
      simp at he
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    by_cases h00 : ic = (W64 0, W64 0)
    · -- unminted: the WAL at rest with area D's view raised
      subst h00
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
        imod Hclose $$ [Hw' HQ Hp' Hq2f Ht Hk2 Hk4 Hc Hm] with -
        · inext; ileft; iexists w
          iframe Hw' HQ
          unfold walRepR
          iright; iright
          iframe Hq2f
          unfold walFreshK
          iexists k
          iframe Hp' Ht
          isplitr
          · ipureintro; exact hk
          iright; iright
          iexists i, (W64 0, W64 0), true, t
          iframe Hk2 Hk4 Hm
          simp only [walProbeC_true0]
          iexact Hc
        imodintro
        iframe Hnc Hg Hhp Hhp2 Hk
      · -- commit
        iintro Hd
        imod Hmc with -
        by_cases hE : wal.ExistFalseOk o
        · icases Hback $$ Hd with ⟨-, Hpin, -⟩
          have hE' : wal.ExistFalseOk o ∧ ((walPinIc o).1 ≠ W64 0 → o ≠ none) := ⟨hE, walPinIc_fact o⟩
          ihave Hpin := Hpin $$ %(walPinIc o) %hE'
          -- the probe at `(0, 0)` is unminted: the checked pin holds `walNoNamedG`
          icases (walNmC_probe a γnm γds i t true (W64 0, W64 0) w).1 $$ Hm with (Hnn | ⟨-, %hm⟩)
          rotate_left
          · exact absurd hm.1 (by decide)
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
          imod Hclose $$ [Hw' HQ Hp' Hq2f Ht Hk2 Hk4 Hpin Hnn] with -
          · inext; ileft; iexists w
            iframe Hw' HQ
            unfold walRepR
            iright; iright
            iframe Hq2f
            unfold walFreshK
            iexists k
            iframe Hp' Ht
            isplitr
            · ipureintro; exact hk
            iright; ileft
            iexists i, true, walPinIc o
            iframe Hk2 Hk4 Hpin
            iapply (walNmC_pin a γnm γds i true (walPinIc o) w).2
            iright; iexact Hnn
          imodintro
          iframe Hnc
          unfold walExistQ
          iframe Hg Hhp Hhp2
          isplitr
          · ipureintro; exact hw
          ileft
          isplitr
          · ipureintro; exact hE
          iexists walPinIc o
          iframe Hkc
          ipureintro; exact Or.inl rfl
        · icases Hback $$ Hd with ⟨-, -, Hne⟩
          ihave Hc := Hne $$ %hE
          icases Hc with (Hc | Hc)
          · -- named and clean: the probed phase at `(1, 0)`
            icases (walNmC_probe a γnm γds i t true (W64 0, W64 0) w).1 $$ Hm with (Hnn | ⟨-, %hm⟩)
            rotate_left
            · exact absurd hm.1 (by decide)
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
            imod Hclose $$ [Hw' HQ Hp' Hq2f Ht Hk2 Hk4 Hc Hnn] with -
            · inext; ileft; iexists w
              iframe Hw' HQ
              unfold walRepR
              iright; iright
              iframe Hq2f
              unfold walFreshK
              iexists k
              iframe Hp' Ht
              isplitr
              · ipureintro; exact hk
              iright; iright
              iexists i, (W64 1, W64 0), true, t
              iframe Hk2 Hk4
              isplitl [Hc]
              · simp only [walProbeC_true1]
                iexact Hc
              iapply (walNmC_probe a γnm γds i t true (W64 1, W64 0) w).2
              ileft; iexact Hnn
            imodintro
            iframe Hnc
            unfold walExistQ
            iframe Hg Hhp Hhp2
            isplitr
            · ipureintro; exact hw
            iright
            isplitr
            · ipureintro; exact hE
            iexists t, (W64 1, W64 0)
            isplitr
            · ipureintro; exact Or.inl rfl
            iexact Hkc
          · -- area D: the probed phase as it was
            icases Hc with ⟨%hmd, Hc⟩
            imod Hclose $$ [Hw' HQ Hp' Hq2f Ht Hk2 Hk4 Hc Hm] with -
            · inext; ileft; iexists w
              iframe Hw' HQ
              unfold walRepR
              iright; iright
              iframe Hq2f
              unfold walFreshK
              iexists k
              iframe Hp' Ht
              isplitr
              · ipureintro; exact hk
              iright; iright
              iexists i, (W64 0, W64 0), true, t
              iframe Hk2 Hk4 Hm
              simp only [walProbeC_true0]
              iexact Hc
            imodintro
            iframe Hnc
            unfold walExistQ
            iframe Hg Hhp Hhp2
            isplitr
            · ipureintro; exact hw
            iright
            isplitr
            · ipureintro; exact hE
            iexists t, (W64 0, W64 0)
            isplitr
            · ipureintro; exact Or.inr hmd
            iexact Hk
    by_cases h20 : ic = (W64 2, W64 0)
    · -- (#92 tornwin stage 2) the unnamed WAL at `.none`: always `Exist`'s `false` view, pinned at `(2, 0)`
      subst h20
      simp only [walProbeC_true20]
      icases walUnnP_view a i t w $$ Hc with ⟨%hw0, %d, Hd, %hd, #Hpl, Hback⟩
      iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
      iintro Hmc
      isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
      iexists (some d)
      iframe Hd
      isplit
      · -- abort: the content as it was
        iintro Hd
        imod Hmc with -
        ihave Hc := Hback $$ Hd
        imod Hclose $$ [Hw' HQ Hp' Hq2f Ht Hk2 Hk4 Hc Hm] with -
        · inext; ileft; iexists w
          iframe Hw' HQ
          unfold walRepR
          iright; iright
          iframe Hq2f
          unfold walFreshK
          iexists k
          iframe Hp' Ht
          isplitr
          · ipureintro; exact hk
          iright; iright
          iexists i, (W64 2, W64 0), true, t
          iframe Hk2 Hk4 Hm
          simp only [walProbeC_true20]
          iexact Hc
        imodintro
        iframe Hnc Hg Hhp Hhp2 Hk
      · -- commit: the checked pin at `(2, 0)`, unminted
        iintro Hd
        imod Hmc with -
        icases (walNmC_probe a γnm γds i t true (W64 2, W64 0) w).1 $$ Hm with (Hnn | ⟨-, %hm⟩)
        rotate_left
        · exfalso; obtain ⟨md, hmd⟩ := hm.2; rw [hw0] at hmd; cases hmd
        ihave Hk3 := (ghostVar_split_half γk (1 : Qp).half _).2 $$ [Hk4 Hk]
        · isplitl [Hk4]
          · iexact Hk4
          · iexact Hk
        ihave Hk1 := (ghostVar_split_half γk 1 _).2 $$ [Hk2 Hk3]
        · isplitl [Hk2]
          · iexact Hk2
          · iexact Hk3
        imod ghostVar_update ((i, ([] : WalHist), true, (W64 2, W64 0)) : Nat × WalHist × Bool × (w64 × w64))
          γk _ $$ Hk1 with Hk1
        icases (ghostVar_split_half γk 1 _).1 $$ Hk1 with ⟨Hk2, Hk⟩
        icases (ghostVar_split_half γk (1 : Qp).half _).1 $$ Hk with ⟨Hk4, Hkc⟩
        imod Hclose $$ [Hw' HQ Hp' Hq2f Ht Hk2 Hk4 Hd Hnn] with -
        · inext; ileft; iexists w
          iframe Hw' HQ
          unfold walRepR
          iright; iright
          iframe Hq2f
          unfold walFreshK
          iexists k
          iframe Hp' Ht
          isplitr
          · ipureintro; exact hk
          iright; ileft
          iexists i, true, (W64 2, W64 0)
          iframe Hk2 Hk4
          isplitl [Hd]
          · iapply walUnnP_pin a i w d hw0 hd $$ [Hd]
            iframe Hd Hpl
          iapply (walNmC_pin a γnm γds i true (W64 2, W64 0) w).2
          iright; iexact Hnn
        imodintro
        iframe Hnc
        unfold walExistQ
        iframe Hg Hhp Hhp2
        isplitr
        · ipureintro; exact Or.inl hw0
        ileft
        isplitr
        · ipureintro; exact Or.inr ⟨d, rfl, hd.1.1, hd.2⟩
        iexists (W64 2, W64 0)
        iframe Hkc
        ipureintro; exact Or.inr ⟨rfl, hw0⟩
    · -- minted (#92 H7-gnm): a named probe, which `Exist` cannot answer `false` on; the content unchanged
      have hicN : ic = (W64 1, W64 0) ∨ ic = (W64 0, W64 2) := by
        rcases hic3 with h | h | h | h
        · exact absurd h h00
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h h20
      icases walProbeC_viewN a i ic t w hicN $$ Hc with ⟨%o, Hd, %hv, Hback⟩
      obtain ⟨hnE, hw, hic1⟩ := hv
      iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
      iintro Hmc
      isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
      iexists o
      iframe Hd
      isplit
      · -- abort
        iintro Hd
        imod Hmc with -
        ihave Hc := Hback $$ Hd
        imod Hclose $$ [Hw' HQ Hp' Hq2f Ht Hk2 Hk4 Hc Hm] with -
        · inext; ileft; iexists w
          isplitl [Hw']
          · iexact Hw'
          isplitr [HQ]
          rotate_left
          · iexact HQ
          unfold walRepR
          iright; iright
          iframe Hq2f
          unfold walFreshK
          iexists k
          iframe Hp' Ht
          isplitr
          · ipureintro; exact hk
          iright; iright
          iexists i, ic, true, t
          iframe Hk2 Hk4 Hc Hm
        imodintro
        iframe Hnc Hg Hhp Hhp2 Hk
      · -- commit: the probed phase as it was
        iintro Hd
        imod Hmc with -
        ihave Hc := Hback $$ Hd
        imod Hclose $$ [Hw' HQ Hp' Hq2f Ht Hk2 Hk4 Hc Hm] with -
        · inext; ileft; iexists w
          isplitl [Hw']
          · iexact Hw'
          isplitr [HQ]
          rotate_left
          · iexact HQ
          unfold walRepR
          iright; iright
          iframe Hq2f
          unfold walFreshK
          iexists k
          iframe Hp' Ht
          isplitr
          · ipureintro; exact hk
          iright; iright
          iexists i, ic, true, t
          iframe Hk2 Hk4 Hc Hm
        imodintro
        iframe Hnc
        unfold walExistQ
        iframe Hg Hhp Hhp2
        isplitr
        · ipureintro; exact hw
        iright
        isplitr
        · ipureintro; exact hnE
        iexists t, ic
        isplitr
        · ipureintro; exact hic1
        iexact Hk
  wp_apply (hEx a.R a.jr a.r a.dir go!"wal" (1 : Qp) (walExistQ γw γk γhw γhw2 w i) i hia hnm)
    $$ [Hpath Hres Hcp Htok Hau] as %b ⟨Hpath, Hres, Hcp, Htok, %o, HQ, %hb, %hnb⟩
  · iframe; iframe #
  iapply HΦ
  isplitl [Hpath Hres Hcp Htok]
  · iunfold walAreaFreshAK
    iframe Hpath Hres Hcp Htok Hao Hdd
    ipureintro; exact ⟨rfl, hia, hca, hsp⟩
  unfold walExistQ walExistOut
  icases HQ with ⟨Hg, Hhp, Hhp2, %hw, (⟨%hE, %icp, %hicp, Hkc⟩ | ⟨%hnE, %t', %ic, %hic, Hkc⟩)⟩
  · isplitr
    · ipureintro; exact hw
    iexists i, icp
    cases b with
    | false =>
      ileft
      isplitr
      · ipureintro; rfl
      isplitr
      · ipureintro
        rcases hicp with rfl | ⟨rfl, -⟩
        · exact walPinIc_snd o
        · rfl
      unfold walRWF
      iframe Hg Hhp Hhp2 Hkc
      ipureintro; exact hfr
    | true =>
      iright
      isplitr
      · ipureintro; rfl
      iright
      have hpi : icp = (W64 1, W64 0) ∨ (icp = (W64 2, W64 0) ∧ w = .none) := by
        rcases hicp with rfl | h
        · left
          cases o with
          | none => exact absurd (hnb rfl hfe) (by simp)
          | some _ => rfl
        · exact Or.inr h
      isplitr
      · ipureintro; exact hpi
      unfold walRWF
      iframe Hg Hhp Hhp2 Hkc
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
      isplitr
      · ipureintro; exact hic
      unfold walRWP
      iframe Hg Hhp Hhp2
      isplitr
      · ipureintro; exact hfr
      iexists t'
      iexact Hkc

/-- (#92 H7-gnm, 2026-12-09, fix (A); ledger "#92 H7-gnm") **A checked pin `Exist` made refutes the store's named mark**:
code's checked witness at `(i, true, ic)` with `ic.2 = 0` (`Exist`'s pins, `walPinIc`; `Discard`'s carry `ic.2 = 1`),
the store, a mark and the generation running give `False`. The store's pinned arm at a checked `ic.2 = 0` holds
`walNoNamedG γnm` (`walNmC`), which the mark refutes (`walNoNamedG_mark`). For `hNoWal`'s tie (`compK`'s `.fresh` arm:
`∃ i, walNamedMark γnm i`). -/
theorem walCheckedF_noMark (a : WalA GF) (Q : WalAbs → IProp GF) (tok : IProp GF)
    (γw γk γhw γhw2 γnm γds : GName) (w : WalAbs) (i : Nat) (ic : w64 × w64) (j : Nat) (E : CoPset)
    (hE : (↑walStoreN : CoPset) ⊆ E) (hic : ic.2 = W64 0) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ Q w)) tok ∗
      walRWF γw γk γhw γhw2 w (some (i, true, ic)) ∗ walNamedMark γnm j ∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ⊢ |={E}=> False := by
  iintro ⟨#Hinv, Hw, #Hmk, Hnc⟩
  unfold walStore
  imod inv_acc hE $$ Hinv with ⟨Hi, -⟩
  -- (H7-data2 2026-12-09) no `Timeless` of `Q` or `tok`: the body is split under the later, and only its timeless
  -- parts (the store's half, `walRepR`, `crashed`) are stripped (except-0, which the update absorbs)
  letI : Inhabited WalAbs := ⟨.none⟩
  icases Hi with (⟨%w', Hw', Hrep, -⟩ | ⟨Hcr, -⟩)
  rotate_left
  · imod Hcr
    iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod Hw'
  imod Hrep
  icases (walRWF_some γw γk γhw γhw2 w i true ic).1 $$ Hw with ⟨Hg, Hp, Hp2, %hfr, Hk⟩
  icases ghostVar_agree γw _ _ _ _ $$ Hg Hw' with %hw
  subst hw
  obtain ⟨k0, hk0⟩ := hfr
  iunfold walRepR at Hrep
  icases Hrep with (⟨%iw, %Hs, %dr, %ic', -, HK, -, -⟩ | ⟨%h, HS, -, -⟩ | ⟨Hf, Hq2f⟩)
  · iexfalso; iapply walClosedK_fresh a iw Hs dr ic' w k0 hk0 $$ HK
  · iexfalso; iapply walHdlCur_P $$ [Hp HS]; iframe Hp HS
  iunfold walFreshK at Hf
  icases Hf with ⟨%k, %hk, -, -, (⟨-, Hk2, -⟩ | ⟨%i', %b, %ic', Hk2, -, -, Hm⟩ | ⟨%i', %ic', %b', %t, Hk2, -, -⟩)⟩
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    simp [walUnpinV] at he
  rotate_left
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    simp at he
  icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
  cases he
  icases (walNmC_pin a γnm γds i true ic w).1 $$ Hm with (⟨%h, -⟩ | Hnn)
  · rcases h with h | h
    · cases h
    · rw [hic] at h; exact absurd h (by decide)
  · iexfalso
    iapply walNoNamedG_mark γnm j
    iframe Hnn Hmk

end exist

section tornF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`ValidSnapshotEntries` at area D's files, over lent rows** (#92 D22, P22: was an OPEN law, a hypothesis;
proved by `tornLawF_holds`, `WalFreshTornF.lean`, from `ValidSnapshotEntries`' spec; ledger
"`wal.ValidSnapshotEntries.tornLawF.law`", 2026-12-09, and its D22 amendment). The fresh store's analogue of
`tornLawL.law` (`WalRestartVse.lean`), its rows reading a WAL at the incarnation `iw` with the durable history empty
(`walFilesFactsC id cid σ []`: area D, a pending birth's first `Save` written and not synced) and nothing cut
(`d.cut = 0`), and the generation's pre-crash history `H0` of the WAL directory (`walPreH`) holding at most a lone
snapshot record (`snapLone`: last, above 0, after entry-less `Save`s committing below it; #92 D22 local form, 2026-12-11): `ValidSnapshotEntries` errs, or returns snapshot pairs all at index 0 (the base pair
`walpb.Snapshot{}`); the files are given back.

(D22) The two premises are new. The torn arm of `ValidSnapshotEntries`' spec returns snapshots of the history
extended by torn operations `os` standing for operations of `H0` (membership only), so without a fact of `H0` a torn
`snap i` and a torn state committing `i` (from `H0 = [Save(c ≥ i), SaveSnapshot(i)]`, which the WAL layer allows)
give a pair at `i`; and `walValidSnaps [] k = []` for `k ≠ 0`. The general write-order form ("a state written after a
snapshot record finds it durable") was retracted: it does not cover a state written before the snapshot record
(`logs/h7/vse-wo/scope.md`: unsynced `Save(c1)`, `Save(c2 ≥ i)`, then `SaveSnapshot(i)`; a crash tears `c1`, and VSE
returns `i`). -/
abbrev wal.ValidSnapshotEntries.tornLawF.law : Prop :=
  ∀ [go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (o : Ph) (lg : Loc) (a : WalA GF) (iw : Nat) (id cid : w64) (σ : StorContents) (qp : Qp) (dd : GoString)
    (H0 : List (WalOpG WalEnt)),
  a.dir = srvWalDirOf dd → WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  (↑Nk : CoPset) ⊆ WalFs.walAuMask →
  walRowUnl RowsT a iw (fun d => walFilesFactsC id cid σ [] d ∧ d.cut = 0) o → snapLone H0 →
  (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      walFilesH a ∗ Wt o ∗ srvFilesLent Nk Wt RowsT RowsP ∗ walAreaHeld a qp ∗ WalFs.walPreH a.dir H0 }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(a.dir)))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
      walAreaHeld a qp ∗ walFilesH a ∗ Wt o ∗
      (⌜err ≠ GoInterface.nil⌝ ∨
       ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
         ⌜snaps ≠ [] ∧ ∀ s ∈ snaps, s.1 = W64 0⌝) }})

end tornF

section unsaved
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The fresh arm's content at code's pin value `v`** (`walFreshK`'s second and third arms): the pinned content at
`(i, [], b, ic)`, the probed one at `(i, [t], b, ic)`. -/
def walPhC (a : WalA GF) : Nat × WalHist × Bool × (w64 × w64) → WalAbs → IProp GF
  | (i, [], b, ic), w => walFreshPin a i b ic w
  | (i, [t], b, ic), w => walProbeC a i b ic t w
  | _, _ => iprop(False)

/-- **Opening the store at code's pin value `v`** (pinned or probed, any mask holding the store's): its content
`walPhC a v w`, and the store's closing. -/
theorem walStoreF_acc (a : WalA GF) (Q : WalAbs → IProp GF) [∀ w, Timeless (Q w)] (tok : IProp GF) [Timeless tok]
    (γw γk γhw γhw2 γnm γds : GName) (w : WalAbs) (v : Nat × WalHist × Bool × (w64 × w64)) (E : CoPset)
    (hE : (↑walStoreN : CoPset) ⊆ E) (hfr : ∃ k : WalFresh, w.fresh? = some k) (hv : v.2.1.length ≤ 1) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ Q w)) tok ∗
      ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ walHdlP γhw2 ∗ ghostVar γk (1 : Qp).half.half v ∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ⊢ |={E, E \ ↑walStoreN}=>
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ walHdlP γhw2 ∗
        ghostVar γk (1 : Qp).half.half v ∗ walPhC a v w ∗ (walPhC a v w -∗ |={E \ ↑walStoreN, E}=> True) := by
  iintro ⟨#Hinv, Hg, Hp, Hp2, Hk, Hnc⟩
  unfold walStore
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w', Hw', Hrep, HQ⟩ | ⟨#Hcr, Ht⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases ghostVar_agree γw _ _ _ _ $$ Hg Hw' with %hw
  subst hw
  obtain ⟨k0, hk0⟩ := hfr
  iunfold walRepR at Hrep
  icases Hrep with (⟨%iw, %Hs, %dr, %ic', -, HK, -, -⟩ | ⟨%h, HS, -, -⟩ | ⟨Hf, Hq2f⟩)
  · iexfalso; iapply walClosedK_fresh a iw Hs dr ic' w k0 hk0 $$ HK
  · iexfalso; iapply walHdlCur_P $$ [Hp HS]; iframe Hp HS
  iunfold walFreshK at Hf
  icases Hf with ⟨%k, %hk, Hp', Ht, (⟨-, Hk2, -⟩ | ⟨%i', %b, %ic', Hk2, Hk4, Hc, Hm⟩ | ⟨%i', %ic', %b', %t, Hk2, Hk4, Hc, Hm⟩)⟩
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    subst he
    simp [walUnpinV] at hv
  · icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    subst he
    imodintro
    iframe Hnc Hg Hp Hp2 Hk
    simp only [walPhC]
    iframe Hc
    iintro Hc
    iapply Hclose
    inext; ileft; iexists _
    isplitl [Hw']
    · iexact Hw'
    isplitr [HQ]
    rotate_left
    · iexact HQ
    unfold walRepR
    iright; iright
    iframe Hq2f
    unfold walFreshK
    iexists k
    iframe Hp' Ht
    isplitr
    · ipureintro; exact hk
    iright; ileft
    iexists i', b, ic'
    iframe Hk2 Hk4 Hc Hm
  · icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    subst he
    imodintro
    iframe Hnc Hg Hp Hp2 Hk
    simp only [walPhC]
    iframe Hc
    iintro Hc
    iapply Hclose
    inext; ileft; iexists _
    isplitl [Hw']
    · iexact Hw'
    isplitr [HQ]
    rotate_left
    · iexact HQ
    unfold walRepR
    iright; iright
    iframe Hq2f
    unfold walFreshK
    iexists k
    iframe Hp' Ht
    isplitr
    · ipureintro; exact hk
    iright; iright
    iexists i', ic', b', t
    iframe Hk2 Hk4 Hc Hm

/-- **The content's view** at a checked or probed `v` (`v.2.2.1 = true`): the directory's fragment, a WAL with nothing
saved at `ic.1 = 1`, and the content back. -/
theorem walPhC_view (a : WalA GF) (v : Nat × WalHist × Bool × (w64 × w64)) (w : WalAbs) (hb : v.2.2.1 = true) :
    walPhC a v w ⊢ ∃ o : Option WalDur, (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(WalFs.walDirIsI a.dir v.1 o ∗
        ⌜v.2.2.2.1 = W64 1 → ∃ d : WalDur, o = some d ∧ d.H = [] ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗
        (WalFs.walDirIsI a.dir v.1 o -∗ walPhC a v w))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  obtain ⟨i, Hs, b, ic⟩ := v
  simp only at hb
  subst hb
  rcases Hs with _ | ⟨t, _ | ⟨t2, Hs⟩⟩
  · simp only [walPhC, walFreshPin]
    iintro ⟨%o, Hd, %ho, #Hcl⟩
    iexists o
    iframe Hd
    isplitr
    · ipureintro
      intro h1
      obtain ⟨-, -, hns, hic⟩ := ho
      cases o with
      | none => exact absurd rfl (hic (by rw [h1]; decide))
      | some d => exact ⟨d, rfl, (hns d rfl).1, (hns d rfl).2.1, (hns d rfl).2.2.2.2⟩
    iintro Hd
    iexists o
    iframe Hd Hcl
    ipureintro; exact ho
  · simp only [walPhC, walProbeC]
    by_cases h1 : ic.1 = W64 1
    · rw [if_pos h1]
      rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
      · simp only [walRestNC]
        iintro ⟨%d, Hd, #Hcl, %h⟩
        iexists some d
        iunfold WalFs.walDiskAtI at Hd
        iframe Hd
        isplitr
        · ipureintro; intro _; exact ⟨d, rfl, h.1.1, h.1.2.1, h.1.2.2.2.2⟩
        iintro Hd
        iexists d
        iframe Hcl
        isplitl [Hd]
        · iunfold WalFs.walDiskAtI; iexact Hd
        ipureintro; exact h
      · simp only [walRestNC]
        iintro ⟨%hm, %d, Hd, #Hcl, %h⟩
        iexists some d
        iunfold WalFs.walDiskAtI at Hd
        iframe Hd
        isplitr
        · ipureintro; intro _; exact ⟨d, rfl, h.1.1, h.1.2.1, h.1.2.2.2.2⟩
        iintro Hd
        isplitr
        · ipureintro; exact hm
        iexists d
        iframe Hcl
        isplitl [Hd]
        · iunfold WalFs.walDiskAtI; iexact Hd
        ipureintro; exact h
      · simp only [walRestNC]; iintro H; iexfalso; iexact H
    · rw [if_neg h1]
      by_cases h2' : ic.1 = W64 2
      · -- (#92 tornwin stage 2) the `(2, 0)` probe: the unnamed WAL
        rw [if_pos h2']
        iintro Hc
        icases walUnnP_view a i _ w $$ Hc with ⟨-, %d, Hd, -, -, Hback⟩
        iexists some d
        iframe Hd
        isplitr
        · ipureintro; intro h; exact absurd h h1
        iexact Hback
      rw [if_neg h2']
      by_cases h2 : ic.2 = W64 2
      · rw [if_pos h2]
        iintro Hc
        icases walRestDN_view a i w $$ Hc with ⟨%d, Hd, -, Hback⟩
        iexists some d
        iunfold WalFs.walDiskAtI at Hd
        iframe Hd
        isplitr
        · ipureintro; intro h; exact absurd h h1
        iintro Hd
        iapply Hback
        iunfold WalFs.walDiskAtI; iexact Hd
      rw [if_neg h2]
      iintro Hc
      icases walRestAtN_view a i w $$ Hc with ⟨-, %o, Hd, Hback⟩
      iexists o
      iframe Hd
      isplitr
      · ipureintro; intro h; exact absurd h h1
      iintro Hd
      icases Hback $$ Hd with ⟨Hc, -⟩
      iexact Hc
  · simp only [walPhC]; iintro H; iexfalso; iexact H

/-- (H7-discard2, task 3) **`walRestAtN`'s view with the facts of a blank `.made` WAL**: the directory's fragment,
at a `.made md [] 0` a WAL with nothing saved (its clean arm's `walNoSaveD`, or area D's files, whose server history is
empty), and the content back. -/
theorem walRestAtN_viewH (a : WalA GF) (i : Nat) (w : WalAbs) :
    walRestAtN a i w ⊢ ∃ o : Option WalDur, (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(WalFs.walDirIsI a.dir i o ∗
        ⌜(∃ md, w = .made md [] 0) → ∃ d : WalDur, o = some d ∧ d.H = [] ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗
        (WalFs.walDirIsI a.dir i o -∗ walRestAtN a i w))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestAtN, walRestAt]
    iintro ⟨%o, Hd, %hns, #Hcl⟩
    iexists o
    isplitl [Hd]
    · iexact Hd
    isplitr
    · ipureintro; rintro ⟨md, h⟩; cases h
    iintro Hd
    iexists o
    iframe Hd Hcl
    ipureintro; exact hns
  · simp only [walRestAtN, walNilAtN]
    iintro ⟨%hm, (⟨%d, Hd, #Hcl, %hd⟩ | ⟨%σ, %id, %cid, Hk, %hmd⟩)⟩
    · iexists some d
      iunfold WalFs.walDiskAtI at Hd
      isplitl [Hd]
      · iexact Hd
      isplitr
      · ipureintro; intro _; exact ⟨d, rfl, hd.1.1, hd.1.2.1, hd.1.2.2.2.2⟩
      iintro Hd
      isplitr
      · ipureintro; exact hm
      ileft
      iexists d
      iframe Hcl
      isplitl [Hd]
      · iunfold WalFs.walDiskAtI; iexact Hd
      ipureintro; exact hd
    · unfold walFilesKN
      icases Hk with ⟨%d, Hd, #Hn, #Hsy, %hf, #Hpl⟩
      iexists some d
      iunfold WalFs.walDiskAtI at Hd
      isplitl [Hd]
      · iexact Hd
      isplitr
      · ipureintro
        intro _
        exact ⟨d, rfl, by simpa [walSrvHist] using hf.1.1, hf.2.1, hf.2.2.1⟩
      iintro Hd
      isplitr
      · ipureintro; exact hm
      iright
      iexists σ, id, cid
      isplitl [Hd]
      · iexists d
        isplitl [Hd]
        · iunfold WalFs.walDiskAtI; iexact Hd
        iframe Hn Hsy Hpl
        ipureintro; exact hf
      ipureintro; exact hmd
  · simp only [walRestAtN]; iintro H; iexfalso; iexact H

/-- (H7-discard2, task 3) **`walPhC_view` with the facts of a blank `.made` WAL**: at a checked or probed `v`, the view
holds a WAL with nothing saved at `ic.1 = 1` (as `walPhC_view`) and also at any `.made md [] 0` (`walRestAtN_viewH`,
`walRestDN_view`, a checked pin's `walCheckedW`). -/
theorem walPhC_viewU (a : WalA GF) (v : Nat × WalHist × Bool × (w64 × w64)) (w : WalAbs) (hb : v.2.2.1 = true) :
    walPhC a v w ⊢ ∃ o : Option WalDur, (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(WalFs.walDirIsI a.dir v.1 o ∗
        ⌜(v.2.2.2.1 = W64 1 ∨ (∃ md, w = .made md [] 0) ∨ (v.2.1.length = 1 ∧ w = .none ∧ v.2.2.2.1 = W64 2)) →
          ∃ d : WalDur, o = some d ∧ d.H = [] ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗
        (WalFs.walDirIsI a.dir v.1 o -∗ walPhC a v w))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  by_cases h1 : v.2.2.2.1 = W64 1
  · iintro Hc
    icases walPhC_view a v w hb $$ Hc with ⟨%o, Hd, %hf, Hback⟩
    iexists o
    isplitl [Hd]
    · iexact Hd
    isplitr
    · ipureintro; intro _; exact hf h1
    iexact Hback
  obtain ⟨i, Hs, b, ic⟩ := v
  simp only at hb h1 ⊢
  subst hb
  rcases Hs with _ | ⟨t, _ | ⟨t2, Hs⟩⟩
  · simp only [walPhC, walFreshPin]
    iintro ⟨%o, Hd, %ho, #Hcl⟩
    iexists o
    isplitl [Hd]
    · iexact Hd
    isplitr
    · ipureintro
      rintro (h | ⟨md, hm⟩ | ⟨hl, -, -⟩)
      · exact absurd h h1
      rotate_right
      · simp at hl
      · obtain ⟨hcw, -, hns, -⟩ := ho
        rcases hcw with h | ⟨md', d, -, rfl, -⟩
        · rw [h] at hm; cases hm
        · exact ⟨d, rfl, (hns d rfl).1, (hns d rfl).2.1, (hns d rfl).2.2.2.2⟩
    iintro Hd
    iexists o
    iframe Hd Hcl
    ipureintro; exact ho
  · simp only [walPhC, walProbeC]
    rw [if_neg h1]
    by_cases h2' : ic.1 = W64 2
    · -- (#92 tornwin stage 2) the `(2, 0)` probe: the unnamed WAL, at `.none`
      rw [if_pos h2']
      iintro Hc
      icases walUnnP_view a i t w $$ Hc with ⟨%hw, %d, Hd, %hd, #Hpl, Hback⟩
      iexists some d
      iframe Hd
      isplitr
      · ipureintro
        intro _
        exact ⟨d, rfl, hd.1.1, hd.1.2.1, hd.1.2.2.2.2⟩
      iexact Hback
    rw [if_neg h2']
    by_cases h2 : ic.2 = W64 2
    · rw [if_pos h2]
      iintro Hc
      icases walRestDN_view a i w $$ Hc with ⟨%d, Hd, %hd, Hback⟩
      iexists some d
      iunfold WalFs.walDiskAtI at Hd
      isplitl [Hd]
      · iexact Hd
      isplitr
      · ipureintro; intro _; exact ⟨d, rfl, hd.2.1.1, hd.2.1.2.1, hd.2.1.2.2.2.2⟩
      iintro Hd
      iapply Hback
      iunfold WalFs.walDiskAtI; iexact Hd
    rw [if_neg h2]
    iintro Hc
    icases walRestAtN_viewH a i w $$ Hc with ⟨%o, Hd, %hm, Hback⟩
    iexists o
    isplitl [Hd]
    · iexact Hd
    isplitr
    · ipureintro
      rintro (h | h | ⟨-, -, h⟩)
      · exact absurd h h1
      · exact hm h
      · exact absurd h h2'
    iexact Hback
  · simp only [walPhC]; iintro H; iexfalso; iexact H

/-- **The content's cleanliness** at `ic.1 = 1` (a checked pin on a WAL, or a named clean probe). -/
theorem walPhC_clean (a : WalA GF) (v : Nat × WalHist × Bool × (w64 × w64)) (w : WalAbs) (hb : v.2.2.1 = true) :
    walPhC a v w ⊢ walPhC a v w ∗ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      if decide (v.2.2.2.1 = W64 1) then WalFs.walCleanI a.dir v.1 else iprop(emp)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  by_cases h1 : v.2.2.2.1 = W64 1
  · simp only [decide_eq_true_eq, h1, ↓reduceIte]
    obtain ⟨i, Hs, b, ic⟩ := v
    simp only at hb h1 ⊢
    subst hb
    rcases Hs with _ | ⟨t, _ | ⟨t2, Hs⟩⟩
    · simp only [walPhC, walFreshPin]
      iintro ⟨%o, Hd, %ho, #Hcl⟩
      icases Hcl with (%hn | #Hcl | ⟨%ht, -⟩)
      · exact absurd hn (ho.2.2.2 (by rw [h1]; decide))
      rotate_left
      · exfalso
        exact absurd (h1.symm.trans ht.1) (by decide)
      isplitl [Hd]
      · iexists o
        iframe Hd
        isplitr
        · ipureintro; exact ho
        iright; ileft; iexact Hcl
      iexact Hcl
    · simp only [walPhC, walProbeC]
      rw [if_pos h1]
      rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
      · simp only [walRestNC]
        iintro ⟨%d, Hd, #Hcl, %h⟩
        isplitl [Hd]
        · iexists d
          iframe Hd Hcl
          ipureintro; exact h
        iexact Hcl
      · simp only [walRestNC]
        iintro ⟨%hm, %d, Hd, #Hcl, %h⟩
        isplitl [Hd]
        · isplitr
          · ipureintro; exact hm
          iexists d
          iframe Hd Hcl
          ipureintro; exact h
        iexact Hcl
      · simp only [walRestNC]; iintro H; iexfalso; iexact H
    · simp only [walPhC]; iintro H; iexfalso; iexact H
  · simp only [decide_eq_true_eq, h1, ↓reduceIte]
    iintro H
    iframe H

/-- What `Unsaved`'s update hands back: code's pieces, and at `ic.1 = 1` or a blank `.made` a WAL with nothing saved. -/
def walUnsQ (γw γk γhw γhw2 : GName) (w : WalAbs) (v : Nat × WalHist × Bool × (w64 × w64)) (o : Option WalDur) :
    IProp GF :=
  iprop(ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ walHdlP γhw2 ∗ ghostVar γk (1 : Qp).half.half v ∗
    ⌜(v.2.2.2.1 = W64 1 ∨ (∃ md, w = .made md [] 0) ∨ (v.2.1.length = 1 ∧ w = .none ∧ v.2.2.2.1 = W64 2)) →
      ∃ d : WalDur, o = some d ∧ d.H = [] ∧ d.cut = 0 ∧ d.pur = 0⌝)

/-- **`wal.Unsaved(lg, dir)` on the fresh store** at code's checked or probed value `v` (`bootstrap.go:85`): the
update reads the content's view (`walPhC_view`); at `ic.1 = 1` the content is clean (`walPhC_clean`), so with the file
system not failing `Unsaved` answers `(true, nil)`. -/
theorem walFreshUnsaved
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName)
    (w : WalAbs) (v : Nat × WalHist × Bool × (w64 × w64)) (lg : Loc) (dir : GoString)
    (hfr : ∃ k : WalFresh, w.fresh? = some k) (hb : v.2.2.1 = true) (hv : v.2.1.length ≤ 1)
    (hne : @Fs.FsNoErr a.ext) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walAreaFreshAK a dir ∗ ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ walHdlP γhw2 ∗ ghostVar γk (1 : Qp).half.half v ∗
        walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #lg)) (Val #dir))
    {{ (b : Bool) (err : GoInterface), RET (PairV #b #err); walAreaFreshAK a dir ∗
        ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ walHdlP γhw2 ∗ ghostVar γk (1 : Qp).half.half v ∗
        ⌜v.2.2.2.1 = W64 1 → b = true ∧ err = GoInterface.nil⌝ ∗
        -- (U1, H7-discard2 task 3) `(false, nil)` at a blank `.made` only at an incarnation recorded torn
        -- (data2-torn × tornwin stage 2) and at the probe's unnamed WAL (`(2, 0)`, `.none`, nothing saved)
        (⌜b = false → err = GoInterface.nil →
            ((∃ md, w = .made md [] 0) ∨ (v.2.1.length = 1 ∧ w = .none ∧ v.2.2.2.1 = W64 2)) → False⌝ ∨
          WalFs.walTornI (W := a.W) a.dir v.1) }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hlg, Hak, Hg, Hhp, Hhp2, Hk, #Hs⟩ HΦ
  iapply (wp_notCrashed_acc _ _ rfl)
  iintro Hnc
  -- the content's cleanliness at `ic.1 = 1`, read at the step
  ihave Hcl : iprop(|={⊤}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ghostVar γw (1 : Qp).half w ∗
      walHdlP γhw ∗ walHdlP γhw2 ∗ ghostVar γk (1 : Qp).half.half v ∗
      (if decide (v.2.2.2.1 = W64 1) then WalFs.walCleanI a.dir v.1 else iprop(emp))) $$ [Hg Hhp Hhp2 Hk Hnc]
  · imod walStoreF_acc a X (token γtw) γw γk γhw γhw2 γnm γds w v ⊤ (fun _ _ => CoPset.mem_full) hfr hv
      $$ [Hs Hg Hhp Hhp2 Hk Hnc] with ⟨Hnc, Hg, Hhp, Hhp2, Hk, Hc, Hclose⟩
    · iframe Hs Hg Hhp Hhp2 Hk Hnc
    icases walPhC_clean a v w hb $$ Hc with ⟨Hc, Hif⟩
    imod Hclose $$ Hc with -
    imodintro
    iframe Hnc Hg Hhp Hhp2 Hk Hif
  imod Hcl with ⟨Hnc, Hg, Hhp, Hhp2, Hk, Hif⟩
  imodintro
  iframe Hnc
  iunfold walAreaFreshAK at Hak
  icases Hak with ⟨%hpa, #Hao, #Hdd, Hpath, Hres, Hcp, Htok⟩
  obtain ⟨hdir, hia, hca, hsp⟩ := hpa
  subst hdir
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  ihave Hau : iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI a.dir v.1 o }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDirIsI a.dir v.1 o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walUnsQ γw γk γhw γhw2 w v o }>)
      $$ [Hg Hhp Hhp2 Hk]
  · iintro Hnc
    iauintro
    unfold atomic_acc
    imod walStoreF_acc a X (token γtw) γw γk γhw γhw2 γnm γds w v WalFs.walAuMask walStoreN_sub_walAuMask hfr hv
      $$ [Hs Hg Hhp Hhp2 Hk Hnc] with ⟨Hnc, Hg, Hhp, Hhp2, Hk, Hc, Hclose⟩
    · iframe Hs Hg Hhp Hhp2 Hk Hnc
    icases walPhC_viewU a v w hb $$ Hc with ⟨%o, Hd, %hf, Hback⟩
    iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
    iintro Hmc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iexists o
    iframe Hd
    isplit
    · iintro Hd
      imod Hmc with -
      ihave Hc := Hback $$ Hd
      imod Hclose $$ Hc with -
      imodintro
      iframe Hnc Hg Hhp Hhp2 Hk
    · iintro Hd
      imod Hmc with -
      ihave Hc := Hback $$ Hd
      imod Hclose $$ Hc with -
      imodintro
      iframe Hnc
      unfold walUnsQ
      iframe Hg Hhp Hhp2 Hk
      ipureintro; exact hf
  wp_apply (hUn lg a.R a.jr a.r a.dir go!"wal" (1 : Qp) (walUnsQ γw γk γhw γhw2 w v) v.1
      (decide (v.2.2.2.1 = W64 1)) hia hnm hca a.fits)
    $$ [Hpath Hres Hcp Htok Hau Hif] as %b %err ⟨Hpath, Hres, Hcp, Htok, %o, HQ, -, %hcl, #Hu1⟩
  · iframe; iframe #
  iapply HΦ
  unfold walUnsQ
  icases HQ with ⟨Hg, Hhp, Hhp2, Hk, %hf⟩
  iframe Hg Hhp Hhp2 Hk
  isplitl [Hpath Hres Hcp Htok]
  · iunfold walAreaFreshAK
    iframe Hpath Hres Hcp Htok Hao Hdd
    ipureintro; exact ⟨rfl, hia, hca, hsp⟩
  isplitr [Hu1]
  · ipureintro
    intro h1
    rcases hcl (by simpa using h1) (hf (Or.inl h1)) with h | h
    · exact h
    · exact absurd (@Fs.FsNoErr.on a.ext _ hne) h
  icases Hu1 with (%hu | #Ht)
  · ileft; ipureintro
    intro hb' he hm
    exact hu hb' he (hf (Or.inr hm))
  · iright; iexact Ht

end unsaved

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
