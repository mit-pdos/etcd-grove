/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M1's WAL component; H7-discard, 2026-12-09).** The WAL store's side of the first start's
laws (`BootFirstComp.lean`, MR8′): `walExistF.law` (`walExistF_holds`) at the WAL side's `Wt` (`walWt`): code's
witness after `Exist`'s `true`, the store probed at the WAL at rest (`walRWP`) or pinned checked on a view `Exist` may
answer either way on (`walRWF … (some …)`), with the area's fresh pieces (the other rows of `compLeftAK`'s arms are
dropped: what follows `true` needs only the fresh pieces), the store, its area invariant and the no-error premise.

Defs tier: definitions and lemmas only.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootFirstComp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalFreshOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalFreshDiscard

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section exist
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The WAL side after `Exist`'s `true`** (`BtFWal.Wt`): the no-error premise and the directory facts, the area's
fresh pieces, the store and the area's invariant, and code's witness (`walExistOut … true`: probed, or pinned
checked). -/
def walWt (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    (γw γk γhw γhw2 γnm γds γtw : GName) : IProp GF :=
  iprop(⌜@Fs.FsNoErr a.ext ∧ a.dir = srvWalDirOf cfg.DataDir' ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
    walAreaFreshAK a (srvWalDirOf cfg.DataDir') ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
    walAreaInv a ∗ ∃ w : WalAbs, walExistOut γw γk γhw γhw2 w true)

/-- `compLeftAK`'s four arms give the area's fresh pieces (the blank, unnamed and torn rows lend them,
`walAreaBlankAK_lend` …; the rest dropped). -/
theorem compLeftAK_fresh (a : WalA GF) (dd : GoString) :
    compLeftAK a dd ⊢ walAreaFreshAK a (srvWalDirOf dd) := by
  unfold compLeftAK
  iintro (Hak | Hak | Hak | Hak)
  · iexact Hak
  · icases walAreaBlankAK_lend _ _ $$ Hak with ⟨Hak, -⟩
    iexact Hak
  · icases walAreaUnnamedAK_lend _ _ $$ Hak with ⟨Hak, -⟩
    iexact Hak
  · icases walAreaTornAK_lend _ _ $$ Hak with ⟨Hak, -⟩
    iexact Hak

/-- **`walExistF.law`** at a WAL side whose `Wt` is `walWt`, from `wal.Exist.spec` (through `walFreshExist`). -/
theorem walExistF_holds
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    [go.BasicIntoValInj] (T : BtFWal GF)
    (hT : ∀ cfg a X γw γk γhw γhw2 γnm γds γtw, T.Wt cfg a X γw γk γhw γhw2 γnm γds γtw = walWt cfg a X γw γk γhw γhw2 γnm γds γtw) :
    walExistF.law T := by
  intro cfg a X _ γw γk γhw γhw2 γnm γds γtw w had hdd hgap hne
  rw [hdd]
  iintro %Φ ⟨#Hpkg, Hak, Hw, #Hs, #Hai⟩ HΦ
  ihave Hak := compLeftAK_fresh a cfg.DataDir' $$ Hak
  have hfe : @Fs.FsNoErrAt a.ext (srvWalDirOf cfg.DataDir') := by
    have hf := a.fits
    rw [had] at hf
    exact ⟨@Fs.FsNoErr.on a.ext _ hne, ⟨by have := hf.1; omega, hf.2⟩⟩
  wp_apply (walFreshExist hEx a X γw γk γhw γhw2 γnm γds γtw w (srvWalDirOf cfg.DataDir') hfe) $$ [Hak Hw]
    as %b ⟨Hak, Hout⟩
  · iframe Hak Hw Hs Hai
  iapply HΦ
  iunfold walExistOut at Hout
  icases Hout with ⟨%hw, %i, %ic, (⟨%hb, %h0c, Hr⟩ | ⟨%hb, Hr⟩)⟩
  · ileft
    isplitr
    · ipureintro; exact hb
    isplitl [Hak]
    · iunfold bootFs.walPartK
      iframe Hak
      ipureintro; exact ⟨hdd, hgap⟩
    iexists w, i, ic
    isplitr
    · ipureintro; exact hw
    isplitr
    · ipureintro; exact h0c
    iexact Hr
  · iright
    isplitr
    · ipureintro; exact hb
    rw [hT]
    iunfold walWt
    iframe Hak Hs Hai
    isplitr
    · ipureintro; exact ⟨hne, had, hdd⟩
    iexists w
    iunfold walExistOut
    isplitr
    · ipureintro; exact hw
    iexists i, ic
    iright
    isplitr
    · ipureintro; rfl
    iexact Hr

/-- **The WAL side after `Unsaved`'s `(false, nil)` or error** (`BtFWal.Wh`, `BtFWal.We`): as `walWt`, code's witness
probed at an `ic` with `ic.1 ≠ 1` (only area D's: every other phase answers `(true, nil)`). -/
def walWh (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    (γw γk γhw γhw2 γnm γds γtw : GName) : IProp GF :=
  iprop(⌜@Fs.FsNoErr a.ext ∧ a.dir = srvWalDirOf cfg.DataDir' ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
    walAreaFreshAK a (srvWalDirOf cfg.DataDir') ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
    walAreaInv a ∗ ∃ (w : WalAbs) (i : Nat) (ic : w64 × w64),
      ⌜(w = .none ∨ ∃ md, w = .made md [] 0) ∧ ic.1 ≠ W64 1⌝ ∗ walRWP γw γk γhw γhw2 w i true ic)

/-- **The WAL side after `Unsaved`'s `(true, nil)`** (`BtFWal.Wu`; H7-discard2 2026-12-09, for `Discard`): as `walWt`,
with code's witness as `Unsaved` found it, not unpinned, so that `Discard` names the incarnation `i` the store's
content holds: probed (`walRWP … w i true ic`, at `ic.1 = 1` a named clean WAL, else area D's `.made` files, or, #92
tornwin stage 2, at `(2, 0)` the unnamed WAL at `.none` a crash in `Discard`'s window left), or the checked pin at `(1, 0)`
(a WAL `Exist` answered `true` on); a fresh phase with nothing saved. -/
def walWu (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    (γw γk γhw γhw2 γnm γds γtw : GName) : IProp GF :=
  iprop(⌜@Fs.FsNoErr a.ext ∧ a.dir = srvWalDirOf cfg.DataDir' ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
    walAreaFreshAK a (srvWalDirOf cfg.DataDir') ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
    walAreaInv a ∗ ∃ (w : WalAbs) (i : Nat) (ic : w64 × w64),
      ⌜(w = .none ∨ ∃ md, w = .made md [] 0) ∧ (ic.1 = W64 1 ∨ (∃ md, w = .made md [] 0) ∨ ic = (W64 2, W64 0))⌝ ∗
      (walRWP γw γk γhw γhw2 w i true ic ∨ (⌜ic = (W64 1, W64 0)⌝ ∗ walRWF γw γk γhw γhw2 w (some (i, true, ic)))))

/-- **`walUnsavedF.law`** at a WAL side whose `Wt`, `Wu`, `Wh`, `We` are `walWt`, `walWu`, `walWh`, `walWh`, from
`wal.Unsaved.spec` (through `walFreshUnsaved`): code's witness kept as it was. -/
theorem walUnsavedF_holds
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (T : BtFWal GF)
    (hWt : ∀ cfg a X γw γk γhw γhw2 γnm γds γtw, T.Wt cfg a X γw γk γhw γhw2 γnm γds γtw = walWt cfg a X γw γk γhw γhw2 γnm γds γtw)
    (hWu : ∀ cfg a X γw γk γhw γhw2 γnm γds γtw, T.Wu cfg a X γw γk γhw γhw2 γnm γds γtw = walWu cfg a X γw γk γhw γhw2 γnm γds γtw)
    (hWh : ∀ cfg a X γw γk γhw γhw2 γnm γds γtw, T.Wh cfg a X γw γk γhw γhw2 γnm γds γtw = walWh cfg a X γw γk γhw γhw2 γnm γds γtw)
    (hWe : ∀ cfg a X γw γk γhw γhw2 γnm γds γtw, T.We cfg a X γw γk γhw γhw2 γnm γds γtw = walWh cfg a X γw γk γhw γhw2 γnm γds γtw) :
    walUnsavedF.law T := by
  intro cfg a X _ γw γk γhw γhw2 γnm γds γtw had hdd
  rw [hWt, hWu, hWh, hWe]
  unfold bootFirstG.unsaved.law
  rw [hdd]
  iintro %Φ ⟨#Hpkg, #Hlg, Ht⟩ HΦ
  iunfold walWt at Ht
  icases Ht with ⟨%hp, Hak, #Hs, #Hai, %w, Hout⟩
  obtain ⟨hne, had', hdd'⟩ := hp
  iunfold walExistOut at Hout
  icases Hout with ⟨%hw, %i, %ic, (⟨%hf, -⟩ | ⟨-, Hr⟩)⟩
  · cases hf
  -- (#92 tornwin stage 2) `Exist`'s pin at `(2, 0)` (the unnamed WAL at `.none`) back to its probe (`walStoreF_reprobe`)
  iapply (wp_notCrashed_acc _ _ rfl)
  iintro Hnc
  ihave Hr2 : iprop(|={⊤}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      ((⌜ic.1 = W64 1 ∨ (∃ md, w = .made md [] 0) ∨ ic = (W64 2, W64 0)⌝ ∗ walRWP γw γk γhw γhw2 w i true ic) ∨
        (⌜ic = (W64 1, W64 0)⌝ ∗ walRWF γw γk γhw γhw2 w (some (i, true, ic))))) $$ [Hr Hnc]
  · icases Hr with (⟨%hic1, Hr⟩ | ⟨%hic, Hr⟩)
    · imodintro
      iframe Hnc
      ileft
      iframe Hr
      ipureintro
      rcases hic1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hic with rfl | ⟨rfl, hw0⟩
      · imodintro
        iframe Hnc
        iright
        iframe Hr
        ipureintro; rfl
      · imod walStoreF_reprobe a X (token γtw) γw γk γhw γhw2 γnm γds w i ⊤ (fun _ _ => CoPset.mem_full) hw0
          $$ [Hs Hr Hnc] with ⟨Hnc, Hr⟩
        · iframe Hs Hr Hnc
        imodintro
        iframe Hnc
        ileft
        iframe Hr
        ipureintro; exact Or.inr (Or.inr rfl)
  imod Hr2 with ⟨Hnc, Hr⟩
  imodintro
  iframe Hnc
  icases Hr with (⟨%hic1, Hr⟩ | ⟨%hic, Hr⟩)
  · -- probed
    iunfold walRWP at Hr
    icases Hr with ⟨Hg, Hhp, Hhp2, %hfr, %t, Hk⟩
    wp_apply (walFreshUnsaved hUn a X γw γk γhw γhw2 γnm γds γtw w (i, [t], true, ic) cfg.Logger' (srvWalDirOf cfg.DataDir')
        hfr rfl (by simp) hne) $$ [Hak Hg Hhp Hhp2 Hk] as %b %err ⟨Hak, Hg, Hhp, Hhp2, Hk, %hbt⟩
    · iframe Hak Hg Hhp Hhp2 Hk Hs Hlg
    iapply HΦ
    by_cases hb : b = true ∧ err = GoInterface.nil
    · ileft
      isplitr
      · ipureintro; exact hb
      iunfold walWu
      iframe Hak Hs Hai
      isplitr
      · ipureintro; exact ⟨hne, had', hdd'⟩
      iexists w, i, ic
      isplitr
      · ipureintro; exact ⟨hw, hic1⟩
      ileft
      iunfold walRWP
      iframe Hg Hhp Hhp2
      isplitr
      · ipureintro; exact hfr
      iexists t
      iexact Hk
    · iright
      have hic1' : ic.1 ≠ W64 1 := fun h => hb (hbt h)
      by_cases he : err = GoInterface.nil
      · ileft
        isplitr
        · ipureintro; exact ⟨by cases b <;> simp_all, he⟩
        iunfold walWh
        iframe Hak Hs Hai
        isplitr
        · ipureintro; exact ⟨hne, had', hdd'⟩
        iexists w, i, ic
        isplitr
        · ipureintro; exact ⟨hw, hic1'⟩
        iunfold walRWP
        iframe Hg Hhp Hhp2
        isplitr
        · ipureintro; exact hfr
        iexists t
        iexact Hk
      · iright
        isplitr
        · ipureintro; exact he
        iunfold walWh
        iframe Hak Hs Hai
        isplitr
        · ipureintro; exact ⟨hne, had', hdd'⟩
        iexists w, i, ic
        isplitr
        · ipureintro; exact ⟨hw, hic1'⟩
        iunfold walRWP
        iframe Hg Hhp Hhp2
        isplitr
        · ipureintro; exact hfr
        iexists t
        iexact Hk
  · -- pinned on a WAL: `(true, nil)`
    subst hic
    iunfold walRWF at Hr
    icases Hr with ⟨Hg, Hhp, Hhp2, %hfr, Hk⟩
    wp_apply (walFreshUnsaved hUn a X γw γk γhw γhw2 γnm γds γtw w (i, [], true, (W64 1, W64 0)) cfg.Logger'
        (srvWalDirOf cfg.DataDir') hfr rfl (by simp) hne) $$ [Hak Hg Hhp Hhp2 Hk] as %b %err ⟨Hak, Hg, Hhp, Hhp2, Hk, %hbt⟩
    · iframe Hak Hg Hhp Hhp2 Hk Hs Hlg
    have hb : b = true ∧ err = GoInterface.nil := hbt rfl
    iapply HΦ
    ileft
    isplitr
    · ipureintro; exact hb
    iunfold walWu
    iframe Hak Hs Hai
    isplitr
    · ipureintro; exact ⟨hne, had', hdd'⟩
    iexists w, i, (W64 1, W64 0)
    isplitr
    · ipureintro; exact ⟨hw, Or.inl rfl⟩
    iright
    isplitr
    · ipureintro; rfl
    iunfold walRWF
    iframe Hg Hhp Hhp2 Hk
    ipureintro; exact hfr

/-- **`walUnsavedLensF.law`** at a WAL side whose `Wu` is `walWu`: code's half of `γw`, from either arm, lent and
returned. -/
theorem walUnsavedLensF_holds (T : BtFWal GF)
    (hWu : ∀ cfg a X γw γk γhw γhw2 γnm γds γtw, T.Wu cfg a X γw γk γhw γhw2 γnm γds γtw = walWu cfg a X γw γk γhw γhw2 γnm γds γtw) :
    walUnsavedLensF.law T := by
  intro cfg a X _ γw γk γhw γhw2 γnm γds γtw had hdd
  rw [hWu]
  iunfold walWu
  iintro ⟨%hp, Hak, #Hs, #Hai, %w, %i, %ic, %hw, Hr⟩
  have hfw : w.fresh? = some .none ∨ ∃ md, w.fresh? = some (.unsaved md) := by
    rcases hw.1 with rfl | ⟨md, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨md, rfl⟩
  icases Hr with (Hr | ⟨%hic, Hr⟩)
  · iunfold walRWP at Hr
    icases Hr with ⟨Hg, Hrest⟩
    iexists w
    iframe Hg
    isplitr
    · ipureintro; exact hfw
    iintro Hg
    iframe Hak Hs Hai
    isplitr
    · ipureintro; exact hp
    iexists w, i, ic
    isplitr
    · ipureintro; exact hw
    ileft
    iunfold walRWP
    iframe Hg Hrest
  · iunfold walRWF at Hr
    icases Hr with ⟨Hg, Hrest⟩
    iexists w
    iframe Hg
    isplitr
    · ipureintro; exact hfw
    iintro Hg
    iframe Hak Hs Hai
    isplitr
    · ipureintro; exact hp
    iexists w, i, ic
    isplitr
    · ipureintro; exact hw
    iright
    isplitr
    · ipureintro; exact hic
    iunfold walRWF
    iframe Hg Hrest

/-- **`Discard`'s two updates at a content that is not clean** (OPEN, a hypothesis, never an axiom; H7-discard2
2026-12-09, the coordinator's ruling (b); ledger "#92 H7-discard2: `walDiscardF'.law` and `walDiscDirtyF.law`"; to be
discharged by the store state for an unnamed torn WAL, ruling (a), a separate helper): at `walWu`'s probed arm at
`ic.1 ≠ 1` (a `.made` WAL: area D's torn files, or a clean one; or, #92 tornwin stage 2, ledger "#92 tornwin stage 2",
coordinator-E #92 7582769145, at `.none` the `(2, 0)` probe, the unnamed WAL a crash in `Discard`'s window left), code's
witness, the frame `Fd` and the payload's
update give `wal.Discard.spec`'s `AU₁` at `i` (the store re-closed, at its commit, at a phase `Q₁ d` holds) and `AU₂`
from `Q₁ d` (the store opened there at `walDiskAtI dir (i+1) d'`, re-closed at `.none` checked at `i+2`), as
`walDiscAUs` gives at a clean content. -/
abbrev walDiscDirtyF.law : Prop :=
  ∀ (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName) (Fd : IProp GF)
    (w : WalAbs) (i : Nat) (t : WalOp) (ic : w64 × w64), ic.1 ≠ W64 1 →
    ((∃ md, w = .made md [] 0) ∨ (w = .none ∧ ic = (W64 2, W64 0))) →
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
      walAreaInv a ⊢
      walRmShot γds -∗
      ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ walHdlP γhw2 ∗ ghostVar γk (1 : Qp).half.half (i, [t], true, ic) -∗
      Fd -∗ btfDiscUpd X Fd -∗
      ∃ Q₁ : WalDur → IProp GF,
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(Fs.osAUncX (L := hG.goose_localGS) (fun d : WalDur => WalFs.walDiskAtI a.dir i d)
          (fun d (_ : Unit) => iprop(WalFs.walDiskAtI a.dir (i + 1) { d with named := false } ∗
            □ (WalFs.walCleanI a.dir i -∗ WalFs.walCleanI a.dir (i + 1))))
          (fun d _ => Q₁ d) WalFs.walAuMask ∗
        (∀ d : WalDur, Q₁ d -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
          AU <{ ∃∃ d' : WalDur, WalFs.walDiskAtI a.dir (i + 1) d' }> @ WalFs.walAuMask, ∅
            <{ WalFs.walAbsentI a.dir (i + 2), COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
              (Fd ∗ walRWF γw γk γhw γhw2 .none (some (i + 2, true, (W64 0, W64 1)))) }>)))

/-- **`walDiscardF.law`** at a WAL side whose `Wu` is `walWu`: `wal.Discard.spec` (`walFreshDiscardG`), its updates
from the store (`walDiscAUs`) at the clean contents (`ic.1 = 1`, probed or checked), from `walDiscDirtyF.law` at the
rest. -/
theorem walDiscardF_holds
    (hDis : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Discard.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (hD : walDiscDirtyF.law (GF := GF)) (T : BtFWal GF)
    (hWu : ∀ cfg a X γw γk γhw γhw2 γnm γds γtw, T.Wu cfg a X γw γk γhw γhw2 γnm γds γtw = walWu cfg a X γw γk γhw γhw2 γnm γds γtw) :
    walDiscardF.law T := by
  intro cfg a X _ γw γk γhw γhw2 γnm γds γtw Fd had hdd hgap
  rw [hWu]
  iintro %Φ ⟨#Hpkg, #Hlg, Hwu, HFd, Hu, #Hrm⟩ HΦ
  iunfold walWu at Hwu
  icases Hwu with ⟨%hp, Hak, #Hs, #Hai, %w, %i, %ic, %hw, Hr⟩
  obtain ⟨hne, had', hdd'⟩ := hp
  obtain ⟨hw0, hw1⟩ := hw
  rw [hdd]
  -- code's witness gives the two updates, at the incarnation `i`
  ihave Haus : iprop(∃ Q₁ : WalDur → IProp GF,
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(Fs.osAUncX (L := hG.goose_localGS) (fun d : WalDur => WalFs.walDiskAtI a.dir i d)
        (fun d (_ : Unit) => iprop(WalFs.walDiskAtI a.dir (i + 1) { d with named := false } ∗
          □ (WalFs.walCleanI a.dir i -∗ WalFs.walCleanI a.dir (i + 1))))
        (fun d _ => Q₁ d) WalFs.walAuMask ∗
      (∀ d : WalDur, Q₁ d -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ d' : WalDur, WalFs.walDiskAtI a.dir (i + 1) d' }> @ WalFs.walAuMask, ∅
          <{ WalFs.walAbsentI a.dir (i + 2), COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
            (Fd ∗ walRWF γw γk γhw γhw2 .none (some (i + 2, true, (W64 0, W64 1)))) }>)))) $$ [Hr HFd Hu]
  · icases Hr with (Hr | ⟨%hic, Hr⟩)
    · iunfold walRWP at Hr
      icases Hr with ⟨Hg, Hp, Hp2, %hfr, %t, Hk⟩
      by_cases h1 : ic.1 = W64 1
      · iexists (fun _ => walRWF γw γk γhw γhw2 w (some (i + 1, true, (W64 1, W64 1))))
        iapply walDiscAUs a X γw γk γhw γhw2 γnm γds γtw w (i, [t], true, ic) hfr (by simp) rfl h1 Fd hw0 $$ Hs Hrm [Hg Hp Hp2 Hk] HFd Hu
        iframe Hg Hp Hp2 Hk
      · have hw' : (∃ md, w = .made md [] 0) ∨ (w = .none ∧ ic = (W64 2, W64 0)) := by
          rcases hw1.resolve_left h1 with h | h
          · exact Or.inl h
          · rcases hw0 with h0 | h0
            · exact Or.inr ⟨h0, h⟩
            · exact Or.inl h0
        iapply hD a X γw γk γhw γhw2 γnm γds γtw Fd w i t ic h1 hw' $$ [] Hrm [Hg Hp Hp2 Hk] HFd Hu
        · iframe Hs Hai
        · iframe Hg Hp Hp2 Hk
    · subst hic
      iunfold walRWF at Hr
      icases Hr with ⟨Hg, Hp, Hp2, %hfr, Hk⟩
      iexists (fun _ => walRWF γw γk γhw γhw2 w (some (i + 1, true, (W64 1, W64 1))))
      iapply walDiscAUs a X γw γk γhw γhw2 γnm γds γtw w (i, [], true, (W64 1, W64 0)) hfr (by simp) rfl rfl Fd hw0
        $$ Hs Hrm [Hg Hp Hp2 Hk] HFd Hu
      iframe Hg Hp Hp2 Hk
  icases Haus with ⟨%Q₁, Hau1, Hau2⟩
  wp_apply (walFreshDiscardG hDis a γw γk γhw γhw2 i Q₁ cfg.Logger' (srvWalDirOf cfg.DataDir') Fd hne)
    $$ [Hak Hau1 Hau2] as %err Hq
  · iframe Hak Hau1 Hau2
    try iexact Hlg
  iapply HΦ
  icases Hq with (⟨%he, #Hf⟩ | ⟨%he, Hak, HFd, Hr⟩)
  · ileft; iframe Hf; ipureintro; exact he
  · iright
    isplitr
    · ipureintro; exact he
    iframe HFd
    isplitl [Hak]
    · iunfold bootFs.walPartK; iframe Hak; ipureintro; exact ⟨hdd', hgap⟩
    iexists i + 2, (W64 0, W64 1)
    iexact Hr

end exist

end Robust
end etcd_dist
end EtcdGrove
end Perennial
