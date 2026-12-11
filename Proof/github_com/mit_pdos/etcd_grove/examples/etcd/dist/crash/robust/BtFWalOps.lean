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
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalFreshTorn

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

/-- **The WAL side after `Unsaved`'s `(false, nil)`** (`BtFWal.Wh`; H7-discard2 task 3, ledger "H7-discard2 task 3"): as
`walWt`, code's witness probed at an `ic` with `ic.1 ≠ 1` at a blank `.made` WAL (only area D's: every other phase
answers `(true, nil)`), at an incarnation recorded torn (`walTornI`, `wal.Unsaved.spec`'s U1). (data2-torn × tornwin
stage 2, (A); E #92 7590120115) Also the unnamed WAL at `.none` that tornwin's `(2, 0)` probe holds, its ids in the
probe's op (`walTArm`). -/
def walWh (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    (γw γk γhw γhw2 γnm γds γtw : GName) : IProp GF :=
  iprop(⌜@Fs.FsNoErr a.ext ∧ a.dir = srvWalDirOf cfg.DataDir' ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
    walAreaFreshAK a (srvWalDirOf cfg.DataDir') ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
    walAreaInv a ∗ ∃ (w : WalAbs) (i : Nat) (ic : w64 × w64) (t : WalOp),
      ⌜walTArm w t ic ∧ ∃ k : WalFresh, w.fresh? = some k⌝ ∗ walTWt γw γk γhw γhw2 w i t ic WalPh.handle ∗
      WalFs.walTornI (W := a.W) a.dir i)

/-- **The WAL side after `Unsaved`'s error** (`BtFWal.We`): as `walWt`, code's witness probed at an `ic` with
`ic.1 ≠ 1` (only area D's: every other phase answers `(true, nil)`). `walWh`'s text before task 3. -/
def walWe (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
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

/-- **`walUnsavedF.law`** at a WAL side whose `Wt`, `Wu`, `Wh`, `We` are `walWt`, `walWu`, `walWh`, `walWe`, from
`wal.Unsaved.spec` (through `walFreshUnsaved`): code's witness kept as it was. -/
theorem walUnsavedF_holds
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (T : BtFWal GF)
    (hWt : ∀ cfg a X γw γk γhw γhw2 γnm γds γtw, T.Wt cfg a X γw γk γhw γhw2 γnm γds γtw = walWt cfg a X γw γk γhw γhw2 γnm γds γtw)
    (hWu : ∀ cfg a X γw γk γhw γhw2 γnm γds γtw, T.Wu cfg a X γw γk γhw γhw2 γnm γds γtw = walWu cfg a X γw γk γhw γhw2 γnm γds γtw)
    (hWh : ∀ cfg a X γw γk γhw γhw2 γnm γds γtw, T.Wh cfg a X γw γk γhw γhw2 γnm γds γtw = walWh cfg a X γw γk γhw γhw2 γnm γds γtw)
    (hWe : ∀ cfg a X γw γk γhw γhw2 γnm γds γtw, T.We cfg a X γw γk γhw γhw2 γnm γds γtw = walWe cfg a X γw γk γhw γhw2 γnm γds γtw) :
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
    -- the `(2, 0)` probe's op records the unnamed WAL's ids (tornwin's (A1) option 1)
    iapply (wp_notCrashed_acc _ _ rfl)
    iintro Hnc
    imod walStoreF_unnOp a X (token γtw) γw γk γhw γhw2 γnm γds w i t ic hfr $$ [Hs Hg Hhp Hhp2 Hk Hnc]
      with ⟨Hnc, Hg, Hhp, Hhp2, Hk, %hop⟩
    · iframe Hs Hg Hhp Hhp2 Hk Hnc
    imodintro
    iframe Hnc
    wp_apply (walFreshUnsaved hUn a X γw γk γhw γhw2 γnm γds γtw w (i, [t], true, ic) cfg.Logger' (srvWalDirOf cfg.DataDir')
        hfr rfl (by simp) hne) $$ [Hak Hg Hhp Hhp2 Hk] as %b %err ⟨Hak, Hg, Hhp, Hhp2, Hk, %hbt, #Hu1⟩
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
      · have hbf : b = false := by
          cases b with
          | false => rfl
          | true => exact absurd ⟨rfl, he⟩ hb
        ileft
        isplitr
        · ipureintro; exact ⟨hbf, he⟩
        icases Hu1 with (%hu | #Ht)
        · exfalso
          rcases hic1.resolve_left hic1' with ⟨md, rfl⟩ | rfl
          · exact hu hbf he (Or.inl ⟨md, rfl⟩)
          · rcases hw with rfl | ⟨md, rfl⟩
            · exact hu hbf he (Or.inr ⟨rfl, rfl, rfl⟩)
            · exact hu hbf he (Or.inl ⟨md, rfl⟩)
        iunfold walWh
        iframe Hak Hs Hai
        isplitr
        · ipureintro; exact ⟨hne, had', hdd'⟩
        iexists w, i, ic, t
        isplitr
        · ipureintro
          refine ⟨⟨hic1', ?_⟩, hfr⟩
          rcases hic1.resolve_left hic1' with ⟨md, hm⟩ | hic2
          · exact Or.inl ⟨md, hm⟩
          · rcases hw with h0 | ⟨md, hm⟩
            · exact Or.inr ⟨h0, hic2, hop hic2⟩
            · exact Or.inl ⟨md, hm⟩
        iunfold walTWt
        iframe Hg Hhp Hhp2 Hk Ht
      · iright
        isplitr
        · ipureintro; exact he
        iunfold walWe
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
        (srvWalDirOf cfg.DataDir') hfr rfl (by simp) hne) $$ [Hak Hg Hhp Hhp2 Hk] as %b %err ⟨Hak, Hg, Hhp, Hhp2, Hk, %hbt, -⟩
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

/-! ### The Torn steps (`walTornF.law`; H7-discard2 task 3, 2026-12-09)

WT-1's `haveWAL` path at `walWh`: the backend step's WAL fact (`walWh_vse`, over `tornLawF`), the directory probe
(`walHaveDirW`) and `bootstrapWALFromSnapshot` not returning (`walHaveTornW`, `wp_tornLentG` over the store's lent
rows, `WalFreshTorn.lean`); `walTornF_holds` joins them with the data side's laws. -/

variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [raftpb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]

/-- **`ValidSnapshotEntries` on the WAL side after `(false, nil)`** (the WAL fact the data side's backend step takes,
`walTornF.law`'s first conjunct): `tornLawF.law` at the store's lent rows (`walStoreLentF`), at the ids the content's
metadata encodes (`walTornIds`); `walWh` back. -/
theorem walWh_vse (hT : wal.ValidSnapshotEntries.tornLawF.law (GF := GF)) [go.BasicIntoValInj]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName) (lg : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walWh cfg a X γw γk γhw γhw2 γnm γds γtw }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(a.dir)))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); walWh cfg a X γw γk γhw γhw2 γnm γds γtw ∗
        (⌜err ≠ GoInterface.nil⌝ ∨
         ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
           ⌜snaps ≠ [] ∧ ∀ s ∈ snaps, s.1 = W64 0⌝) }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hlg, Hwh⟩ HΦ
  iunfold walWh at Hwh
  icases Hwh with ⟨%hp, Hak, #Hs, #Hai, %w, %i, %ic, %t, %hah, Hw, #Ht⟩
  obtain ⟨hne, had, hdd⟩ := hp
  obtain ⟨harm, hfr⟩ := hah
  iapply (wp_notCrashed_acc _ _ rfl)
  iintro Hnc
  imod walTornIds a X γw γk γhw γhw2 γnm γds γtw w i t ic .handle harm hfr $$ [Hw Hnc] with ⟨Hnc, Hw, %hids, #Hpo⟩
  · iframe Hs Ht Hw Hnc
  -- (#92 D22 part 3, item 6, A1 step 5) the store's start fact read as a lone history (`walPreOk_lone`)
  imod Perennial.EtcdGrove.Robust.walPreOk_lone a ⊤ (fun _ _ => CoPset.mem_full) $$ [Hai Hnc Hpo] with ⟨Hnc, #Hpl⟩
  · iframe Hai Hnc Hpo
  imodintro
  iframe Hnc
  obtain ⟨id, cid, hids⟩ := hids
  icases walAreaFreshAK_split a _ $$ Hak with ⟨Hfh, Hheld, Hakb⟩
  icases walAreaHeld_facts a 1 $$ Hheld with ⟨Hheld, %hfa⟩
  obtain ⟨hia, hca, hP⟩ := hfa
  ihave #Hlent := walStoreLentF a X γw γk γhw γhw2 γnm γds γtw w i t ic hfr $$ Hs Ht
  iunfold walPreLone at Hpl
  icases Hpl with ⟨%H0, #Hp0, %hH0⟩
  wp_apply (hT walStoreN (walTWt γw γk γhw γhw2 w i t ic) (walTRows a γnm γds w i t ic) walTRowsP .handle lg a i id cid
      EtcdGrove.walFresh 1 cfg.DataDir' H0 had hia hca hP walStoreN_sub_walAuMask
      (walRowUnl_mono (walTRows a γnm γds w i t ic) a i _ _ .handle (fun d h => ⟨h.1, h.2.1⟩)
        (walTRows_unl a γnm γds w i t ic .handle id cid harm hids)) hH0)
    $$ [Hfh Hw Hheld] as %sl %err ⟨Hheld, Hfh, Hw, Hres⟩
  · iframe; iframe #
  iapply HΦ
  isplitr [Hres]
  · ihave Hak := Hakb $$ Hfh Hheld
    iunfold walWh
    iframe Hak Hs Hai
    isplitr
    · ipureintro; exact ⟨hne, had, hdd⟩
    iexists w, i, ic, t
    isplitr
    · ipureintro; exact ⟨harm, hfr⟩
    iframe Hw Ht
  iexact Hres

/-- **`fileutil.IsDirWriteable(cfg.WALDir())` on the WAL side after `(false, nil)`** (`walTornF.law`'s second
conjunct's WAL part, any frame `F`): the probe's pin over the store's update at the torn probe (`walTornAU`,
`walDirWritableAU`); `walWh` back. -/
theorem walHaveDirW
    (hW : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.spec (GF := GF) (hG := hG))
    [go.BasicIntoValInj] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName) (F : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
        walWh cfg a X γw γk γhw γhw2 γnm γds γtw ∗ F }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #cfg.DedicatedWALDir'))
    {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ walWh cfg a X γw γk γhw γhw2 γnm γds γtw ∗ F }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, Hwh, HF⟩ HΦ
  iunfold walWh at Hwh
  icases Hwh with ⟨%hp, Hak, #Hs, #Hai, %w, %i, %ic, %t, %hah, Hw, #Ht⟩
  obtain ⟨hne, had, hdd⟩ := hp
  obtain ⟨harm, hfr⟩ := hah
  icases walAreaFreshAK_split a _ $$ Hak with ⟨Hfh, Hheld, Hakb⟩
  ihave Hau := walTornAU a X γw γk γhw γhw2 γnm γds γtw w i t ic .handle harm hfr $$ Hs Ht Hw
  have hdir : cfg.DedicatedWALDir' = a.dir := by rw [hdd, had]
  rw [hdir]
  wp_apply (walDirWritableAU hW a i 1 (walTWt γw γk γhw γhw2 w i t ic .handle)) $$ [Hau Hfh Hheld]
    as %err ⟨#He, Hw, Hfh, Hheld⟩
  · iframe Hau Hfh Hheld
  iapply HΦ
  iframe He HF
  ihave Hak := Hakb $$ Hfh Hheld
  iunfold walWh
  iframe Hak Hs Hai
  isplitr
  · ipureintro; exact ⟨hne, had, hdd⟩
  iexists w, i, ic, t
  isplitr
  · ipureintro; exact ⟨harm, hfr⟩
  iframe Hw Ht

open go_etcd_io.etcd.server.v3.etcdserver.cindex in
/-- **On the WAL side after `(false, nil)` `bootstrapWALFromSnapshot` does not return** (`walTornF.law`'s third
conjunct, given the backend part `walTornBk`): `wp_tornLentG` at the store's lent rows (`walStoreLentF`), the torn
record giving `htorn`, the files' lens facts at the empty history (`walTRows_unl`, `walTRows_drop`). -/
theorem walHaveTornW
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hGT : raftpb.SnapshotMetadata.GetTerm.specCC (GF := GF) (hG := hG))
    (hOpen : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj], go_etcd_io.etcd.server.v3.storage.wal.Open.spec (GF := GF) walSrvMr)
    (hReadAll : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.ReadAll.spec (GF := GF) walSrvP walSrvMr)
    (hClose : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj] (Sio : Fs.IoSet) [Fs.FsStepSat (Fs.NoIoErr Sio)],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.Close.spec (GF := GF) (Sio := Sio) walSrvP walSrvMr)
    (hRepair : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj], wal.Repair.spec (GF := GF) walSrvMr)
    (hRepairH : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj], wal.Repair.specHeld (GF := GF))
    (hDrop : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.RecordSnapshotDrop.spec (GF := GF) walSrvP walSrvMr)
    (hUnm : unmarshalWALMetadata.spec (GF := GF) (hG := hG))
    [inj : go.BasicIntoValInj] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName) (bp : Loc)
    (hU : cfg.UnsafeNoFsync' = false) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        walWh cfg a X γw γk γhw γhw2 γnm γds γtw ∗ walTornBk cfg bp }}
      (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bp))
    {{ (bw : Loc) (err : GoInterface), RET (PairV #bw #err); False }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hlg, Hwh, Hbk⟩ HΦ
  iunfold walWh at Hwh
  icases Hwh with ⟨%hp, Hak, #Hs, #Hai, %w, %i, %ic, %t, %hah, Hw, #Ht⟩
  obtain ⟨hne, had, hdd⟩ := hp
  obtain ⟨harm, hfr⟩ := hah
  iapply (wp_notCrashed_acc _ _ rfl)
  iintro Hnc
  imod walTornIds a X γw γk γhw γhw2 γnm γds γtw w i t ic .handle harm hfr $$ [Hw Hnc] with ⟨Hnc, Hw, %hids, -⟩
  · iframe Hs Ht Hw Hnc
  imodintro
  iframe Hnc
  obtain ⟨id, cid, hids⟩ := hids
  icases walAreaFreshAK_split a _ $$ Hak with ⟨Hfh, Hheld, -⟩
  icases walAreaHeld_facts a 1 $$ Hheld with ⟨Hheld, %hfa⟩
  obtain ⟨hia, hca, hP⟩ := hfa
  ihave #Hlent := walStoreLentF a X γw γk γhw γhw2 γnm γds γtw w i t ic hfr $$ Hs Ht
  iunfold walTornBk at Hbk
  icases Hbk with ⟨%bdq, %bb, %sdq, %so, Hbp, Hsnap⟩
  have hD : a.dir = cfg.DedicatedWALDir' := by rw [had, hdd]
  have hN : a.dir ≠ [] := by
    obtain ⟨-, hd⟩ := hia
    intro h
    rw [hd] at h
    first
      | simp at h
      | (have := congrArg List.length h; simp at this)
  wp_apply (EtcdGrove.bootstrapWALFromSnapshot.wp_tornLentG hWALDir hFatal hInfo hErr hGI hGT hOpen hReadAll hClose
      hRepair hRepairH hDrop hUnm
      walStoreN (walTWt γw γk γhw γhw2 w i t ic) (walTRows a γnm γds w i t ic) walTRowsP
      iprop(srvFilesLent walStoreN (walTWt γw γk γhw γhw2 w i t ic) (walTRows a γnm γds w i t ic) walTRowsP ∗
        WalFs.walTornI (W := a.W) a.dir i)
      a id cid i EtcdGrove.walFresh [] .handle .handle
      (by iintro ⟨#H, -⟩; iexact H)
      (walTRows_unl a γnm γds w i t ic .handle id cid harm hids)
      (Std.IsPreorder.le_refl _)
      (walTRows_drop a γnm γds w i t ic .handle harm)
      (by iintro H; iexact H)
      (by iintro ⟨-, #H⟩; iexact H)
      cfg bp bdq bb sdq so 1 walStoreN_sub_walAuMask hU hD hN hia hca hP)
    $$ [Hbp Hsnap Hfh Hw Hheld] as %bw %err Hf
  · iframe; iframe #
    try (iintro !>; iright; iexact Ht)
  iexfalso
  iexact Hf

/-- **The data side's part of the Torn steps** (OPEN law: a hypothesis, never an axiom; the data side's, the dataRemoveF
successor's; H7-discard2 task 3, ledger "H7-discard2 task 3"; SCAFFOLD's open-law table): (i) the data frame after
`bootstrapBackend` (`Fxh`) is the one after the directory probe (`Fxh2`), the probe touching no data; (ii) after the
probe it holds `wp_tornLentG`'s backend part at the record (`walTornBk`): the backend record `bootstrapBackend`
returned, its metadata backend at the first start's empty contents, the consistent index. -/
abbrev walTornDataBridge.law (S : BtFData GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName)
    (d : DataAbs) (bkl : Loc), dc.dd = cfg.DataDir' →
    (S.Fxh cfg dc cl g γt d bkl ⊢ S.Fxh2 cfg dc cl g γt d bkl) ∧ (S.Fxh2 cfg dc cl g γt d bkl ⊢ walTornBk cfg bkl)

/-- **`walTornF.law`** at a WAL side whose `Wh`, `Wh1`, `Wh2` are `walWh`: the backend step from the data side
(`hHB`, over `walWh_vse`), the directory probe (`walHaveDirW`) and `bootstrapWALFromSnapshot` (`walHaveTornW`) with
the data side's `walTornDataBridge.law`. -/
theorem walTornF_holds
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hGT : raftpb.SnapshotMetadata.GetTerm.specCC (GF := GF) (hG := hG))
    (hOpen : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj], go_etcd_io.etcd.server.v3.storage.wal.Open.spec (GF := GF) walSrvMr)
    (hReadAll : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.ReadAll.spec (GF := GF) walSrvP walSrvMr)
    (hClose : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj] (Sio : Fs.IoSet) [Fs.FsStepSat (Fs.NoIoErr Sio)],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.Close.spec (GF := GF) (Sio := Sio) walSrvP walSrvMr)
    (hRepair : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj], wal.Repair.spec (GF := GF) walSrvMr)
    (hRepairH : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj], wal.Repair.specHeld (GF := GF))
    (hDrop : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.RecordSnapshotDrop.spec (GF := GF) walSrvP walSrvMr)
    (hUnm : unmarshalWALMetadata.spec (GF := GF) (hG := hG))
    (hW : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.spec (GF := GF) (hG := hG))
    [inj : go.BasicIntoValInj] (S : BtFData GF) (T : BtFWal GF)
    (hWh : ∀ cfg a X γw γk γhw γhw2 γnm γds γtw, T.Wh cfg a X γw γk γhw γhw2 γnm γds γtw = walWh cfg a X γw γk γhw γhw2 γnm γds γtw)
    (hWh1 : ∀ cfg a X γw γk γhw γhw2 γnm γds γtw bkl, T.Wh1 cfg a X γw γk γhw γhw2 γnm γds γtw bkl = walWh cfg a X γw γk γhw γhw2 γnm γds γtw)
    (hWh2 : ∀ cfg a X γw γk γhw γhw2 γnm γds γtw bkl, T.Wh2 cfg a X γw γk γhw γhw2 γnm γds γtw bkl = walWh cfg a X γw γk γhw γhw2 γnm γds γtw)
    (hHB : ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
      [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName) (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName)
      (d : DataAbs),
      a.dir = srvWalDirOf cfg.DataDir' → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' → dc.dd = cfg.DataDir' →
      cfg.UnsafeNoFsync' = false →
      bootFirstG.haveBackend.law cfg iprop(T.Wh cfg a X γw γk γhw γhw2 γnm γds γtw ∗ S.Fx0 cfg dc cl g γt d)
        (fun bkl => iprop(T.Wh1 cfg a X γw γk γhw γhw2 γnm γds γtw bkl ∗ S.Fxh cfg dc cl g γt d bkl)))
    (hBr : walTornDataBridge.law S) :
    walTornF.law S T := by
  intro cfg a X _ γw γk γhw γhw2 γnm γds γtw dc cl g γt d had hdd hdc hU
  refine ⟨hHB cfg a X γw γk γhw γhw2 γnm γds γtw dc cl g γt d had hdd hdc hU, ?_, ?_⟩
  · intro bkl
    simp only [hWh1, hWh2]
    iintro %Φ ⟨#Hpkg, Hw, HF⟩ HΦ
    ihave HF := (hBr cfg dc cl g γt d bkl hdc).1 $$ HF
    wp_apply (walHaveDirW hW cfg a X γw γk γhw γhw2 γnm γds γtw (S.Fxh2 cfg dc cl g γt d bkl)) $$ [Hw HF]
      as %err ⟨#He, Hw, HF⟩
    · iframe Hw HF
    iapply HΦ
    iframe He Hw HF
  · intro bkl
    simp only [hWh2]
    iintro %Φ ⟨#Hpkg, #Hlg, Hw, HF⟩ HΦ
    ihave HF := (hBr cfg dc cl g γt d bkl hdc).2 $$ HF
    wp_apply (walHaveTornW hWALDir hFatal hInfo hErr hGI hGT hOpen hReadAll hClose hRepair hRepairH hDrop hUnm
        cfg a X γw γk γhw γhw2 γnm γds γtw bkl hU) $$ [Hw HF] as %bw %err Hf
    · iframe Hw HF
      iexact Hlg
    iexfalso
    iexact Hf


end exist

end Robust
end etcd_dist
end EtcdGrove
end Perennial
