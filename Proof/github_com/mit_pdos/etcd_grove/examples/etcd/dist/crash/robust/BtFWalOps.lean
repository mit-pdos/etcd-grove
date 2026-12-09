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
    (γw γk γhw γtw : GName) : IProp GF :=
  iprop(⌜@Fs.FsNoErr a.ext ∧ a.dir = srvWalDirOf cfg.DataDir' ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
    walAreaFreshAK a (srvWalDirOf cfg.DataDir') ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗
    walAreaInv a ∗ ∃ w : WalAbs, walExistOut γw γk γhw w true)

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
    (hT : ∀ cfg a X γw γk γhw γtw, T.Wt cfg a X γw γk γhw γtw = walWt cfg a X γw γk γhw γtw) :
    walExistF.law T := by
  intro cfg a X _ γw γk γhw γtw w had hdd hgap hne
  rw [hdd]
  iintro %Φ ⟨#Hpkg, Hak, Hw, #Hs, #Hai⟩ HΦ
  ihave Hak := compLeftAK_fresh a cfg.DataDir' $$ Hak
  have hfe : @Fs.FsNoErrAt a.ext (srvWalDirOf cfg.DataDir') := by
    have hf := a.fits
    rw [had] at hf
    exact ⟨@Fs.FsNoErr.on a.ext _ hne, ⟨by have := hf.1; omega, hf.2⟩⟩
  wp_apply (walFreshExist hEx a X γw γk γhw γtw w (srvWalDirOf cfg.DataDir') hfe) $$ [Hak Hw]
    as %b ⟨Hak, Hout⟩
  · iframe Hak Hw Hs Hai
  iapply HΦ
  iunfold walExistOut at Hout
  icases Hout with ⟨%hw, %i, %ic, (⟨%hb, Hr⟩ | ⟨%hb, Hr⟩)⟩
  · ileft
    isplitr
    · ipureintro; exact hb
    isplitl [Hak]
    · iunfold bootFs.walPartK
      iframe Hak
      ipureintro; exact ⟨hdd, hgap⟩
    iexists w, i, ic
    iframe Hr
    ipureintro; exact hw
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

/-- **The WAL side after `Unsaved`'s `(true, nil)`, unpinned** (the first `BtFWal.Wu`, kept for `walUnsavedLensF.law`
over `walRWF`, H7-discard2 2026-12-09; superseded by `walWu` for `Discard`): as `walWt`, with code's witness unpinned
(`walStoreF_unpinV`) at a fresh phase that is not pending. Unpinning loses the incarnation `Discard` names. -/
def walWuU (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    (γw γk γhw γtw : GName) : IProp GF :=
  iprop(⌜@Fs.FsNoErr a.ext ∧ a.dir = srvWalDirOf cfg.DataDir' ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
    walAreaFreshAK a (srvWalDirOf cfg.DataDir') ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗
    walAreaInv a ∗ ∃ w : WalAbs, ⌜w = .none ∨ ∃ md, w = .made md [] 0⌝ ∗ walRWF γw γk γhw w none)

/-- **The WAL side after `Unsaved`'s `(false, nil)` or error** (`BtFWal.Wh`, `BtFWal.We`): as `walWt`, code's witness
probed at an `ic` with `ic.1 ≠ 1` (only area D's: every other phase answers `(true, nil)`). -/
def walWh (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    (γw γk γhw γtw : GName) : IProp GF :=
  iprop(⌜@Fs.FsNoErr a.ext ∧ a.dir = srvWalDirOf cfg.DataDir' ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
    walAreaFreshAK a (srvWalDirOf cfg.DataDir') ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗
    walAreaInv a ∗ ∃ (w : WalAbs) (i : Nat) (ic : w64 × w64),
      ⌜(w = .none ∨ ∃ md, w = .made md [] 0) ∧ ic.1 ≠ W64 1⌝ ∗ walRWP γw γk γhw w i true ic)

/-- **`walUnsavedF.law`** at a WAL side whose `Wt`, `Wu`, `Wh`, `We` are `walWt`, `walWuU`, `walWh`, `walWh`, from
`wal.Unsaved.spec` (through `walFreshUnsaved`; the unpinning at the return, `wp_ncfupd_post`). -/
theorem walUnsavedF_holdsU
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (T : BtFWal GF)
    (hWt : ∀ cfg a X γw γk γhw γtw, T.Wt cfg a X γw γk γhw γtw = walWt cfg a X γw γk γhw γtw)
    (hWu : ∀ cfg a X γw γk γhw γtw, T.Wu cfg a X γw γk γhw γtw = walWuU cfg a X γw γk γhw γtw)
    (hWh : ∀ cfg a X γw γk γhw γtw, T.Wh cfg a X γw γk γhw γtw = walWh cfg a X γw γk γhw γtw)
    (hWe : ∀ cfg a X γw γk γhw γtw, T.We cfg a X γw γk γhw γtw = walWh cfg a X γw γk γhw γtw) :
    walUnsavedF.law T := by
  intro cfg a X _ γw γk γhw γtw had hdd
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
  icases Hr with (⟨-, Hr⟩ | ⟨%hic, Hr⟩)
  · -- probed
    iunfold walRWP at Hr
    icases Hr with ⟨Hg, Hhp, %hfr, %t, Hk⟩
    iapply (wp_ncfupd_post _ _ rfl)
    wp_apply (walFreshUnsaved hUn a X γw γk γhw γtw w (i, [t], true, ic) cfg.Logger' (srvWalDirOf cfg.DataDir')
        hfr rfl (by simp) hne) $$ [Hak Hg Hhp Hk] as %b %err ⟨Hak, Hg, Hhp, Hk, %hbt⟩
    · iframe Hak Hg Hhp Hk Hs Hlg
    unfold ncfupd
    iintro Hnc
    by_cases hb : b = true ∧ err = GoInterface.nil
    · imod walStoreF_unpinV a X (token γtw) γw γk γhw w (i, [t], true, ic) ⊤ (fun _ _ => CoPset.mem_full) hfr
        (by simp) (fun h => by simp at h) $$ [Hs Hg Hhp Hk Hnc] with ⟨Hnc, Hw⟩
      · iframe Hs Hg Hhp Hk Hnc
      imodintro
      iframe Hnc
      iapply HΦ
      ileft
      isplitr
      · ipureintro; exact hb
      iunfold walWuU
      iframe Hak Hs Hai
      isplitr
      · ipureintro; exact ⟨hne, had', hdd'⟩
      iexists w
      iframe Hw
      ipureintro; exact hw
    · imodintro
      iframe Hnc
      iapply HΦ
      iright
      have hic1 : ic.1 ≠ W64 1 := fun h => hb (hbt h)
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
        · ipureintro; exact ⟨hw, hic1⟩
        iunfold walRWP
        iframe Hg Hhp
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
        · ipureintro; exact ⟨hw, hic1⟩
        iunfold walRWP
        iframe Hg Hhp
        isplitr
        · ipureintro; exact hfr
        iexists t
        iexact Hk
  · -- pinned on a WAL: `(true, nil)`
    subst hic
    iunfold walRWF at Hr
    icases Hr with ⟨Hg, Hhp, %hfr, Hk⟩
    iapply (wp_ncfupd_post _ _ rfl)
    wp_apply (walFreshUnsaved hUn a X γw γk γhw γtw w (i, [], true, (W64 1, W64 0)) cfg.Logger'
        (srvWalDirOf cfg.DataDir') hfr rfl (by simp) hne) $$ [Hak Hg Hhp Hk] as %b %err ⟨Hak, Hg, Hhp, Hk, %hbt⟩
    · iframe Hak Hg Hhp Hk Hs Hlg
    unfold ncfupd
    iintro Hnc
    have hb : b = true ∧ err = GoInterface.nil := hbt rfl
    imod walStoreF_unpinV a X (token γtw) γw γk γhw w (i, [], true, (W64 1, W64 0)) ⊤ (fun _ _ => CoPset.mem_full)
      hfr (by simp) (fun _ _ h => absurd h (by decide)) $$ [Hs Hg Hhp Hk Hnc] with ⟨Hnc, Hw⟩
    · iframe Hs Hg Hhp Hk Hnc
    imodintro
    iframe Hnc
    iapply HΦ
    ileft
    isplitr
    · ipureintro; exact hb
    iunfold walWuU
    iframe Hak Hs Hai
    isplitr
    · ipureintro; exact ⟨hne, had', hdd'⟩
    iexists w
    iframe Hw
    ipureintro; exact hw

/-- **`walUnsavedLensF.law`** at a WAL side whose `Wu` is `walWuU`: code's unpinned witness, lent and returned. -/
theorem walUnsavedLensF_holdsU (T : BtFWal GF)
    (hWu : ∀ cfg a X γw γk γhw γtw, T.Wu cfg a X γw γk γhw γtw = walWuU cfg a X γw γk γhw γtw) :
    walUnsavedLensF.law T := by
  intro cfg a X _ γw γk γhw γtw had hdd
  rw [hWu]
  iunfold walWuU
  iintro ⟨%hp, Hak, #Hs, #Hai, %w, %hw, Hw⟩
  iexists w, none
  iframe Hw
  isplitr
  · ipureintro
    rcases hw with rfl | ⟨md, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨md, rfl⟩
  iintro Hw
  iframe Hak Hs Hai
  isplitr
  · ipureintro; exact hp
  iexists w
  iframe Hw
  ipureintro; exact hw

/-- **The WAL side after `Unsaved`'s `(true, nil)`** (`BtFWal.Wu`; H7-discard2 2026-12-09, for `Discard`): as `walWt`,
with code's witness as `Unsaved` found it, not unpinned, so that `Discard` names the incarnation `i` the store's
content holds: probed (`walRWP … w i true ic`, at `ic.1 = 1` a named clean WAL, else area D's `.made` files), or the
checked pin at `(1, 0)` (a WAL `Exist` answered `true` on); a fresh phase with nothing saved. -/
def walWu (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    (γw γk γhw γtw : GName) : IProp GF :=
  iprop(⌜@Fs.FsNoErr a.ext ∧ a.dir = srvWalDirOf cfg.DataDir' ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
    walAreaFreshAK a (srvWalDirOf cfg.DataDir') ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗
    walAreaInv a ∗ ∃ (w : WalAbs) (i : Nat) (ic : w64 × w64),
      ⌜(w = .none ∨ ∃ md, w = .made md [] 0) ∧ (ic.1 = W64 1 ∨ ∃ md, w = .made md [] 0)⌝ ∗
      (walRWP γw γk γhw w i true ic ∨ (⌜ic = (W64 1, W64 0)⌝ ∗ walRWF γw γk γhw w (some (i, true, ic)))))

/-- **The WAL side's lens on `Wu`, over code's half of `γw`** (pending MR11; proving-2 owns the official text;
H7-discard2 2026-12-09): after `wal.Unsaved`'s `true`, code's half of the abstract state at a phase that is not
pending (`none`, or `unsaved`), lent out and returned; nothing changes custody. Unlike `walUnsavedLensF.law` it does
not ask for code's witness at `walRWF` (which `walWu`, keeping the incarnation for `Discard`, does not hold on its
probed arm). -/
abbrev walUnsavedLensF'.law (T : BtFWal GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    [∀ w, Timeless (X w)] (γw γk γhw γtw : GName),
    a.dir = srvWalDirOf cfg.DataDir' → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
    T.Wu cfg a X γw γk γhw γtw ⊢
      ∃ w : WalAbs, ghostVar γw (1 : Qp).half w ∗
        ⌜w.fresh? = some .none ∨ ∃ md, w.fresh? = some (.unsaved md)⌝ ∗
        (ghostVar γw (1 : Qp).half w -∗ T.Wu cfg a X γw γk γhw γtw)

/-- **`walUnsavedF.law`** at a WAL side whose `Wt`, `Wu`, `Wh`, `We` are `walWt`, `walWu`, `walWh`, `walWh`, from
`wal.Unsaved.spec` (through `walFreshUnsaved`): code's witness kept as it was. -/
theorem walUnsavedF_holds
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (T : BtFWal GF)
    (hWt : ∀ cfg a X γw γk γhw γtw, T.Wt cfg a X γw γk γhw γtw = walWt cfg a X γw γk γhw γtw)
    (hWu : ∀ cfg a X γw γk γhw γtw, T.Wu cfg a X γw γk γhw γtw = walWu cfg a X γw γk γhw γtw)
    (hWh : ∀ cfg a X γw γk γhw γtw, T.Wh cfg a X γw γk γhw γtw = walWh cfg a X γw γk γhw γtw)
    (hWe : ∀ cfg a X γw γk γhw γtw, T.We cfg a X γw γk γhw γtw = walWh cfg a X γw γk γhw γtw) :
    walUnsavedF.law T := by
  intro cfg a X _ γw γk γhw γtw had hdd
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
  icases Hr with (⟨%hic1, Hr⟩ | ⟨%hic, Hr⟩)
  · -- probed
    iunfold walRWP at Hr
    icases Hr with ⟨Hg, Hhp, %hfr, %t, Hk⟩
    wp_apply (walFreshUnsaved hUn a X γw γk γhw γtw w (i, [t], true, ic) cfg.Logger' (srvWalDirOf cfg.DataDir')
        hfr rfl (by simp) hne) $$ [Hak Hg Hhp Hk] as %b %err ⟨Hak, Hg, Hhp, Hk, %hbt⟩
    · iframe Hak Hg Hhp Hk Hs Hlg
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
      iframe Hg Hhp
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
        iframe Hg Hhp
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
        iframe Hg Hhp
        isplitr
        · ipureintro; exact hfr
        iexists t
        iexact Hk
  · -- pinned on a WAL: `(true, nil)`
    subst hic
    iunfold walRWF at Hr
    icases Hr with ⟨Hg, Hhp, %hfr, Hk⟩
    wp_apply (walFreshUnsaved hUn a X γw γk γhw γtw w (i, [], true, (W64 1, W64 0)) cfg.Logger'
        (srvWalDirOf cfg.DataDir') hfr rfl (by simp) hne) $$ [Hak Hg Hhp Hk] as %b %err ⟨Hak, Hg, Hhp, Hk, %hbt⟩
    · iframe Hak Hg Hhp Hk Hs Hlg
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
    iframe Hg Hhp Hk
    ipureintro; exact hfr

/-- **`walUnsavedLensF'.law`** at a WAL side whose `Wu` is `walWu`: code's half of `γw`, from either arm, lent and
returned. -/
theorem walUnsavedLensF'_holds (T : BtFWal GF)
    (hWu : ∀ cfg a X γw γk γhw γtw, T.Wu cfg a X γw γk γhw γtw = walWu cfg a X γw γk γhw γtw) :
    walUnsavedLensF'.law T := by
  intro cfg a X _ γw γk γhw γtw had hdd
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

/-- **`hDis` with the frame back only on success** (fix (i), pending MR11: proving-2 owns the official text;
H7-discard2 2026-12-09): `walDiscardF.law` whose error arm gives `fmtErrorOk err` alone. When `RemoveAll` or the
fsync fails, `wal.Discard.spec` gives `AU₂`'s wand back unconsumed, and `Fd`, which only `AU₂`'s commit uses, is
inside it; `BtF` (`hDis'`) drops `Fd` on the error arm anyway. -/
abbrev walDiscardF'.law (T : BtFWal GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    [∀ w, Timeless (X w)] (γw γk γhw γtw : GName) (Fd : IProp GF),
    a.dir = srvWalDirOf cfg.DataDir' → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
    (∃ jd, (cfg.DataDir', jd) ∈ a.R ∧ cfg.DataDir' ≠ a.r) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
        T.Wu cfg a X γw γk γhw γtw ∗ Fd ∗ btfDiscUpd X Fd }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Discard)) (Val #cfg.Logger'))
        (Val #cfg.DedicatedWALDir'))
    {{ (err : GoInterface), RET #err;
        (⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨
        ⌜err = interface.nil⌝ ∗ Fd ∗ bootFs.walPartK cfg a ∗
          (∃ (i : Nat) (ic : w64 × w64), walRWF γw γk γhw .none (some (i, true, ic)))) }}

/-- **`Discard`'s two updates at a content that is not clean** (OPEN, a hypothesis, never an axiom; H7-discard2
2026-12-09, the coordinator's ruling (b); ledger "#92 H7-discard2: `walDiscardF'.law` and `walDiscDirtyF.law`"; to be
discharged by the store state for an unnamed torn WAL, ruling (a), a separate helper): at `walWu`'s probed arm at
`ic.1 ≠ 1` (a `.made` WAL: area D's torn files, or a clean one), code's witness, the frame `Fd` and the payload's
update give `wal.Discard.spec`'s `AU₁` at `i` (the store re-closed, at its commit, at a phase `Q₁ d` holds) and `AU₂`
from `Q₁ d` (the store opened there at `walDiskAtI dir (i+1) d'`, re-closed at `.none` checked at `i+2`), as
`walDiscAUs` gives at a clean content. -/
abbrev walDiscDirtyF.law : Prop :=
  ∀ (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γtw : GName) (Fd : IProp GF)
    (md : WalMeta) (i : Nat) (t : WalOp) (ic : w64 × w64), ic.1 ≠ W64 1 →
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗
      walAreaInv a ⊢
      ghostVar γw (1 : Qp).half (WalAbs.made md [] 0) ∗ walHdlP γhw ∗ ghostVar γk (1 : Qp).half.half (i, [t], true, ic) -∗
      Fd -∗ btfDiscUpd X Fd -∗
      ∃ Q₁ : WalDur → IProp GF,
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(osAUncX (L := hG.goose_localGS) (fun d : WalDur => WalFs.walDiskAtI a.dir i d)
          (fun d (_ : Unit) => iprop(WalFs.walDiskAtI a.dir (i + 1) { d with named := false } ∗
            □ (WalFs.walCleanI a.dir i -∗ WalFs.walCleanI a.dir (i + 1))))
          (fun d _ => Q₁ d) WalFs.walAuMask ∗
        (∀ d : WalDur, Q₁ d -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
          AU <{ ∃∃ d' : WalDur, WalFs.walDiskAtI a.dir (i + 1) d' }> @ WalFs.walAuMask, ∅
            <{ WalFs.walAbsentI a.dir (i + 2), COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
              (Fd ∗ walRWF γw γk γhw .none (some (i + 2, true, (W64 0, W64 0)))) }>)))

/-- **`walDiscardF'.law`** at a WAL side whose `Wu` is `walWu`: `wal.Discard.spec` (`walFreshDiscardG`), its updates
from the store (`walDiscAUs`) at the clean contents (`ic.1 = 1`, probed or checked), from `walDiscDirtyF.law` at the
rest. -/
theorem walDiscardF'_holds
    (hDis : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Discard.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (hD : walDiscDirtyF.law (GF := GF)) (T : BtFWal GF)
    (hWu : ∀ cfg a X γw γk γhw γtw, T.Wu cfg a X γw γk γhw γtw = walWu cfg a X γw γk γhw γtw) :
    walDiscardF'.law T := by
  intro cfg a X _ γw γk γhw γtw Fd had hdd hgap
  rw [hWu]
  iintro %Φ ⟨#Hpkg, #Hlg, Hwu, HFd, Hu⟩ HΦ
  iunfold walWu at Hwu
  icases Hwu with ⟨%hp, Hak, #Hs, #Hai, %w, %i, %ic, %hw, Hr⟩
  obtain ⟨hne, had', hdd'⟩ := hp
  obtain ⟨hw0, hw1⟩ := hw
  rw [hdd]
  -- code's witness gives the two updates, at the incarnation `i`
  ihave Haus : iprop(∃ Q₁ : WalDur → IProp GF,
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(osAUncX (L := hG.goose_localGS) (fun d : WalDur => WalFs.walDiskAtI a.dir i d)
        (fun d (_ : Unit) => iprop(WalFs.walDiskAtI a.dir (i + 1) { d with named := false } ∗
          □ (WalFs.walCleanI a.dir i -∗ WalFs.walCleanI a.dir (i + 1))))
        (fun d _ => Q₁ d) WalFs.walAuMask ∗
      (∀ d : WalDur, Q₁ d -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ d' : WalDur, WalFs.walDiskAtI a.dir (i + 1) d' }> @ WalFs.walAuMask, ∅
          <{ WalFs.walAbsentI a.dir (i + 2), COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
            (Fd ∗ walRWF γw γk γhw .none (some (i + 2, true, (W64 0, W64 0)))) }>)))) $$ [Hr HFd Hu]
  · icases Hr with (Hr | ⟨%hic, Hr⟩)
    · iunfold walRWP at Hr
      icases Hr with ⟨Hg, Hp, %hfr, %t, Hk⟩
      by_cases h1 : ic.1 = W64 1
      · iexists (fun _ => walRWF γw γk γhw w (some (i + 1, true, (W64 1, W64 0))))
        iapply walDiscAUs a X γw γk γhw γtw w (i, [t], true, ic) hfr (by simp) rfl h1 Fd hw0 $$ Hs [Hg Hp Hk] HFd Hu
        iframe Hg Hp Hk
      · obtain ⟨md, rfl⟩ := hw1.resolve_left h1
        iapply hD a X γw γk γhw γtw Fd md i t ic h1 $$ [] [Hg Hp Hk] HFd Hu
        · iframe Hs Hai
        · iframe Hg Hp Hk
    · subst hic
      iunfold walRWF at Hr
      icases Hr with ⟨Hg, Hp, %hfr, Hk⟩
      iexists (fun _ => walRWF γw γk γhw w (some (i + 1, true, (W64 1, W64 0))))
      iapply walDiscAUs a X γw γk γhw γtw w (i, [], true, (W64 1, W64 0)) hfr (by simp) rfl rfl Fd hw0
        $$ Hs [Hg Hp Hk] HFd Hu
      iframe Hg Hp Hk
  icases Haus with ⟨%Q₁, Hau1, Hau2⟩
  wp_apply (walFreshDiscardG hDis a γw γk γhw i Q₁ cfg.Logger' (srvWalDirOf cfg.DataDir') Fd hne)
    $$ [Hak Hau1 Hau2] as %err Hq
  · iframe Hak Hau1 Hau2 Hpkg Hlg
  iapply HΦ
  icases Hq with (⟨%he, #Hf⟩ | ⟨%he, Hak, HFd, Hr⟩)
  · ileft; iframe Hf; ipureintro; exact he
  · iright
    isplitr
    · ipureintro; exact he
    iframe HFd
    isplitl [Hak]
    · iunfold bootFs.walPartK; iframe Hak; ipureintro; exact ⟨hdd', hgap⟩
    iexists i + 2, (W64 0, W64 0)
    iexact Hr

end exist

end Robust
end etcd_dist
end EtcdGrove
end Perennial
