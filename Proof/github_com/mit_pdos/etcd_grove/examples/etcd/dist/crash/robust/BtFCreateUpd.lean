/- Lean-first (no Rocq counterpart).

**The payload's update at `wal.Create`'s rename** (#92 defect D3, proposal P3; etcd-grove-d4 hSC helper, 2026-12-10):
`Create`'s twin of `btfDiscUpd` (`BootFirstComp.lean`), its witness at the keep's real payload
`compWalLife γwf g.γbn g.γpn g.γwt` over the member invariant, and `walCreateUsF`'s variant over it.

Two differences from `wal.Discard`'s twin, both forced by the code:
* **An accessor, not one fancy update.** `Create`'s rename is served through `walCreateX`, an `osAUncX`
  (`wal.createUs`, `BootWalK.lean`), whose commit (`β x o ={∅, M}=∗ Q x o`, `osAUncXPre`) gets no `notCrashed`: the
  token is given out at the opening, with the disk's state. (`Discard`'s second AU, `walDiscAU2`, takes `notCrashed`
  back in its `COMM`; `Create`'s end update does too, but the rename does not.) Without `notCrashed` the member
  invariant's crashed arm (`crashed ∗ token γt`) cannot be refuted, so the member invariant is opened at the
  rename's *opening*, where `notCrashed` is at hand, and closed by the abort (unchanged) or the commit (at
  `.unsaved md`), the same pattern as the store's own invariant in `walStoreF_rename`. The accessor is persistent
  (`□`): `osAUncX`'s coiteration returns the client's resources at an abort, and the opening may run again.
* **No data-side frame.** At `.unsaved md`, `phaseOk` is `True` (`phaseOk_create`), `pendingCerts` is `emp`, and
  `phaseTie` is re-established from the arm itself: from `k = .none`, its third disjunct
  `⌜phaseOk C .none b⌝ ∗ KBn` is exactly the arm's `phaseOk C .none b` and `phaseTie .none b = KBn` (the unnamed
  window: `Create`'s rename done at wal.go:227, its parent's fsync at :269 not, the backend not yet committed;
  `NewServer` commits after `Create` returns); from gap 4's `k = .unsaved md0`, `phaseTie (.unsaved md0) b` does not
  depend on `md0`. `b` is not read, so nothing of the data store is borrowed (`btfDiscUpd`'s `Fd` was needed there
  for `b = .absent`, `phaseOk .none b`'s requirement).

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFDataDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The payload's update at `wal.Create`'s rename** (D3/P3, `btfDiscUpd`'s twin; see the file header for why an
accessor): at the mask the rename's store commit runs at (`walAuMask` less the store's `walStoreN`), from the checked
phase `w0` (`.none`, or gap 4's unnamed `.made md0 [] 0`) and `notCrashed` (given back), open to the mask less
`memberN`, and close either unchanged (the rename's abort) or at the renamed blank WAL `.made md [] 0` (its
commit). Persistent. -/
abbrev btfCreUpd (X : WalAbs → IProp GF) : IProp GF :=
  iprop(□ ∀ (w0 : WalAbs) (md : WalMeta), ⌜w0 = .none ∨ ∃ md0, w0 = .made md0 [] 0⌝ -∗
    notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ X w0 ={WalFs.walAuMask \ ↑walStoreN,
      (WalFs.walAuMask \ ↑walStoreN) \ ↑memberN}=∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      ((|={(WalFs.walAuMask \ ↑walStoreN) \ ↑memberN, WalFs.walAuMask \ ↑walStoreN}=> X w0) ∧
       (|={(WalFs.walAuMask \ ↑walStoreN) \ ↑memberN, WalFs.walAuMask \ ↑walStoreN}=> X (.made md [] 0))))

/-- **The data side's law for `Create`'s update** (`dataDiscardUpdF.law`'s twin): the member's fact gives the update.
Discharged by `dataCreateUpdF_holds` for any data side whose `Pm` is `memberInvX`. -/
abbrev dataCreateUpdF.law (S : BtFData GF) : Prop :=
  ∀ (X : WalAbs → IProp GF) (dc : DataN) (cl : DataCl GF) (g : DataG) (γnm γhw γds : GName),
    S.Pm X cl dc g γnm γhw γds ⊢ btfCreUpd X

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

local instance : Inhabited WalFresh := ⟨.none⟩
local instance : Inhabited DbFresh := ⟨.absent⟩

instance memberInvR_persistent (X : CompExports GF) (C : CoupleCtx) (KBn KBs : IProp GF) (γw γd γt γnm γhw γds : GName) :
    Persistent (memberInvR X C KBn KBs γw γd γt γnm γhw γds) := by
  unfold memberInvR; infer_instance

/-- **The unsaved WAL's tie at the rename** (pure in the phase): from `.none` (its tie `KBn` and the arm's
`phaseOk C .none b`, the third disjunct: the unnamed window) or an unsaved `md0` (the tie does not name the
metadata), the tie at `.unsaved md`. -/
theorem phaseTie_create (X : CompExports GF) (C : CoupleCtx) (KBn KBs : IProp GF) (γnm γhw : GName) (s : Bool)
    (k : WalFresh) (b : DbFresh) (md : WalMeta) (hk : k = .none ∨ ∃ md0, k = .unsaved md0) (hok : phaseOk C k b) :
    phaseTie X C KBn KBs γnm γhw s k b ⊢ phaseTie X C KBn KBs γnm γhw s (.unsaved md) b := by
  rcases hk with rfl | ⟨md0, rfl⟩
  · simp only [phaseTie]
    iintro H
    iright; iright
    iframe H
    ipureintro; exact hok
  · simp only [phaseTie]
    iintro H
    iexact H

/-- **`Create`'s payload update at the keep's real payload** (`dataDiscardUpd`'s twin, D3/P3), at any mask `E`
holding `memberN`: the WAL store's lifecycle half `compWalLife γwf g.γbn g.γpn g.γwt` at a checked phase `w0` (not
born), with `notCrashed` (to refute the member invariant's crashed arm), opens the member invariant
`memberInvR (compX Cm id dc g γrl) C KBn KBs γwf dc.γf γt γnm γhw γds`; its abort closes it as it was, its commit
moves both `walFresh` halves to `.unsaved md` (`walFresh_update`) and re-establishes the not-born arm there
(`phaseOk_create`, `phaseTie_create`, `pendingCerts` `emp`; `walRmSt`, `unborn` and the data half unchanged). The
generation's marks (`compUnbornK`, `compPendK`) do not move (no phase here is pending). -/
theorem dataCreateUpd (Cm : MemberCl) (id : w64) (dc : DataN) (g : DataG) (γrl : GName) (C : CoupleCtx)
    (KBn KBs : IProp GF) (γwf γt γnm γhw γds : GName) (E : CoPset) (hmE : ↑memberN ⊆ E) (w0 : WalAbs)
    (hw0 : w0 = .none ∨ ∃ md0, w0 = .made md0 [] 0) (md : WalMeta) :
    memberInvR (compX (GF := GF) Cm id dc g γrl) C KBn KBs γwf dc.γf γt γnm γhw γds ⊢
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ compWalLife γwf g.γbn g.γpn g.γwt w0 ={E, E \ ↑memberN}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      ((|={E \ ↑memberN, E}=> compWalLife γwf g.γbn g.γpn g.γwt w0) ∧
       (|={E \ ↑memberN, E}=> compWalLife γwf g.γbn g.γpn g.γwt (.made md [] 0))) := by
  unfold memberInvR compX compWalLife compWalLifeU
  dsimp only
  iintro #Hmi Hnc HX
  icases HX with (⟨%k, %hk, Hwf, Hun, Hpk⟩ | ⟨%md', %hb, -, -⟩)
  rotate_left
  · iexfalso; ipureintro
    rcases hw0 with rfl | ⟨_, rfl⟩ <;> simp [WalAbs.born] at hb
  have hk0 : k = .none ∨ ∃ md0, k = .unsaved md0 := by
    rcases hw0 with rfl | ⟨md0, rfl⟩
    · left; simp only [WalAbs.fresh?, Option.some.injEq] at hk; exact hk.symm
    · right; exact ⟨md0, by simp only [WalAbs.fresh?, Option.some.injEq] at hk; exact hk.symm⟩
  have hknp : ∀ md1, k ≠ .pending md1 := by
    rcases hk0 with rfl | ⟨_, rfl⟩ <;> intro _ h <;> cases h
  iinv Hmi with Hm Hcm
  icases Hm with (⟨%k', %b, %s, Hwm, Hdm, Hph, Hrs, Hti, Hpc, Hu⟩ | ⟨%md2, Hs, -⟩ | ⟨Hcr, -⟩)
  · imod Hwm
    imod Hph with %hph
    icases walFresh_agreeK γwf _ _ _ _ $$ Hwf Hwm with %hkk
    subst hkk
    imodintro
    isplitl [Hnc]
    · iexact Hnc
    isplit
    · -- the rename's abort: the member invariant and the store's half as they were
      imod Hcm $$ [Hwm Hdm Hrs Hti Hpc Hu] with -
      · inext
        ileft
        iexists k, b, s
        isplitl [Hwm]
        · iexact Hwm
        isplitl [Hdm]
        · iexact Hdm
        isplitr [Hrs Hti Hpc Hu]
        · ipureintro; exact hph
        isplitl [Hrs]
        · iexact Hrs
        isplitl [Hti]
        · iexact Hti
        isplitl [Hpc]
        · iexact Hpc
        · iexact Hu
      imodintro
      ileft
      iexists k
      isplitr
      · ipureintro; exact hk
      isplitl [Hwf]
      · iexact Hwf
      isplitl [Hun]
      · iexact Hun
      · iexact Hpk
    · -- the rename's commit: both halves at `.unsaved md`
      imod Perennial.EtcdGrove.Robust.walFresh_update γwf _ _ (.unsaved md) $$ [Hwf Hwm] with ⟨Hwf, Hwm⟩
      · isplitl [Hwf]
        · iexact Hwf
        · iexact Hwm
      imod Hcm $$ [Hwm Hdm Hrs Hti Hu] with -
      · inext
        ileft
        iexists WalFresh.unsaved md, b, s
        isplitl [Hwm]
        · iexact Hwm
        isplitl [Hdm]
        · iexact Hdm
        isplitr [Hrs Hti Hu]
        · ipureintro; exact phaseOk_create C md b
        isplitl [Hrs]
        · iexact Hrs
        isplitl [Hti]
        · iapply phaseTie_create _ C KBn KBs γnm γhw s k b md hk0 hph $$ Hti
        isplitr [Hu]
        · simp only [pendingCerts]; iempintro
        · iexact Hu
      imodintro
      ileft
      iexists WalFresh.unsaved md
      isplitr
      · ipureintro; rfl
      isplitl [Hwf]
      · iexact Hwf
      isplitl [Hun]
      · iapply compUnbornK_notPend _ k (.unsaved md) (by intro _ h; cases h) $$ Hun
      rw [← compPendK_notPend_eq g.γpn g.γwt k (.unsaved md) hknp (by intro _ h; cases h)]
      iexact Hpk
  · imod Hs
    iexfalso
    unfold Perennial.EtcdGrove.Robust.walFresh Perennial.EtcdGrove.Robust.walSaved
    icases dghostVar_agree γwf _ _ _ _ $$ Hwf Hs with %h
    cases h
  · imod Hcr
    iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

/-- **`btfCreUpd` from the member's fact** (`memberInvX`, the data side's `Pm`): `dataCreateUpd` at the rename's
mask (`memberN_sub_disc`). -/
theorem dataCreateUpdX (X : WalAbs → IProp GF) (cl : DataCl GF) (dc : DataN) (g : DataG) (γnm γhw γds : GName) :
    memberInvX X cl dc g γnm γhw γds ⊢ btfCreUpd X := by
  unfold memberInvX
  iintro ⟨%Cm, %id, %γwf, %γt, %γrl, %KBs, %hKB, %hX, #Hmi⟩
  subst hX
  imodintro
  iintro %w0 %md %hw0 Hnc HX
  iapply dataCreateUpd Cm id dc g γrl cl.C cl.KBnone KBs γwf γt γnm γhw γds _ memberN_sub_disc w0 hw0 md
    $$ Hmi Hnc HX

/-- **`dataCreateUpdF.law`** for any data side whose `Pm` is `memberInvX` (as `dataDiscardUpdF_holds`). -/
theorem dataCreateUpdF_holds (S : BtFData GF)
    (hPm : ∀ X C dc g γnm γhw γds, S.Pm X C dc g γnm γhw γds = memberInvX X C dc g γnm γhw γds) :
    dataCreateUpdF.law S := by
  intro X dc cl g γnm γhw γds
  rw [hPm]
  exact dataCreateUpdX X cl dc g γnm γhw γds

/-- **`walStoreF_rename` over `btfCreUpd`** (D3/P3): the store's fresh arm serves `Create`'s rename with the payload
moved by the accessor in place of a basic update. The accessor runs at the opening, after the store's invariant is
opened (mask `walAuMask \ walStoreN`), with the `notCrashed` the opening is given, before it is handed out with the
disk's state; the abort and the commit close it before the store's invariant. -/
theorem walStoreF_renameC (a : WalA GF) (Q : WalAbs → IProp GF) [hQt : ∀ w, Timeless (Q w)] (tok : IProp GF)
    [Timeless tok] (γw γk γhw γhw2 γnm γds : GName) {w0 : WalAbs} (hw0 : w0 = .none ∨ ∃ md0, w0 = .made md0 [] 0)
    (i : Nat) (ic : w64 × w64) (id cid : w64) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    (⊢ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ Q w)) tok -∗
      walRWF γw γk γhw γhw2 w0 (some (i, true, ic)) -∗
      btfCreUpd Q -∗
      walCreateX a.dir (walMetaEnc id cid) wal.ExistFalseOk
        (fun i' => walRWF γw γk γhw γhw2 (.made (walMetaEnc id cid) [] 0) (some (i', false, (id, cid)))))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hinv Hw #Hu
  unfold walCreateX
  iapply Fs.osAUncX_coiter (L := hG.goose_localGS) _ _ _
    iprop(walRWF γw γk γhw γhw2 w0 (some (i, true, ic)))
    WalFs.walAuMask $$ [] Hw
  iintro !> Hw
  unfold Fs.osAUncXPre
  iintro Hnc
  unfold walStore
  imod inv_acc walStoreN_sub_walAuMask $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w, Hw', Hrep, HQ⟩ | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases (walRWF_some γw γk γhw γhw2 w0 i true ic).1 $$ Hw with ⟨Hg, Hp, Hp2, %hfr, Hk⟩
  icases ghostVar_agree γw _ _ _ _ $$ Hg Hw' with %hw
  subst hw
  obtain ⟨k0, hk0⟩ := hfr
  iunfold walRepR at Hrep
  icases Hrep with (⟨%iw, %Hs, %dr, %ic', -, HK, -, -⟩ | ⟨%h, HS, -, -⟩ | ⟨Hf, Hq2f⟩)
  · iexfalso; iapply walClosedK_fresh a iw Hs dr ic' w0 k0 hk0 $$ HK
  · iexfalso; iapply walHdlCur_P $$ [Hp HS]; iframe Hp HS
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
  -- the payload's accessor, with the opening's `notCrashed`
  imod Hu $$ %w0 %(walMetaEnc id cid) %hw0 Hnc HQ with ⟨Hnc, HQab⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hmc
  iexists (i, o)
  iframe Hnc
  isplitl [Hd]
  · isplitl [Hd]
    · iexact Hd
    · ipureintro; exact ho.2.1
  isplit
  · -- abort: everything as it was
    iintro ⟨Hd, -⟩
    imod Hmc with -
    icases HQab with ⟨HQab, -⟩
    imod HQab with HQ
    imod Hclose $$ [Hw' HQ Hp' Hq2f Ht Hk2 Hk4 Hd Hcl Hm] with -
    · inext; ileft; iexists w0
      simp only []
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
      iexists i, true, ic
      iframe Hk2 Hk4 Hm
      iapply (walFreshPin_true a i ic w0).2
      iexists o
      isplitl [Hd]
      · iexact Hd
      isplitr
      · ipureintro; exact ho
      iexact Hcl
    imodintro
    iapply (walRWF_some γw γk γhw γhw2 w0 i true ic).2
    iframe Hg Hp Hp2 Hk
    ipureintro; exact ⟨k0, hk0⟩
  · -- commit: the renamed phase
    iintro %u ⟨Hd, #Hcl2⟩
    imod Hmc with -
    icases HQab with ⟨-, HQab⟩
    imod HQab with HQ
    imod ghostVar_update_halves (WalAbs.made (walMetaEnc id cid) [] 0) γw _ _ $$ Hg Hw' with ⟨Hg, Hw'⟩
    ihave Hk24 := (ghostVar_split_half γk (1 : Qp).half _).2 $$ [Hk4 Hk]
    · isplitl [Hk4]
      · iexact Hk4
      · iexact Hk
    imod ghostVar_update_halves ((i, ([] : WalHist), false, (id, cid)) : Nat × WalHist × Bool × (w64 × w64))
      γk _ _ $$ Hk2 Hk24 with ⟨Hk2, Hk24⟩
    icases (ghostVar_split_half γk (1 : Qp).half _).1 $$ Hk24 with ⟨Hk4, Hk⟩
    imod Hclose $$ [Hw' HQ Hp' Hq2f Ht Hk2 Hk4 Hd Hcl2 Hm] with -
    · inext; ileft; iexists WalAbs.made (walMetaEnc id cid) [] 0
      simp only []
      iframe Hw' HQ
      unfold walRepR
      iright; iright
      iframe Hq2f
      unfold walFreshK
      iexists WalFresh.unsaved (walMetaEnc id cid)
      iframe Hp' Ht
      isplitr
      · ipureintro; rfl
      iright; ileft
      iexists i, false, (id, cid)
      iframe Hk2 Hk4
      isplitl [Hd]
      · iapply (walFreshPin_false a i (id, cid) _).2
        isplitr
        · ipureintro; rfl
        isplitl [Hd]
        · iexact Hd
        iexact Hcl2
      iapply walNmC_pin_move a γnm γds i i true false ic (id, cid) w0 _ (Or.inl rfl) $$ Hm
    imodintro
    iapply (walRWF_some γw γk γhw γhw2 _ i false (id, cid)).2
    iframe Hg Hp Hp2 Hk
    ipureintro; exact ⟨WalFresh.unsaved (walMetaEnc id cid), rfl⟩

/-- **`walCreateUsF` over `btfCreUpd`** (D3/P3; `walCreateUsF`, `BootFirstComp.lean`, with the accessor in place of
the basic update): the client of `bootstrapStorage`'s `wal.Create` at the store's fresh arm. -/
theorem walCreateUsFC (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName)
    (w0 : WalAbs) (hw0 : w0 = .none ∨ ∃ md0, w0 = .made md0 [] 0) (i : Nat) (ic : w64 × w64) (id cid : w64) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
      walAreaInv a ∗ walRWF γw γk γhw γhw2 w0 (some (i, true, ic)) ∗ btfCreUpd X ∗ walHdlQ γhw ⊢
    wal.createUs a id cid
      (fun i' => walRWF γw γk γhw γhw2 (.made (walMetaEnc id cid) [] 0) (some (i', false, (id, cid))))
      (fun h => walCreatedF γw γhw h (walMetaEnc id cid)) := by
  iintro ⟨#Hs, #Hai, Hw, #Hu, Hq⟩
  unfold wal.createUs
  isplitl [Hw]
  · iapply (walStoreF_renameC a X (token γtw) γw γk γhw γhw2 γnm γds hw0 i ic id cid) $$ Hs Hw Hu
  · iintro %i' %h %hh HQ1 Hnc
    iapply (walStoreF_createEnd a X (token γtw) γw γk γhw γhw2 γnm γds id cid i' h hh) $$ Hs Hai HQ1 Hq Hnc

end proof

end Robust
end etcd_dist
end EtcdGrove
end Perennial
