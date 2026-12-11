/- Lean-first (no Rocq counterpart).

**The payload's update at `wal.Create`'s rename** (#92 defect D3, proposal P3; etcd-grove-d4 hSC helper, 2026-12-10):
the witness of `btfCreUpd` (`BtFCreateC.lean`, `Create`'s twin of `btfDiscUpd`, in `bootFirstS`'s pre since #92
7607355847) at the keep's real payload `compWalLife γwf g.γbn g.γpn g.γwt` over the member invariant, and the data
side's law `dataCreateUpdF.law`. (Ported to robust-4b's member invariant, whose unsaved WAL's tie is `phaseTie`.)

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

/-- (#92 KBshoot) **The unsaved tie at `Create`'s end**: with the handle's first one-shot shot (`walHdlS γhw h`, the
second disjunct's `walCreated`) and `wal.Create`'s shot `KBn ==∗ KBs`, the unnamed-window disjunct moves to the shot
side; the other disjuncts and phases are kept. -/
theorem phaseTie_compX_shoot (Cm : MemberCl) (id : w64) (dc : DataN) (g : DataG) (γrl : GName) (C : CoupleCtx)
    (KBn KBs : IProp GF) (γnm γhw : GName) (s : Bool) (k : WalFresh) (b : DbFresh) (h : WalH GF)
    (hs : KBn ⊢ |==> KBs) :
    walHdlS γhw h ⊢ phaseTie (compX (GF := GF) Cm id dc g γrl) C KBn KBs γnm γhw s k b -∗
      |==> phaseTie (compX (GF := GF) Cm id dc g γrl) C KBn KBs γnm γhw s k b := by
  iintro #HS Hti
  cases k with
  | unsaved md =>
    simp only [phaseTie]
    icases Hti with (H1 | H2 | ⟨%hok, Hn⟩)
    · imodintro; ileft; iexact H1
    · imodintro; iright; ileft; iexact H2
    · ihave Hs : iprop(|==> KBs) $$ [Hn]
      · iapply hs; iexact Hn
      imod Hs
      imodintro
      iright; ileft
      iframe Hs
      simp only [compX]
      iexists h; iexact HS
  | none => imodintro; iexact Hti
  | pending md => imodintro; iexact Hti

/-- (#92 KBshoot) **`btfCreShoot` from the member's fact** (`memberInvX`, the data side's `Pm`): at `Create`'s end,
the member invariant opened (`memberN_sub_disc`), its not-born arm's tie moved by `phaseTie_compX_shoot` with the
fact's `cl.KBnone ⊢ |==> KBs` (`DataClF.KBshoot` at the instance); the born arm kept, the crashed arm refuted. -/
theorem dataCreateShootX (X : WalAbs → IProp GF) (cl : DataCl GF) (dc : DataN) (g : DataG) (γnm γhw γds : GName) :
    memberInvX X cl dc g γnm γhw γds ⊢ btfCreShoot γhw := by
  unfold memberInvX
  iintro ⟨%Cm, %id, %γwf, %γt, %γrl, %KBs, %hKB, %hX, #Hmi⟩
  obtain ⟨hKBt, -, hKBs⟩ := hKB
  haveI := hKBt
  haveI := cl.hKNt
  imodintro
  iintro %h #HS Hnc
  unfold memberInvR
  imod inv_acc memberN_sub_disc $$ Hmi with ⟨Hm, Hclm⟩
  icases Hm with (Hm | Hm | ⟨>Hcr, -⟩)
  · imod later_exists_except0 $$ Hm with ⟨%k, Hm⟩
    imod later_exists_except0 $$ Hm with ⟨%b, Hm⟩
    imod later_exists_except0 $$ Hm with ⟨%s, Hm⟩
    icases Hm with ⟨Hwf, Hdf, Hpo, Hrs, Hti, Hpc, Hr⟩
    haveI := phaseTie_compX_timeless Cm id dc g γrl cl.C cl.KBnone KBs γnm γhw s k b
    imod Hti
    imod (phaseTie_compX_shoot Cm id dc g γrl cl.C cl.KBnone KBs γnm γhw s k b h hKBs) $$ HS Hti with Hti
    imod Hclm $$ [Hwf Hdf Hpo Hrs Hti Hpc Hr] with -
    · inext
      ileft
      iexists k, b, s
      iframe Hwf Hdf Hpo Hrs Hti Hpc Hr
    imodintro; iexact Hnc
  · imod Hclm $$ [Hm] with -
    · inext; iright; ileft; iexact Hm
    imodintro; iexact Hnc
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

/-- **`dataCreateUpdF.law`** for any data side whose `Pm` is `memberInvX` (as `dataDiscardUpdF_holds`). -/
theorem dataCreateUpdF_holds (S : BtFData GF)
    (hPm : ∀ X C dc g γnm γhw γds, S.Pm X C dc g γnm γhw γds = memberInvX X C dc g γnm γhw γds) :
    dataCreateUpdF.law S := by
  intro X dc cl g γnm γhw γds
  rw [hPm]
  exact dataCreateUpdX X cl dc g γnm γhw γds

end proof

end Robust
end etcd_dist
end EtcdGrove
end Perennial
