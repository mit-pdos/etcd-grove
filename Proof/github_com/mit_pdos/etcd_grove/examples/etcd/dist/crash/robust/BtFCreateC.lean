/- Lean-first (no Rocq counterpart).

**`wal.Create` at the WAL store's fresh arm, over the two accessors `bootFirstS` takes** (#92 7607355847, P2 and P3;
etcd-grove-d4 hSC helper, 2026-12-10): the client of `bootstrapStorage`'s `wal.Create` (`wal.createUs`) from

* **P3, `btfCreUpd X`**: the payload's update at `Create`'s rename, a persistent accessor opened at the rename's
  opening (where `notCrashed` is at hand) and closed by its abort or commit (`BtFCreateUpd.lean`'s header says why an
  accessor: the rename's `osAUncX` commit gets no `notCrashed`); its witness from the member's fact is
  `dataCreateUpdX` (`BtFCreateUpd.lean`);
* **P2, `btfSlotAcc a γhw`**: the run's keep slot's accessor at `Create`'s end, which gives the slot's quarter of the
  handle's one-shot (`walHdlQ γhw`, arm (iii)) and takes back the shot with the created WAL's keep and history (arm
  (iii′), `compArmCreated`), in place of the bare `walHdlQ γhw` `bootFirstS`'s pre held before.

`walStoreF_renameC` is `walStoreF_rename` (`WalCreateOps.lean`) with the accessor in place of a basic update;
`walStoreF_createEndA` is `walStoreF_createEnd` with the slot's accessor in place of its quarter, and with the history
and the keep going to the slot (`walCreatedS`, what code keeps, in place of `walCreatedF`).

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartComp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootFirstG
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalCreateOps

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

/-- **The payload's update at `wal.Create`'s rename** (#92 7607355847, P3; D3, `btfDiscUpd`'s twin; see
`BtFCreateUpd.lean`'s header for why an accessor): at the mask the rename's store commit runs at (`walAuMask` less the
store's `walStoreN`), from the checked phase `w0` (`.none`, or gap 4's unnamed `.made md0 [] 0`) and `notCrashed`
(given back), open to the mask less `memberN`, and close either unchanged (the rename's abort) or at the renamed blank
WAL `.made md [] 0` (its commit). Persistent: the rename's `osAUncX` may open again after an abort. -/
abbrev btfCreUpd (X : WalAbs → IProp GF) : IProp GF :=
  iprop(□ ∀ (w0 : WalAbs) (md : WalMeta), ⌜w0 = .none ∨ ∃ md0, w0 = .made md0 [] 0⌝ -∗
    notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ X w0 ={WalFs.walAuMask \ ↑walStoreN,
      (WalFs.walAuMask \ ↑walStoreN) \ ↑memberN}=∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      ((|={(WalFs.walAuMask \ ↑walStoreN) \ ↑memberN, WalFs.walAuMask \ ↑walStoreN}=> X w0) ∧
       (|={(WalFs.walAuMask \ ↑walStoreN) \ ↑memberN, WalFs.walAuMask \ ↑walStoreN}=> X (.made md [] 0))))

/-- **The run's keep slot's accessor at `Create`'s end** (#92 7607355847, P2; D2). The contract its provider (the
keep slot, S0's `s0SrvK` with P7's phase ghost) must meet:
* it is run once, at the commit of `Create`'s end update (`walStoreF_createEndA`), with the WAL store's invariant open:
  from the mask `walAuMask \ walStoreN`, to an inner mask `Ei` of the provider's choice (the slot's invariant open:
  `Ei = (walAuMask \ walStoreN) \ s0SlotN`, as `s0_write` opens it), given `notCrashed` (to refute the slot's crashed
  side) and giving it back; no later credit (the slot's arm (iii) gives its quarter as a timeless part, under `◇`);
* it hands out the slot's quarter of the handle's first one-shot, `walHdlQ γhw` (arm (iii)), which the commit shoots
  with code's half and the store's quarter (`walHdl_shootQ`);
* it takes back, at a handle `h` of the area `a`, the shot `walHdlS γhw h`, the run's WAL keep `srvWalKeep h` and the
  created WAL's history `walHistH h [] true`, and closes at `walAuMask \ walStoreN`: with arm (iii)'s crash token,
  second quarter `walHdlQ γhw2`, not-born mark and receipt, these are arm (iii′) (`compArmCreated n h`).
Exclusive (the provider's closure may hold code's phase half, which tells arm (iii) from (i) and (iii′)): it is used
once, at the commit; an abort of the end update does not run it. -/
abbrev btfSlotAcc (a : WalA GF) (γhw : GName) : IProp GF :=
  iprop(∃ Ei : CoPset, notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
    |={WalFs.walAuMask \ ↑walStoreN, Ei}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walHdlQ γhw ∗
      ∀ h : WalH GF, ⌜h.toWalA = a⌝ -∗ walHdlS γhw h -∗ srvWalKeep h -∗ walHistH h [] true ={Ei,
        WalFs.walAuMask \ ↑walStoreN}=∗ emp)

/-- (#92 P24′ re-scope, KBshoot; coordinator-E #92 7609354561) **The member's shot at `Create`'s end**: given the
handle's first one-shot shot at some `h` (`walHdlS γhw h`, which `Create`'s end commit makes, wal.go:269, after
`Fsync(pdir)`) and `notCrashed` (given back), at the mask the end commit runs at (`walAuMask` less the store's
`walStoreN`). Its provider (`dataCreateShootX`, from the member's fact `memberInvX`) moves the member invariant's
unsaved tie from its unnamed-window disjunct (`phaseOk C .none b ∗ KBn`) to `walCreated γhw ∗ KBs`
(`DataClF.KBshoot`), so that a later commit of the backend past `phaseOk .none` keeps the tie. Persistent. -/
abbrev btfCreShoot (γhw : GName) : IProp GF :=
  iprop(□ ∀ h : WalH GF, walHdlS γhw h -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
    |={WalFs.walAuMask \ ↑walStoreN}=> notCrashed (hC := hG.goose_localGS.goose_crashGS))

/-- **What `Create`'s end leaves code** once the slot has taken the created WAL's keep and history (P2; `walCreatedF`
less what `btfSlotAcc` takes back): the one-shot shot at `h` and code's half of the abstract state at `made md [] 0`. -/
def walCreatedS (γw γhw : GName) (h : WalH GF) (md : WalMeta) : IProp GF :=
  iprop(walHdlS γhw h ∗ ghostVar γw (1 : Qp).half (WalAbs.made md [] 0))

end defs

section proof
open Iris.ProgramLogic Iris.Std Fs WalEnc WalFs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`walStoreF_rename` over `btfCreUpd`** (P3): the store's fresh arm serves `Create`'s rename with the payload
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
  icases Hf with ⟨%k, %hk, Hp', Ht, #Hpo, (⟨-, Hk1, -⟩ | ⟨%i', %b, %ic', Hk2, Hk4, Hpin, Hm⟩ | ⟨%i', %ic', %b', %t, Hk2, -, -⟩)⟩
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
      iframe Hp' Ht Hpo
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
      iframe Hp' Ht Hpo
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

/-- **`walStoreF_createEnd` over the slot's accessor** (P2): as `walStoreF_createEnd`, but the run's keep slot's
quarter comes from `btfSlotAcc` at the commit (run after the commit's mask is back at `walAuMask \ walStoreN`, the
store's invariant still open), which takes back the shot, the run's WAL keep and the created WAL's history; code keeps
`walCreatedS`. An abort leaves everything as it was, the accessor unused. -/
theorem walStoreF_createEndA (a : WalA GF) (Q : WalAbs → IProp GF) [hQt : ∀ w, Timeless (Q w)] (tok : IProp GF)
    [Timeless tok] (γw γk γhw γhw2 γnm γds : GName) (id cid : w64) (i : Nat) (h : WalH GF)
    (hh : h.toWalA = a ∧ h.γ.inc = i ∧ h.md = walMetaEnc id cid) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    (⊢ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ Q w)) tok -∗
      walAreaInv a -∗
      walRWF γw γk γhw γhw2 (.made (walMetaEnc id cid) [] 0) (some (i, false, (id, cid))) -∗
      btfSlotAcc a γhw -∗ btfCreShoot γhw -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ WalFs.walDiskAtI a.dir i (walDurFresh (walMetaEnc id cid)) }> @ WalFs.walAuMask, ∅
        <{ walHistH h [] true,
          COMM (notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walCreatedS γw γhw h (walMetaEnc id cid)) }>)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  obtain ⟨ha, hinc, hmd⟩ := hh
  iintro #Hinv #Hai Hw Hacc #Hsh Hnc
  icases (walRWF_some γw γk γhw γhw2 _ i false (id, cid)).1 $$ Hw with ⟨Hg, Hp, Hp2, %hfr, Hk⟩
  iauintro
  unfold atomic_acc
  unfold walStore
  imod inv_acc walStoreN_sub_walAuMask $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w, Hw', Hrep, HQ⟩ | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases ghostVar_agree γw _ _ _ _ $$ Hg Hw' with %hw
  subst hw
  iunfold walRepR at Hrep
  icases Hrep with (⟨%iw, %Hs, %dr, %ic', -, HK, -, -⟩ | ⟨%h', HS, -, -⟩ | ⟨Hf, Hq2f⟩)
  · iexfalso; iapply walClosedK_nil $$ HK
  · iexfalso; iapply walHdlCur_P $$ [Hp HS]; iframe Hp HS
  iunfold walFreshK at Hf
  icases Hf with ⟨%k, %hk, Hp', Ht, #Hpo, (⟨-, Hk1, -⟩ | ⟨%i', %b, %ic', Hk2, Hk4, Hpin, Hm⟩ | ⟨%i', %ic', %b', %t, Hk2, -, -⟩)⟩
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk1 with %he
    simp [walUnpinV] at he
  rotate_left
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    simp at he
  icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
  cases he
  icases (walFreshPin_false a i (id, cid) _).1 $$ Hpin with ⟨-, Hd, #Hcl⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hmc
  isimp only [texist_nil, tforall_nil, Std.Tele.app, ULift.down]
  isplitl [Hd]
  · iexact Hd
  isplit
  · -- abort: everything as it was
    iintro Hd
    imod Hmc with -
    imod Hclose $$ [Hw' HQ Hp' Hq2f Ht Hk2 Hk4 Hd Hcl Hm] with -
    · inext; ileft; iexists WalAbs.made (walMetaEnc id cid) [] 0
      simp only []
      iframe Hw' HQ
      unfold walRepR
      iright; iright
      iframe Hq2f
      unfold walFreshK
      iexists k
      iframe Hp' Ht Hpo
      isplitr
      · ipureintro; exact hk
      iright; ileft
      iexists i, false, (id, cid)
      iframe Hk2 Hk4 Hm
      iapply (walFreshPin_false a i (id, cid) _).2
      isplitr
      · ipureintro; rfl
      isplitl [Hd]
      · iexact Hd
      iexact Hcl
    imodintro
    iframe Hg Hp Hp2 Hk Hacc Hnc
  · -- commit: the slot's accessor gives its quarter; the open arm at `h`; the slot takes the shot, keep and history
    iintro HH
    icases walHistH_synced0 h [] true $$ HH with ⟨HH, #Hsy⟩
    imod Hmc with -
    icases Hacc with ⟨%Ei, Hacc⟩
    imod Hacc $$ Hnc with ⟨Hnc, Hq, Hback⟩
    imod walHdl_shootQ γhw h $$ [Hp Hp' Hq] with #HS
    · iframe Hp Hp' Hq
    ihave Hkeep := srvWalKeep_of_area h a ha $$ [Hai Ht]
    · iframe Hai Ht
    imod Hback $$ %h %ha HS Hkeep HH with -
    -- (#92 KBshoot) the member's tie moves to the shot side, the handle shot
    imod Hsh $$ %h HS Hnc with Hnc
    imod Hclose $$ [Hw' HQ Hq2f Hk2] with -
    · inext; ileft; iexists WalAbs.made (walMetaEnc id cid) [] 0
      simp only []
      iframe Hw' HQ
      unfold walRepR
      iright; ileft
      iexists h
      isplitl [Hq2f]
      · iapply walHdlCur_first; iframe HS Hq2f
      isplitr
      · ipureintro; exact ha
      iapply walRepK_pin γk γhw2 h _ (i, ([] : WalHist), false, (id, cid)) $$ [Hk2]
      iframe Hk2
      iapply walRepPin_of_rep h _ _ (fun _ _ _ _ he => by cases he)
      simp only [walRep]
      isplitr
      · ipureintro; trivial
      isplitr
      · rw [ha]; iexact Hpo
      iright; iright
      unfold walLentAt
      iframe Hsy
      ipureintro; exact ⟨hmd, id, cid, rfl⟩
    imodintro
    iframe Hnc
    unfold walCreatedS
    iframe HS Hg

/-- **`wal.createUs` at the store's fresh arm over the two accessors** (P2, P3; `walCreateUsF` with `btfCreUpd X` in
place of the basic update and `btfSlotAcc a γhw` in place of the slot's quarter): from the checked phase at `w0`
(`.none`, or gap 4's unnamed `.made md0 [] 0`), the client of `bootstrapStorage` with `Q1` the renamed phase and `Q2`
what code keeps of the created WAL (`walCreatedS`). -/
theorem walCreateUsFA (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName)
    (w0 : WalAbs) (hw0 : w0 = .none ∨ ∃ md0, w0 = .made md0 [] 0) (i : Nat) (ic : w64 × w64) (id cid : w64) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
      walAreaInv a ∗ walRWF γw γk γhw γhw2 w0 (some (i, true, ic)) ∗ btfCreUpd X ∗ btfSlotAcc a γhw ∗
      btfCreShoot γhw ⊢
    wal.createUs a id cid
      (fun i' => walRWF γw γk γhw γhw2 (.made (walMetaEnc id cid) [] 0) (some (i', false, (id, cid))))
      (fun h => walCreatedS γw γhw h (walMetaEnc id cid)) := by
  iintro ⟨#Hs, #Hai, Hw, #Hu, Hq, #Hsh⟩
  unfold wal.createUs
  isplitl [Hw]
  · iapply (walStoreF_renameC a X (token γtw) γw γk γhw γhw2 γnm γds hw0 i ic id cid) $$ Hs Hw Hu
  · iintro %i' %h %hh HQ1 Hnc
    iapply (walStoreF_createEndA a X (token γtw) γw γk γhw γhw2 γnm γds id cid i' h hh) $$ Hs Hai HQ1 Hq Hsh Hnc

end proof

end Robust
end etcd_dist
end EtcdGrove
end Perennial
