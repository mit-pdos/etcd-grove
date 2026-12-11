/- Lean-first (no Rocq counterpart).

**`wal.Create` at the unborn WAL store** (milestone 1, row C5; d4 hSC, 2026-12-11; `bootstrap.go` `bootstrapNewWAL`,
`wal.go:102-283`), from layer 1's `wal.Create.spec` (a hypothesis here; its two client updates served by the store):
* the rename's update (`walCreateU`, at `wal.go:227`): the fresh WAL `walDurFresh md` unnamed at the pinned incarnation,
  the pin recording `Create`'s metadata; the client's update is committed only at the end (F5), except when the store's
  state is already created (a named WAL there: Go's `Create` then fails before the rename, `wal.go:105`, but layer 1's
  update does not say so), where it is committed at the rename;
* the end update (`walCreateEnd`, at `pdir.Close`'s success, `wal.go:279-283`): the store moves to its open
  representation (`walHistH h [] true` at a history authority allocated there, `walHistH_blank`), the client's update
  committed (`w ↦ made md [] 0`, the handed mark).
The handle the client gets is layer 1's open WAL, shared (`walHdl_of_wf`, `walOpenWS_alloc`). Error arms (the hSC
lead's decision (b), 2026-12-11): before the rename, the store and the client's update back; after it, nothing.

Defs tier: every callee spec is a hypothesis. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUOps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalHistIntro
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HandleShared
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalMetaBytes
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Srv

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalU

open Iris Iris.BI Iris.ProofMode Fs

section create
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [inj : go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- The client's update of `walU.Create.spec` (`w ↦ made md [] 0`, the handed mark) at the store's client mask. -/
abbrev createC (γw : GName) (md : List w8) (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) : IProp GF :=
  Fs.osAUncX (L := hG.goose_localGS) (fun w => walAbsU (GF := GF) γw (1 : Qp).half w)
    (fun _ _ => iprop(walAbsU (GF := GF) γw (1 : Qp).half (.made md [] 0) ∗ walHandedU γw)) Q
    (WalFs.walAuMask \ ↑walStoreUN)

/-- What the rename's update hands back on an abort (`wal.Create.spec`'s `U`): the client's update, the pin, the
handed bit's half. -/
def createU (γw : GName) (v : Nat × Bool × Bool × Option (List w8)) (md : List w8)
    (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) : IProp GF :=
  iprop(createC γw md Q ∗ ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half v ∗
    ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half false)

/-- What the rename's update gives at the incarnation `j` (`Q1`): the client's update unfired and the pin at the fresh
WAL; or, at a created state, the client's result (committed there) and the pin. -/
def createQ1 (γw : GName) (md : List w8) (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) (j : Nat) :
    IProp GF :=
  iprop((createC γw md Q ∗ ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half (j, true, false, some md) ∗
      ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half false) ∨
    ((∃ w, Q w ()) ∗ ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half (j, true, true, some md)))

/-- The made representation's durable name (persistent), and the representation back. -/
theorem walRunRep_named (a : WalA GF) (i : Nat) (p : Bool) (x : Option (List w8))
    (w : Perennial.EtcdGrove.Robust.WalAbs) :
    walRunRep a i p false x w ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop((⌜walIsMade w = false⌝ ∨ □ WalFs.walNamed a.dir i) ∗ walRunRep a i p false x w)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · iintro H; iframe H; ileft; ipureintro; rfl
  · simp only [walRunRep]
    iintro ⟨%hm, (⟨%d, Hd, #Hcl, #Hn, %hd⟩ | ⟨%hc, -⟩)⟩
    rotate_left
    · cases hc
    isplitr
    · iright; iexact Hn
    isplitr
    · ipureintro; exact hm
    ileft; iexists d; iframe Hd Hcl Hn; ipureintro; exact hd
  · simp only [walRunRep]
    iintro H; iexfalso; iexact H

theorem walNoSaveD_fresh (id cid : w64) : walNoSaveD (walDurFresh (walMetaEnc id cid)) :=
  ⟨rfl, rfl, ⟨id, cid, rfl⟩, rfl, rfl⟩

/-- **The rename's update served by the store** (`wal.Create.spec`'s `walCreateU`, at `wal.go:227`; I-W, I-F): from
the pinned view, the fresh WAL unnamed at the pinned incarnation, its metadata pinned; the client's update aborted
(committed at the end), or, at a created state, committed here. -/
theorem walU_createU (a : WalA GF) (γw : GName) (i : Nat) (p m : Bool) (x : Option (List w8)) (id cid : w64)
    (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) :
    storeInv a γw ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(□ (createU γw (i, p, m, x) (walMetaEnc id cid) Q -∗
        walCreateU a.dir (walMetaEnc id cid) (fun _ => True) (createQ1 γw (walMetaEnc id cid) Q)
          (createU γw (i, p, m, x) (walMetaEnc id cid) Q)))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hsi !> HU
  iunfold createU at HU
  icases HU with ⟨Hc, Hpin, Hhd⟩
  unfold walCreateU Fs.osAUncXPre
  iintro Hnc
  iunfold storeInv at Hsi
  imod inv_acc walStoreUN_sub_walAuMask $$ Hsi with ⟨Hi, Hclose⟩
  imod Hi with (Hb | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold storeBody at Hb
  icases Hb with ⟨Hb, Hl⟩
  iunfold storeCore at Hb
  icases Hb with ⟨%w, %i', %p', %c, %x', Hw, Hrep, Hct, Hs, Hhs, %hc⟩
  icases ghostVar_agree (auxOf γw).2.1 _ _ _ _ $$ Hpin Hs with %he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, hm, rfl⟩ := he
  subst hm
  icases ghostVar_agree (auxOf γw).2.2.1 _ _ _ _ $$ Hhd Hhs with %he
  subst he
  ihave Hacc := Fs.osAUncX_unfold _ _ _ _ $$ Hc
  unfold Fs.osAUncXPre
  imod Hacc $$ Hnc with ⟨%x0, Hα, Hnc, Hccl⟩
  ihave %ex := walAbsU_agree γw _ x0 _ w $$ Hα Hw
  subst ex
  icases walRunRep_named a i p x x0 $$ Hrep with ⟨#Hnm, Hrep⟩
  icases walRunRep_view a i p x x0 $$ Hrep with ⟨%o, Hd, %ho, #Hcl, Hback⟩
  imodintro
  iexists (i, o)
  iframe Hnc
  isplitl [Hd]
  · isplitl [Hd]
    · iexact Hd
    · ipureintro; trivial
  isplit
  · -- abort: as it was
    iintro ⟨Hd, -⟩
    icases Hccl with ⟨Hab, -⟩
    imod Hab $$ Hα with Hc
    ihave Hrep := Hback $$ Hd
    imod Hclose $$ [Hw Hrep Hct Hs Hhs Hl] with -
    · inext; ileft
      iunfold storeBody
      isplitr [Hl]
      · iunfold storeCore
        iexists x0, i, p, false, x
        iframe Hw Hrep Hct Hs Hhs
        ipureintro; exact hc
      · iexact Hl
    imodintro
    iunfold createU
    isplitl [Hc]
    · iexact Hc
    iframe Hpin Hhd
  · -- commit: the fresh WAL at `i`, unnamed, clean
    iintro %u ⟨Hd', #Hcl'⟩
    cases hwm : walIsMade x0
    · -- no WAL created: the client's update waits for the end
      have hx0 : x0 = .none := by
        cases x0 with
        | none => rfl
        | made _ _ _ => simp [walIsMade] at hwm
      subst hx0
      icases Hccl with ⟨Hab, -⟩
      imod Hab $$ Hα with Hc
      imod ghostVar_update_halves (GF := GF)
          ((i, true, false, some (walMetaEnc id cid)) : Nat × Bool × Bool × Option (List w8)) (auxOf γw).2.1 _ _
          $$ Hpin Hs with ⟨Hpin, Hs⟩
      imod Hclose $$ [Hw Hd' Hct Hs Hhs Hl] with -
      · inext; ileft
        iunfold storeBody
        isplitr [Hl]
        · iunfold storeCore
          iexists Perennial.EtcdGrove.Robust.WalAbs.none, i, true, false, some (walMetaEnc id cid)
          iframe Hw Hct Hhs
          isplitl [Hd']
          · simp only [walRunRep]
            iexists some (walDurFresh (walMetaEnc id cid))
            iunfold WalFs.walDiskAtI at Hd'
            iframe Hd'
            isplitr
            · ipureintro
              refine ⟨fun d' hd' => ?_, rfl, fun md' h => ?_⟩
              · cases hd'; exact walNoSaveD_fresh id cid
              · cases h; exact ⟨_, rfl, rfl⟩
            iright; iexact Hcl'
          isplitl [Hs]
          · rw [show walIsMade Perennial.EtcdGrove.Robust.WalAbs.none = false from rfl]; iexact Hs
          ipureintro; intro h; cases h
        · iexact Hl
      imodintro
      iunfold createQ1
      ileft
      isplitl [Hc]
      · iexact Hc
      iframe Hhd
      iexact Hpin
    · -- a created state: the client's update committed at the rename
      icases Hnm with (%hf | #Hnm)
      · simp_all
      iunfold walAbsU at Hα Hw
      imod ghostVar_update_halves (GF := GF) (Perennial.EtcdGrove.Robust.WalAbs.made (walMetaEnc id cid) [] 0)
        γw _ _ $$ Hα Hw with ⟨Hα, Hw⟩
      imod ghostVar_update_halves (GF := GF) true (auxOf γw).2.2.1 _ _ $$ Hhd Hhs with ⟨Hhd, Hhs⟩
      imod ghostVar_update_halves (GF := GF)
          ((i, true, true, some (walMetaEnc id cid)) : Nat × Bool × Bool × Option (List w8)) (auxOf γw).2.1 _ _
          $$ Hpin Hs with ⟨Hpin, Hs⟩
      icases Hccl with ⟨-, Hco⟩
      imod Hco $$ %u [Hα Hhd] with HQ
      · iunfold walHandedU
        isplitl [Hα]
        · iunfold walAbsU; iexact Hα
        · iexact Hhd
      imod Hclose $$ [Hw Hd' Hct Hs Hhs Hl] with -
      · inext; ileft
        iunfold storeBody
        isplitr [Hl]
        · iunfold storeCore
          iexists Perennial.EtcdGrove.Robust.WalAbs.made (walMetaEnc id cid) [] 0, i, true, true,
            some (walMetaEnc id cid)
          iframe Hct Hhs
          isplitl [Hw]
          · iunfold walAbsU; iexact Hw
          isplitl [Hd']
          · simp only [walRunRep]
            isplitr
            · ipureintro; simp
            ileft
            iexists walDurFresh (walMetaEnc id cid)
            iframe Hd' Hcl' Hnm
            ipureintro; exact ⟨walNoSaveD_fresh id cid, rfl⟩
          isplitl [Hs]
          · rw [show walIsMade (Perennial.EtcdGrove.Robust.WalAbs.made (walMetaEnc id cid) [] 0) = true from rfl]
            iexact Hs
          ipureintro; intro _; exact ⟨_, rfl⟩
        · iexact Hl
      imodintro
      iunfold createQ1
      iright
      isplitl [HQ]
      · iexists x0; iexact HQ
      iexact Hpin

/-- The fresh WAL the rename left, at the pinned metadata `md`. -/
theorem walRunRep_none_md (a : WalA GF) (i : Nat) (c : Bool) (md : List w8) :
    walRunRep a i true c (some md) .none ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗ ⌜walNoSaveD d ∧ d.metadata = md⌝)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [walRunRep]
  iintro ⟨%o, Hd, %ho, Hcl⟩
  obtain ⟨d, rfl, hdm⟩ := ho.2.2 md rfl
  icases Hcl with (%hn | #Hcl)
  · cases hn
  iexists d
  iunfold WalFs.walDiskAtI
  iframe Hd Hcl
  ipureintro; exact ⟨ho.1 d rfl, hdm⟩

/-- **The end update served by the store** (`wal.Create.spec`'s `walCreateEnd`, at `pdir.Close`'s success,
`wal.go:279-283`; I-W, I-F): the fresh WAL, now named (`walNamed`), becomes the open representation at a history
authority allocated here (`walHistH_blank`), and the client's update commits `w ↦ made md [] 0` with the handed mark;
at a state the rename already created, nothing moves. -/
theorem walU_createEnd (a : WalA GF) (γw : GName) (id cid : w64)
    (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) :
    storeInv a γw ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      walCreateEnd a.dir (walMetaEnc id cid) (createQ1 γw (walMetaEnc id cid) Q)
        (fun _ _ => iprop(∃ w, Q w ()))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hsi
  iunfold walCreateEnd
  iintro %j %wl HQ1 #Hnm #Hlen #Hsy Hnc
  iauintro
  unfold atomic_acc
  iunfold storeInv at Hsi
  imod inv_acc walStoreUN_sub_walAuMask $$ Hsi with ⟨Hi, Hclose⟩
  imod Hi with (Hb | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold storeBody at Hb
  icases Hb with ⟨Hb, Hl⟩
  iunfold storeCore at Hb
  icases Hb with ⟨%w, %i', %p', %c, %x', Hw, Hrep, Hct, Hs, Hhs, %hc⟩
  iunfold createQ1 at HQ1
  icases HQ1 with (⟨Hc, Hpin, Hhd⟩ | ⟨HQ, Hpin⟩)
  · -- the fresh WAL: open it, commit the client's update
    icases ghostVar_agree (auxOf γw).2.1 _ _ _ _ $$ Hpin Hs with %he
    simp only [Prod.mk.injEq] at he
    obtain ⟨hi, hp, hm, hx⟩ := he
    subst hi hp hx
    have hw : w = .none := by
      cases w with
      | none => rfl
      | made _ _ _ => simp [walIsMade] at hm
    subst hw
    icases ghostVar_agree (auxOf γw).2.2.1 _ _ _ _ $$ Hhd Hhs with %he
    subst he
    icases walRunRep_none_md a j false (walMetaEnc id cid) $$ Hrep with ⟨%d, Hd, #Hcl, %hd⟩
    iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
    iintro Hmc
    isimp only [texist_nil, tforall_nil, Std.Tele.app, ULift.down]
    isplitr
    · iempintro
    isplit
    · -- abort
      iintro -
      imod Hmc with -
      imod Hclose $$ [Hw Hd Hct Hs Hhs Hl] with -
      · inext; ileft
        iunfold storeBody
        isplitr [Hl]
        · iunfold storeCore
          iexists Perennial.EtcdGrove.Robust.WalAbs.none, j, true, false, some (walMetaEnc id cid)
          iframe Hw Hct Hs Hhs
          isplitl [Hd]
          · simp only [walRunRep]
            iexists some d
            iunfold WalFs.walDiskAtI at Hd
            iframe Hd
            isplitr
            · ipureintro
              refine ⟨fun d' h => ?_, rfl, fun md' h => ?_⟩
              · cases h; exact hd.1
              · cases h; exact ⟨d, rfl, hd.2⟩
            iright; iexact Hcl
          ipureintro; intro h; cases h
        · iexact Hl
      imodintro
      iframe Hnc
      iunfold createQ1
      ileft
      isplitl [Hc]
      · iexact Hc
      iframe Hpin Hhd
    · -- commit
      iintro -
      imod Hmc with -
      ihave Hacc := Fs.osAUncX_unfold _ _ _ _ $$ Hc
      unfold Fs.osAUncXPre
      imod Hacc $$ Hnc with ⟨%x0, Hα, Hnc, Hccl⟩
      ihave %ex := walAbsU_agree γw _ x0 _ _ $$ Hα Hw
      subst ex
      imod (mono_list_own_alloc (GF := GF) d.H) with ⟨%γh, Ha, -⟩
      let h0 : WalH GF := { toWalA := a, inj := inj, w := wl, γ := ⟨0, 0, j⟩, md := walMetaEnc id cid, γh := γh }
      ihave HH := walHistH_blank h0 d hd.1 hd.2 $$ [Hd Ha]
      · isplitl [Hd]
        · isplitl [Hd]
          · iexact Hd
          · iexact Hnm
        · iexact Ha
      iunfold walAbsU at Hα Hw
      imod ghostVar_update_halves (GF := GF) (Perennial.EtcdGrove.Robust.WalAbs.made (walMetaEnc id cid) [] 0)
        γw _ _ $$ Hα Hw with ⟨Hα, Hw⟩
      imod ghostVar_update_halves (GF := GF) true (auxOf γw).2.2.1 _ _ $$ Hhd Hhs with ⟨Hhd, Hhs⟩
      imod ghostVar_update_halves (GF := GF)
          ((j, true, true, some (walMetaEnc id cid)) : Nat × Bool × Bool × Option (List w8)) (auxOf γw).2.1 _ _
          $$ Hpin Hs with ⟨Hpin, Hs⟩
      icases Hccl with ⟨-, Hco⟩
      imod Hco $$ %() [Hα Hhd] with HQ
      · iunfold walHandedU
        isplitl [Hα]
        · iunfold walAbsU; iexact Hα
        · iexact Hhd
      imod Hclose $$ [Hw HH Hct Hs Hhs Hl] with -
      · inext; ileft
        iunfold storeBody
        isplitr [Hl]
        · iunfold storeCore
          iexists Perennial.EtcdGrove.Robust.WalAbs.made (walMetaEnc id cid) [] 0, j, true, true,
            some (walMetaEnc id cid)
          iframe Hct Hhs
          isplitl [Hw]
          · iunfold walAbsU; iexact Hw
          isplitl [HH]
          · simp only [walRunRep]
            isplitr
            · ipureintro; simp
            iright
            isplitr
            · ipureintro; trivial
            iexists h0
            iframe HH
            isplitr
            · iexact Hcl
            ipureintro; exact ⟨rfl, rfl, rfl, id, cid, rfl⟩
          isplitl [Hs]
          · rw [show walIsMade (Perennial.EtcdGrove.Robust.WalAbs.made (walMetaEnc id cid) [] 0) = true from rfl]
            iexact Hs
          ipureintro; intro _; exact ⟨_, rfl⟩
        · iexact Hl
      imodintro
      iframe Hnc
      iexists Perennial.EtcdGrove.Robust.WalAbs.none
      iexact HQ
  · -- created at the rename: nothing moves
    iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
    iintro Hmc
    isimp only [texist_nil, tforall_nil, Std.Tele.app, ULift.down]
    isplitr
    · iempintro
    isplit
    · iintro -
      imod Hmc with -
      imod Hclose $$ [Hw Hrep Hct Hs Hhs Hl] with -
      · inext; ileft
        iunfold storeBody
        isplitr [Hl]
        · iunfold storeCore
          iexists w, i', p', c, x'
          iframe Hw Hrep Hct Hs Hhs
          ipureintro; exact hc
        · iexact Hl
      imodintro
      iframe Hnc
      iunfold createQ1
      iright
      iframe HQ Hpin
    · iintro -
      imod Hmc with -
      imod Hclose $$ [Hw Hrep Hct Hs Hhs Hl] with -
      · inext; ileft
        iunfold storeBody
        isplitr [Hl]
        · iunfold storeCore
          iexists w, i', p', c, x'
          iframe Hw Hrep Hct Hs Hhs
          ipureintro; exact hc
        · iexact Hl
      imodintro
      iframe Hnc HQ

end create

end WalU
end Skel
end etcd_dist
end EtcdGrove
end Perennial
