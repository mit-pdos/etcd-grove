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
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.AreaFreeAbsent
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.OpenNames
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Varint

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

/-! ## The WAL's name freed from the store's absence (`Discard`'s success) -/


theorem osShN_sub_notStoreWal : (↑Fs.osShN : CoPset) ⊆ ((⊤ : CoPset) \ ↑walStoreUN) \ ↑WalFs.walN := by
  have h1 : (↑walStoreUN : CoPset) ## ↑Fs.osShN := ndot_ne_disjoint nroot (by decide)
  have h2 : (↑WalFs.walN : CoPset) ## ↑Fs.osShN := ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h1 q ⟨hn, hq⟩⟩,
    fun hn => h2 q ⟨hn, hq⟩⟩

section freeStore
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The store frees the WAL's name when its pin says no WAL** (I-F; `Discard`'s success, `unsaved.go:114-117`, then
`Create`, `wal.go:104-107`): at a program step, the store's representation at the pin `(i, false, false, x)` has no
WAL at `i` (`walAbsentI`), so the area's `walAreaRes` is `walAreaResFree` (`walAreaRes_free_of_absentI`). -/
theorem walStore_free (a : WalA GF) (γw : GName) (i : Nat) (x : Option (List w8))
    (hia : WalFs.InArea a.r a.dir go!"wal") :
    storeInv a γw -∗ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r -∗
        notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (i, false, false, x) -∗
        ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half (none : HandV) -∗ WalFs.walAreaRes a.jr ={⊤}=∗
        notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
        ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (i, false, false, x) ∗
        ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half (none : HandV) ∗ WalFs.walAreaResFree a.jr go!"wal")) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hsi #Hao Hnc Hpin Hhd Hres
  iunfold WalFs.walAreaOk at Hao
  icases Hao with ⟨#Hinv, -, #Hosi, -⟩
  iunfold storeInv at Hsi
  imod inv_acc (show (↑walStoreUN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hsi with ⟨Hi, Hclose⟩
  imod Hi with (Hb | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold storeBody at Hb
  icases Hb with (⟨Hb, Hl⟩ | ⟨HL, -⟩)
  rotate_left
  · iexfalso; iapply storeLent_none _ _ $$ HL Hhd
  iunfold storeCore at Hb
  icases Hb with ⟨%w, %i', %p', %c, %x', Hw, Hrep, Hct, Hs, Hhs, %hc⟩
  icases ghostVar_agree (auxUOf γw).1 _ _ _ _ $$ Hpin Hs with %he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, hm, rfl⟩ := he
  icases ghostVar_agree (auxOf γw).2.2.1 _ _ _ _ $$ Hhd Hhs with %he
  subst he
  icases walRunRep_view a i false x w $$ Hrep with ⟨%o, Hd, %ho, -, Hback⟩
  have hon : o = none := by
    cases o with
    | none => rfl
    | some _ => simp at ho
  subst hon
  ihave Hab : WalFs.walAbsentI a.dir i $$ [Hd]
  · iunfold WalFs.walAbsentI; iexact Hd
  imod WalFs.walAreaRes_free_of_absentI walCodec walSrvMr a.R a.jr a.r a.dir go!"wal" i hia
      ((⊤ : CoPset) \ ↑walStoreUN) walN_sub_notStore osShN_sub_notStoreWal $$ Hinv Hosi Hnc Hab Hres
    with ⟨Hnc, Hab, Hfree⟩
  ihave Hrep := Hback $$ [Hab]
  · iunfold WalFs.walAbsentI at Hab; iexact Hab
  imod Hclose $$ [Hw Hrep Hct Hs Hhs Hl] with -
  · inext; ileft
    iunfold storeBody; ileft
    isplitr [Hl]
    · iunfold storeCore
      iexists w, i, false, (none : HandV), x
      iframe Hw Hrep Hct Hs Hhs
      ipureintro; exact hc
    · iexact Hl
  imodintro
  iframe Hnc Hpin Hhd Hfree

end freeStore

section paths
variable [GooseExts]

/-- **The paths `Create`'s system calls name fit** (`wal.Create.specNE`'s premises) at a WAL directory `r/wal` that fits. -/
theorem createPaths {r dir : GoString} (hin : WalFs.InArea r dir go!"wal") (hf : Fs.DirFits dir) :
    Fs.PathFits dir ∧ Fs.PathFits (dir ++ go!".tmp") ∧
      Fs.PathFits (Fs.child (dir ++ go!".tmp") go!".touch") ∧
      Fs.PathFits (Fs.child (dir ++ go!".tmp") (WalFs.walFileName 0 0)) ∧ Fs.PathFits r := by
  have ht := pathFits_walTmp' hin hf
  have hl := hf.1
  have e1 : dir = r ++ go!"/" ++ go!"wal" := hin.2
  have hlr : r.length + 4 = dir.length := by rw [e1]; simp
  have hw : Fs.WinOk r := fun q hq hl' =>
    hf.2 q (hq.trans (by rw [e1, List.append_assoc]; exact (List.prefix_append _ _).isInfix)) hl'
  have htl : (dir ++ go!".tmp").length = dir.length + 4 := by simp
  refine ⟨⟨by omega, hf.2⟩, ht, ?_, ?_, ⟨by omega, hw⟩⟩
  · exact Fs.pathFits_child ht.2 (by decide) (by rw [htl]; have : (go!".touch").length = 6 := rfl; omega)
  · exact Fs.pathFits_child ht.2 (by rw [WalFs.walFileName_length]; omega)
      (by rw [htl, WalFs.walFileName_length]; omega)

end paths

section create
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [inj : go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The client's update of `walU.Create.spec` (`w ↦ made md [] 0`, the handed mark) at the store's client mask. -/
abbrev createC (γw : GName) (md : List w8) (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) : IProp GF :=
  Fs.osAUncX (L := hG.goose_localGS) (fun w => walAbsU (GF := GF) γw (1 : Qp).half w)
    (fun _ _ => iprop(walAbsU (GF := GF) γw (1 : Qp).half (.made md [] 0) ∗ walHandedU γw)) Q
    (WalFs.walAuMask \ ↑walStoreUN)

/-- What the rename's update hands back on an abort (`wal.Create.spec`'s `U`): the client's update, the pin, the
handed bit's half. -/
def createU (γw : GName) (v : Nat × Bool × Bool × Option (List w8)) (md : List w8)
    (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) : IProp GF :=
  iprop(createC γw md Q ∗ ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half v ∗
    ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half (none : HandV))

/-- What the rename's update gives at the incarnation `j` (`Q1`): the client's update unfired and the pin at the fresh
WAL (a created state is refuted at the rename, `walU_createU`). -/
def createQ1 (γw : GName) (md : List w8) (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) (j : Nat) :
    IProp GF :=
  iprop((createC γw md Q ∗ ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (j, true, false, some md) ∗
      ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half (none : HandV)))

/-- What the end update gives (`Q2`): the client's result, and the handle's quarter of the handed bit at the open
WAL's incarnation `j`, history authority and metadata (`walHistLendU` reads it). -/
def createQ2 (γw : GName) (md : List w8) (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) (j : Nat)
    (_wl : Loc) : IProp GF :=
  iprop((∃ w, Q w ()) ∗ ∃ γh : GName, ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half.half (some (j, γh, md)) ∗
    -- (ruling (C), WAL lead 6) the pin's other half, for the handle (`walHandleU`)
    ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (j, true, true, some md))

/-- The made representation's durable name (persistent), and the representation back. -/
theorem walRunRep_named (a : WalA GF) (i : Nat) (p : Bool) (x : Option (List w8))
    (w : Perennial.EtcdGrove.Robust.WalAbs) :
    walRunRep a i p (none : HandV) x w ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop((⌜walIsMade w = false⌝ ∨ □ WalFs.walNamed a.dir i) ∗ walRunRep a i p (none : HandV) x w)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · iintro H; iframe H; ileft; ipureintro; rfl
  · simp only [walRunRep]
    iintro ⟨%hm, (⟨-, (⟨%d, Hd, #Hcl, #Hn, %hd⟩ | HT)⟩ | ⟨%h, %hc, -⟩)⟩
    · isplitr
      · iright; iexact Hn
      isplitr
      · ipureintro; exact hm
      ileft; isplitr; ipureintro; trivial; ileft; iexists d; iframe Hd Hcl Hn; ipureintro; exact hd
    · -- (G1) the torn blank WAL's files are named
      iunfold walTornRun at HT
      icases HT with ⟨%σ, %id, %cid, %hmd, (⟨%hx, HZ⟩ | HN), #Hlo⟩
      · iunfold Robust.walFilesZ at HZ
        icases HZ with ⟨%Hs, HK, %hz⟩
        iunfold walFilesK at HK
        icases HK with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
        isplitr
        · iright; iexact Hn
        isplitr
        · ipureintro; exact hm
        ileft; isplitr; ipureintro; trivial; iright
        iunfold walTornRun
        iexists σ, id, cid
        iframe Hlo
        isplitr
        · ipureintro; exact hmd
        ileft
        isplitr
        · ipureintro; exact hx
        iunfold Robust.walFilesZ
        iexists Hs
        isplitl
        · iunfold walFilesK
          iexists d
          iframe Hd Hn Hsy
          ipureintro; exact hf
        ipureintro; exact hz
      · iunfold Robust.walFilesKN at HN
        icases HN with ⟨%d, %Hs, Hd, #Hn, #Hsy, %hf⟩
        isplitr
        · iright; iexact Hn
        isplitr
        · ipureintro; exact hm
        ileft; isplitr; ipureintro; trivial; iright
        iunfold walTornRun
        iexists σ, id, cid
        iframe Hlo
        isplitr
        · ipureintro; exact hmd
        iright
        iunfold Robust.walFilesKN
        iexists d, Hs
        iframe Hd Hn Hsy
        ipureintro; exact hf
    · cases hc
  · simp only [walRunRep]
    iintro H; iexfalso; iexact H

theorem walNoSaveD_fresh (id cid : w64) : walNoSaveD (walDurFresh (walMetaEnc id cid)) :=
  ⟨rfl, rfl, ⟨id, cid, rfl⟩, rfl, rfl⟩

/-- **The rename's update served by the store** (`wal.Create.spec`'s `walCreateU`, at `wal.go:227`; I-W, I-F): from
the pinned view, the fresh WAL unnamed at the pinned incarnation, its metadata pinned; the client's update aborted
(committed at the end), or, at a created state, committed here. -/
theorem walU_createU (a : WalA GF) (γw : GName) (i : Nat) (p : Bool) (x : Option (List w8)) (id cid : w64)
    (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) :
    storeInv a γw ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(□ (createU γw (i, p, false, x) (walMetaEnc id cid) Q -∗
        walCreateU a.dir (walMetaEnc id cid) (fun _ => True) (createQ1 γw (walMetaEnc id cid) Q)
          (createU γw (i, p, false, x) (walMetaEnc id cid) Q)))) := by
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
  icases Hb with (⟨Hb, Hl⟩ | ⟨HL, -⟩)
  rotate_left
  · iexfalso; iapply storeLent_none _ _ $$ HL Hhd
  iunfold storeCore at Hb
  icases Hb with ⟨%w, %i', %p', %c, %x', Hw, Hrep, Hct, Hs, Hhs, %hc⟩
  icases ghostVar_agree (auxUOf γw).1 _ _ _ _ $$ Hpin Hs with %he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, hm, rfl⟩ := he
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
      iunfold storeBody; ileft
      isplitr [Hl]
      · iunfold storeCore
        iexists x0, i, p, (none : HandV), x
        iframe Hw Hrep Hct Hs Hhs
        ipureintro; exact hc
      · iexact Hl
    imodintro
    iunfold createU
    isplitl [Hc]
    · iexact Hc
    iframe Hpin Hhd
  · -- commit: the fresh WAL at `i`, unnamed, clean
    iintro %u ⟨Hd', #Hcl', #Hz⟩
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
          ((i, true, false, some (walMetaEnc id cid)) : Nat × Bool × Bool × Option (List w8)) (auxUOf γw).1 _ _
          $$ Hpin Hs with ⟨Hpin, Hs⟩
      imod Hclose $$ [Hw Hd' Hct Hs Hhs Hl] with -
      · inext; ileft
        iunfold storeBody; ileft
        isplitr [Hl]
        · iunfold storeCore
          iexists Perennial.EtcdGrove.Robust.WalAbs.none, i, true, (none : HandV), some (walMetaEnc id cid)
          iframe Hw Hct Hhs
          isplitl [Hd']
          · simp only [walRunRep]
            iexists some (walDurFresh (walMetaEnc id cid))
            iunfold WalFs.walDiskAtI at Hd'
            iframe Hd'
            isplitr
            · ipureintro
              refine ⟨fun d' hd' => ?_, rfl, fun md' h => ?_⟩
              · cases hd'; exact (walNoSaveD_fresh id cid).toW
              · cases h; exact ⟨_, rfl, rfl⟩
            iright; ileft; iframe Hcl'
            isplitr
            · iright; iexact Hz
            ipureintro; intro d' hd'; cases hd'; exact walNoSaveD_fresh id cid
          isplitl [Hs]
          · rw [show walIsMade Perennial.EtcdGrove.Robust.WalAbs.none = false from rfl]; iexact Hs
          ipureintro; intro _ h; cases h
        · iexact Hl
      imodintro
      iunfold createQ1
      isplitl [Hc]
      · iexact Hc
      iframe Hhd
      iexact Hpin
    · -- a created state: refuted by the pin (`isWalStoreU`: examined, not created)
      rw [← hm] at hwm; cases hwm

/-- The fresh WAL the rename left, at the pinned metadata `md`. -/
theorem walRunRep_none_md (a : WalA GF) (i : Nat) (c : HandV) (md : List w8) :
    walRunRep a i true c (some md) .none ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗ WalFs.walPreZ a.dir ∗
        ⌜walNoSaveD d ∧ d.metadata = md⌝)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [walRunRep]
  iintro ⟨%o, Hd, %ho, Hcl⟩
  obtain ⟨d, rfl, hdm⟩ := ho.2.2 md rfl
  icases Hcl with (%hn | ⟨#Hcl, Hz, %hs⟩ | ⟨%hu, -⟩)
  · cases hn
  · icases Hz with (%hx | #Hz)
    · cases hx
    iexists d
    iunfold WalFs.walDiskAtI
    iframe Hd Hcl Hz
    ipureintro; exact ⟨hs d rfl, hdm⟩
  · cases hu.1

/-- **The end update served by the store** (`wal.Create.spec`'s `walCreateEnd`, at `pdir.Close`'s success,
`wal.go:279-283`; I-W, I-F): the fresh WAL, now named (`walNamed`), becomes the open representation at a history
authority allocated here (`walHistH_blank`), and the client's update commits `w ↦ made md [] 0` with the handed mark;
at a state the rename already created, nothing moves. -/
theorem walU_createEnd (a : WalA GF) (γw : GName) (id cid : w64)
    (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) :
    storeInv a γw ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      walCreateEnd a.dir (walMetaEnc id cid) (createQ1 γw (walMetaEnc id cid) Q)
        (createQ2 γw (walMetaEnc id cid) Q)) := by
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
  icases Hb with (⟨Hb, Hl⟩ | ⟨HL, -⟩)
  rotate_left
  · iexfalso; iunfold createQ1 at HQ1; icases HQ1 with ⟨-, -, Hhd⟩; iapply storeLent_none _ _ $$ HL Hhd
  iunfold storeCore at Hb
  icases Hb with ⟨%w, %i', %p', %c, %x', Hw, Hrep, Hct, Hs, Hhs, %hc⟩
  iunfold createQ1 at HQ1
  icases HQ1 with ⟨Hc, Hpin, Hhd⟩
  · -- the fresh WAL: open it, commit the client's update
    icases ghostVar_agree (auxUOf γw).1 _ _ _ _ $$ Hpin Hs with %he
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
    icases walRunRep_none_md a j (none : HandV) (walMetaEnc id cid) $$ Hrep with ⟨%d, Hd, #Hcl, #Hz, %hd⟩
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
        iunfold storeBody; ileft
        isplitr [Hl]
        · iunfold storeCore
          iexists Perennial.EtcdGrove.Robust.WalAbs.none, j, true, (none : HandV), some (walMetaEnc id cid)
          iframe Hw Hct Hs Hhs
          isplitl [Hd]
          · simp only [walRunRep]
            iexists some d
            iunfold WalFs.walDiskAtI at Hd
            iframe Hd
            isplitr
            · ipureintro
              refine ⟨fun d' h => ?_, rfl, fun md' h => ?_⟩
              · cases h; exact hd.1.toW
              · cases h; exact ⟨d, rfl, hd.2⟩
            iright; ileft; iframe Hcl
            isplitr
            · iright; iexact Hz
            ipureintro; intro d' h; cases h; exact hd.1
          ipureintro; intro _ h; cases h
        · iexact Hl
      imodintro
      iframe Hnc
      iunfold createQ1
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
      let h0 : WalH GF := { toWalA := a, inj := inj, w := wl, γ := ⟨0, 0, j, default⟩, md := walMetaEnc id cid, γh := γh }
      ihave HH := walHistH_blank h0 d hd.1 hd.2 $$ [Hd Ha]
      · isplitl [Hd]
        · isplitl [Hd]
          · iexact Hd
          · iexact Hnm
        · iexact Ha
      iunfold walAbsU at Hα Hw
      imod ghostVar_update_halves (GF := GF) (Perennial.EtcdGrove.Robust.WalAbs.made (walMetaEnc id cid) [] 0)
        γw _ _ $$ Hα Hw with ⟨Hα, Hw⟩
      imod ghostVar_update_halves (GF := GF) (some (j, γh, walMetaEnc id cid) : HandV) (auxOf γw).2.2.1 _ _
        $$ Hhd Hhs with ⟨Hhd, Hhs⟩
      icases (ghostVar_split_half (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half (some (j, γh, walMetaEnc id cid) : HandV)).1
        $$ Hhd with ⟨Hhd, Hhd2⟩
      imod ghostVar_update_halves (GF := GF)
          ((j, true, true, some (walMetaEnc id cid)) : Nat × Bool × Bool × Option (List w8)) (auxUOf γw).1 _ _
          $$ Hpin Hs with ⟨Hpin, Hs⟩
      icases Hccl with ⟨-, Hco⟩
      imod Hco $$ %() [Hα Hhd] with HQ
      · iunfold walHandedU
        isplitl [Hα]
        · iunfold walAbsU; iexact Hα
        · iexists (j, γh, walMetaEnc id cid); iexact Hhd
      imod Hclose $$ [Hw HH Hct Hs Hhs Hl] with -
      · inext; ileft
        iunfold storeBody; ileft
        isplitr [Hl]
        · iunfold storeCore
          iexists Perennial.EtcdGrove.Robust.WalAbs.made (walMetaEnc id cid) [] 0, j, true,
            (some (j, γh, walMetaEnc id cid) : HandV), some (walMetaEnc id cid)
          iframe Hct Hhs
          isplitl [Hw]
          · iunfold walAbsU; iexact Hw
          isplitl [HH]
          · simp only [walRunRep]
            isplitr
            · ipureintro; simp
            iright
            iexists h0
            isplitr
            · ipureintro; rfl
            iframe HH
            isplitr
            · iexact Hcl
            isplitr
            · iexact Hz
            ipureintro; exact ⟨rfl, rfl, rfl, id, cid, rfl⟩
          isplitl [Hs]
          · rw [show walIsMade (Perennial.EtcdGrove.Robust.WalAbs.made (walMetaEnc id cid) [] 0) = true from rfl]
            iexact Hs
          ipureintro; intro _ _; exact ⟨_, rfl⟩
        · iexact Hl
      imodintro
      iframe Hnc
      iunfold createQ2
      isplitl [HQ]
      · iexists Perennial.EtcdGrove.Robust.WalAbs.none; iexact HQ
      iexists γh; iframe Hhd2; iexact Hpin
/-- **`wal.Create(lg, cfg.WALDir(), md)` at the examined, uncreated store** (C5; I-W, I-F; `bootstrap.go`
`bootstrapNewWAL`, `wal.go:102-283`): from the free WAL name (`isWalStoreU`; after `Discard` freed at the first step,
`walStore_free`), layer 1's no-error `Create` (`wal.Create.specNE`); the rename's update served by `walU_createU`, the end
update by `walU_createEnd` (the client's update committed there); the returned WAL shared (`walOpenWS_alloc`, `walHdl`'s
second arm: the area's `NoFileMax`) into the handle `walHandleU`, with the lend token `γk`. Success only:
`bootstrapNewWAL` panics on an error (`bootstrap.go:722-724`). -/
theorem walU_create
    (hCr : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Create.specNE (GF := GF) walSrvP walSrvMr)
    (ℓ : WalLoc) (dir : GoString) (hdir : dir = ℓ.dir) (lg : Loc) (mp : GoSlice) (id cid : w64) (γw : GName)
    (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        mp ↦*□ walMetaEnc id cid ∗ isWalStoreU ℓ γw ∗ createC γw (walMetaEnc id cid) Q }}
      (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Create)) (Val #lg)) (Val #dir)) (Val #mp))
    {{ (h : Loc) (err : GoInterface), RET (PairV #h #err);
        ⌜err = GoInterface.nil⌝ ∗ walHandleU ℓ γw h ∗ ∃ w, Q w () }} := by
  subst hdir
  iintro %Φ ⟨#Hpkg, #Hz, #Hmp, Hst, Hc⟩ HΦ
  iunfold isWalStoreU at Hst
  icases Hst with ⟨%i, %p, %x, Hat, Hhd⟩
  iunfold walStoreAtF at Hat
  icases Hat with ⟨%a, %hp, #Hsi, #Hai, Hak, Hpin⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iunfold walAreaFreshAKF at Hak
  icases Hak with ⟨%hpa, #Hao, #Hdd, Hpath, Hres, Hcp, Htok⟩
  obtain ⟨hdir, hia, hca, hsp⟩ := hpa
  ihave %hrb : ⌜ReceiptBoundLe GF (2 ^ 62)⌝ $$ [Hao]
  · iunfold WalFs.walAreaOk at Hao
    icases Hao with ⟨-, -, -, %h, -⟩
    ipureintro; exact h
  rw [← hdir]
  have hf := a.fits
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := createPaths hia hf
  ihave %hl := ownSlice_len mp _ _ $$ Hmp
  have hmdne : walMetaEnc id cid ≠ [] := by rw [walMetaEnc_bytes]; simp
  have hmdlen : (walMetaEnc id cid).length < 2 ^ 41 := by
    rw [walMetaEnc_bytes]
    have h1 := varintEnc_length_w64 (uint.nat id) id.isLt
    have h2 := varintEnc_length_w64 (uint.nat cid) cid.isLt
    simp only [List.length_append, List.length_singleton]
    omega
  have hmp : mp ≠ slice.nil := by
    intro e
    subst e
    have h0 : (walMetaEnc id cid).length = 0 := by rw [hl.1]; rfl
    exact hmdne (List.length_eq_zero_iff.1 h0)
  -- the WAL's name free, at a step
  iapply (wp_notCrashed_acc _ _ rfl)
  iintro Hnc
  icases Hres with (Hres | ⟨%hpf, Hres⟩)
  rotate_left
  · simp only at hpf
    subst hpf
    imod walStore_free a γw i x hia $$ Hsi Hao Hnc Hpin Hhd Hres with ⟨Hnc, Hpin, Hhd, Hres⟩
    imodintro
    iframe Hnc
    ihave #HU := walU_createU a γw i false x id cid Q $$ Hsi
    ihave HE := walU_createEnd a γw id cid Q $$ Hsi
    iapply wp_fupd
    wp_apply (hCr lg a.R a.jr a.r a.dir go!"wal" mp (walMetaEnc id cid) 1
        (createU γw (i, false, false, x) (walMetaEnc id cid) Q) (createQ1 γw (walMetaEnc id cid) Q)
        (createQ2 γw (walMetaEnc id cid) Q) (fun _ => True)
        hia nameOk_wal (by have := hf.1; omega) hca hmp hmdlen hmdne walSrvMr_createOk hp.2 hp5 hp1 hp2 hp3 hp4)
      $$ [Hpath Hres Hcp Htok Hc Hpin Hhd HE] as %wl %err ⟨Hpath, Hres, %he, %j, HQ, Hwf, -, #Hlen, -, Hpu, Hcp, -⟩
    · iframe Hpath Hres Hcp Htok HE; iframe #
      iunfold createU; iframe Hc Hpin Hhd
    ihave Hhdl : WalFs.walHdl a.Sio walSrvP walSrvMr wl a.dir j $$ [Hwf]
    · iunfold WalFs.walHdl; iright; iframe Hwf; ipureintro; exact a.satM
    imod WalFs.walOpenWS_alloc a.Sio walSrvP walSrvMr wl a.dir ⊤ j $$ Hhdl with ⟨%γ, Hws, %hγ⟩
    iunfold createQ2 at HQ
    icases HQ with ⟨HQ, %γh, Hq, Hp⟩
    imodintro
    iapply HΦ
    isplitr
    · ipureintro; exact he
    isplitr [HQ]
    rotate_left
    · iexact HQ
    iunfold walHandleU
    iexists ({ toWalA := a, inj := inj, w := wl, γ := γ, md := walMetaEnc id cid, γh := γh } : WalH GF)
    isplitr
    · ipureintro; exact ⟨rfl, hp.1, hia, hca⟩
    isplitl [Hws]
    · iunfold storage.walOpen
      simp only
      rw [hγ]
      iframe Hws Hlen Hao
    isplitl [Hpu]
    · iunfold walPurgeRight; iexact Hpu
    iframe Hpath Hres Hcp Hsi
    isplitr [Hq Hp]
    · iunfold walAreaKeepU
      iframe Hai
      ipureintro; exact ⟨hp.1, hp.2, ⟨hia, hca, hsp⟩, hrb⟩
    iunfold handQ
    simp only
    rw [hγ]
    iframe Hq Hp
  · imodintro
    iframe Hnc
    ihave #HU := walU_createU a γw i p x id cid Q $$ Hsi
    ihave HE := walU_createEnd a γw id cid Q $$ Hsi
    iapply wp_fupd
    wp_apply (hCr lg a.R a.jr a.r a.dir go!"wal" mp (walMetaEnc id cid) 1
        (createU γw (i, p, false, x) (walMetaEnc id cid) Q) (createQ1 γw (walMetaEnc id cid) Q)
        (createQ2 γw (walMetaEnc id cid) Q) (fun _ => True)
        hia nameOk_wal (by have := hf.1; omega) hca hmp hmdlen hmdne walSrvMr_createOk hp.2 hp5 hp1 hp2 hp3 hp4)
      $$ [Hpath Hres Hcp Htok Hc Hpin Hhd HE] as %wl %err ⟨Hpath, Hres, %he, %j, HQ, Hwf, -, #Hlen, -, Hpu, Hcp, -⟩
    · iframe Hpath Hres Hcp Htok HE; iframe #
      iunfold createU; iframe Hc Hpin Hhd
    ihave Hhdl : WalFs.walHdl a.Sio walSrvP walSrvMr wl a.dir j $$ [Hwf]
    · iunfold WalFs.walHdl; iright; iframe Hwf; ipureintro; exact a.satM
    imod WalFs.walOpenWS_alloc a.Sio walSrvP walSrvMr wl a.dir ⊤ j $$ Hhdl with ⟨%γ, Hws, %hγ⟩
    iunfold createQ2 at HQ
    icases HQ with ⟨HQ, %γh, Hq, Hp⟩
    imodintro
    iapply HΦ
    isplitr
    · ipureintro; exact he
    isplitr [HQ]
    rotate_left
    · iexact HQ
    iunfold walHandleU
    iexists ({ toWalA := a, inj := inj, w := wl, γ := γ, md := walMetaEnc id cid, γh := γh } : WalH GF)
    isplitr
    · ipureintro; exact ⟨rfl, hp.1, hia, hca⟩
    isplitl [Hws]
    · iunfold storage.walOpen
      simp only
      rw [hγ]
      iframe Hws Hlen Hao
    isplitl [Hpu]
    · iunfold walPurgeRight; iexact Hpu
    iframe Hpath Hres Hcp Hsi
    isplitr [Hq Hp]
    · iunfold walAreaKeepU
      iframe Hai
      ipureintro; exact ⟨hp.1, hp.2, ⟨hia, hca, hsp⟩, hrb⟩
    iunfold handQ
    simp only
    rw [hγ]
    iframe Hq Hp

end create

end WalU
end Skel
end etcd_dist
end EtcdGrove
end Perennial
