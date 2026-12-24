/- Lean-first (no Rocq counterpart).

**The unborn WAL store's operations** (milestone 1, rows C2-C5 of `notes/crash-dev/obligations.md`; d4 hSC, 2026-12-11):
`wal.Exist`, `wal.Unsaved`, `wal.Discard`, `wal.Create` at the store of `WalU.lean` (`isWalStoreU`, `walSeenU`), from the
WAL package's specs (`Spec/go_etcd_io/etcd/server/v3/storage/wal/{Exist,Unsaved,Discard,Create}.lean`, hypotheses here;
the linking module passes their `wp_proof`s). Each is stated over the store's own predicates at the member's WAL
directory (`cfg.DedicatedWALDir' = ℓ.dir`), the shape of the skeleton's `walU.*.spec` (`skel/Specs/BootOps.lean`).

Defs tier: every callee spec is a hypothesis. -/
module

public import Spec.errors.ErrOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalU
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Exist
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Unsaved
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Discard
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Create
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.AreaFreeAbsent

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


/-- The store's invariant is in the WAL's update mask. -/
theorem walStoreUN_sub_walAuMask : (↑walStoreUN : CoPset) ⊆ WalFs.walAuMask := by
  have h1 : (↑walStoreUN : CoPset) ## ↑Fs.osN := ndot_ne_disjoint nroot (by decide)
  have h2 : (↑walStoreUN : CoPset) ## ↑Fs.osShN := ndot_ne_disjoint nroot (by decide)
  have h3 : (↑walStoreUN : CoPset) ## ↑WalFs.walN := ndot_ne_disjoint nroot (by decide)
  intro p hp
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h1 p ⟨hp, hn⟩⟩, fun hn => h2 p ⟨hp, hn⟩⟩,
    fun hn => h3 p ⟨hp, hn⟩⟩

theorem nameOk_wal : NameOk go!"wal" := by unfold NameOk; decide

section view
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The torn blank WAL's view** (G1; I-W, I-F): the files' durable state at the pinned incarnation `i`, nothing
written (`walNoWriteD`), of metadata `md`, named once the pin's `x` is set (`walFilesKN`); the files back from the same
state. -/
theorem walTornRun_view (a : WalA GF) (i : Nat) (x : Option (List w8)) (md : List w8) :
    walTornRun a i x md ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗
        ⌜walNoWriteD d ∧ d.metadata = md ∧ (x.isSome = true → d.named = true)⌝ ∗ WalFs.walPreLone a.W a.dir ∗
        (WalFs.walDiskAtI a.dir i d -∗ walTornRun a i x md))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro HT
  iunfold walTornRun at HT
  icases HT with ⟨%σ, %id, %cid, %hmd, (⟨%hx, HZ⟩ | HN), #Hl⟩
  · iunfold Robust.walFilesZ at HZ
    icases HZ with ⟨%Hs, HK, %hz⟩
    iunfold walFilesK at HK
    icases HK with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hf
    have hnz : WalFs.walNzH d.H = [] :=
      Robust.walNzH_of_srvHist (by rw [hf.1.1]; exact hz)
    iexists d
    iframe Hd
    isplitr
    · ipureintro
      refine ⟨⟨hnz, hf.2.1, ⟨id, cid, hf.1.2.2.2.2.2.1⟩, hf.1.2.2.2.2.2.2.1, hf.2.2⟩,
        hf.1.2.2.2.2.2.1.trans hmd.symm, fun h => by rw [hx] at h; cases h⟩
    iframe Hl
    iintro Hd
    iunfold walTornRun
    iexists σ, id, cid
    iframe Hl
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
      ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]; exact hf
    ipureintro; exact hz
  · iunfold Robust.walFilesKN at HN
    icases HN with ⟨%d, %Hs, Hd, #Hn, #Hsy, %hf⟩
    have hnz : WalFs.walNzH d.H = [] :=
      Robust.walNzH_of_srvHist (by rw [hf.1.1]; exact hf.2.2.2.2)
    iexists d
    iframe Hd
    isplitr
    · ipureintro
      refine ⟨⟨hnz, hf.2.1, ⟨id, cid, hf.1.2.2.2.2.2.1⟩, hf.1.2.2.2.2.2.2.1, hf.2.2.1⟩,
        hf.1.2.2.2.2.2.1.trans hmd.symm, fun _ => hf.2.2.2.1⟩
    iframe Hl
    iintro Hd
    iunfold walTornRun
    iexists σ, id, cid
    iframe Hl
    isplitr
    · ipureintro; exact hmd
    iright
    iunfold Robust.walFilesKN
    iexists d, Hs
    iframe Hd Hn Hsy
    ipureintro; exact hf

/-- **The view of a store not handed** (`Exist`'s and `Unsaved`'s updates): the directory at the pinned incarnation
`i` holds `o`, present as pinned (`p`), nothing written (`walNoWriteD`, G1); clean and blank when the representation
says so (its clean arms), else (G1: the torn blank WAL, or the unnamed one a dirty `Discard` left) nothing; the
representation back from the same view. -/
theorem walRunRep_view (a : WalA GF) (i : Nat) (p : Bool) (x : Option (List w8))
    (w : Perennial.EtcdGrove.Robust.WalAbs) :
    walRunRep a i p (none : HandV) x w ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ o : Option WalDur, WalFs.walDirIsI a.dir i o ∗
        ⌜o.isSome = p ∧ (∀ d, o = some d → walNoWriteD d) ∧
          (walIsMade w = true → x.isSome = true → ∀ d, o = some d → d.named = true)⌝ ∗
        (⌜o = none⌝ ∨ (WalFs.walCleanI a.dir i ∗ ⌜∀ d, o = some d → walNoSaveD d⌝) ∨ WalFs.walPreLone a.W a.dir) ∗
        (WalFs.walDirIsI a.dir i o -∗ walRunRep a i p (none : HandV) x w))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRunRep]
    iintro ⟨%o, Hd, %ho, Hcl⟩
    iexists o
    iframe Hd
    isplitr
    · ipureintro; exact ⟨ho.2.1, ho.1, fun h => by cases h⟩
    icases Hcl with (%hn | ⟨#Hcl, #Hz, %hs⟩ | ⟨%hu, #Hl⟩)
    · isplitr
      · ileft; ipureintro; exact hn
      iintro Hd
      iexists o
      iframe Hd
      isplitr
      · ipureintro; exact ho
      ileft; ipureintro; exact hn
    · isplitr
      · iright; ileft; iframe Hcl; ipureintro; exact hs
      iintro Hd
      iexists o
      iframe Hd
      isplitr
      · ipureintro; exact ho
      iright; ileft; iframe Hcl Hz; ipureintro; exact hs
    · isplitr
      · iright; iright; iexact Hl
      iintro Hd
      iexists o
      iframe Hd
      isplitr
      · ipureintro; exact ho
      iright; iright; iframe Hl; ipureintro; exact hu
  · simp only [walRunRep]
    iintro ⟨%hm, (⟨-, (⟨%d, Hd, #Hcl, #Hn, %hd⟩ | HT)⟩ | ⟨%h, %hc, -⟩)⟩
    · iexists some d
      iunfold WalFs.walDiskAtI at Hd
      iframe Hd
      isplitr
      · ipureintro
        exact ⟨hm.2 ▸ rfl, fun d' h => by cases h; exact hd.1.toW, fun _ hx d' h => by cases h; exact hd.2.2 hx⟩
      isplitr
      · iright; ileft; iframe Hcl; ipureintro; intro d' h; cases h; exact hd.1
      iintro Hd
      isplitr
      · ipureintro; exact hm
      ileft
      isplitr
      · ipureintro; trivial
      ileft
      iexists d
      iunfold WalFs.walDiskAtI
      iframe Hd Hcl Hn
      ipureintro; exact hd
    · icases walTornRun_view a i x md $$ HT with ⟨%d, Hd, %hd, #Hl, Hback⟩
      iexists some d
      iunfold WalFs.walDiskAtI at Hd
      iframe Hd
      isplitr
      · ipureintro
        exact ⟨hm.2 ▸ rfl, fun d' h => by cases h; exact hd.1, fun _ hx d' h => by cases h; exact hd.2.2 hx⟩
      isplitr
      · iright; iright; iexact Hl
      iintro Hd
      isplitr
      · ipureintro; exact hm
      ileft
      isplitr
      · ipureintro; trivial
      iright
      iapply Hback
      iunfold WalFs.walDiskAtI
      iexact Hd
    · cases hc
  · simp only [walRunRep]
    iintro H; iexfalso; iexact H

end view

/-! ## The store's view update (`Exist`'s and `Unsaved`'s) -/

section viewau
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- What a read's update gives back: the pin and the handed bit's halves, and the view's facts. -/
def viewQ (a : WalA GF) (γw : GName) (i : Nat) (p m : Bool) (x : Option (List w8)) (o : Option WalDur) :
    IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop((⌜o = none⌝ ∨ WalFs.walCleanI a.dir i ∨ WalFs.walPreLone a.W a.dir) ∗ ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (i, p, m, x) ∗
    ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half (none : HandV) ∗ ⌜o.isSome = p ∧ (∀ d, o = some d → walNoWriteD d) ∧
      (m = true → x.isSome = true → ∀ d, o = some d → d.named = true)⌝)

/-- **A read's update served by the store** (I-F; the crash-aware shape of `wal.Exist.spec`/`wal.Unsaved.spec`): at
the pinned incarnation `i`, the view is the representation's (`walRunRep_view`, the store not handed), unchanged. -/
theorem walStore_viewAU (a : WalA GF) (γw : GName) (i : Nat) (p m : Bool) (x : Option (List w8)) :
    storeInv a γw -∗ ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (i, p, m, x) -∗
      ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half (none : HandV) -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI a.dir i o }> @ WalFs.walAuMask, ∅
          <{ WalFs.walDirIsI a.dir i o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ viewQ a γw i p m x o }>)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hsi Hpin Hhd Hnc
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
  · iexfalso; iapply storeLent_none _ _ $$ HL Hhd
  iunfold storeCore at Hb
  icases Hb with ⟨%w, %i', %p', %c, %x', Hw, Hrep, Hct, Hs, Hc, %hc⟩
  icases ghostVar_agree (auxUOf γw).1 _ _ _ _ $$ Hpin Hs with %he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, hm, rfl⟩ := he
  subst hm
  icases ghostVar_agree (auxOf γw).2.2.1 _ _ _ _ $$ Hhd Hc with %he
  subst he
  icases walRunRep_view a i p x w $$ Hrep with ⟨%o, Hd, %ho, #Hcl, Hback⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hmc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists o
  iframe Hd
  isplit
  · iintro Hd
    imod Hmc with -
    ihave Hrep := Hback $$ Hd
    imod Hclose $$ [Hw Hrep Hct Hs Hc Hl] with -
    · inext; ileft
      iunfold storeBody; ileft
      isplitr [Hl]
      · iunfold storeCore
        iexists w, i, p, (none : HandV), x
        iframe Hw Hrep Hct Hs Hc
        ipureintro; exact hc
      · iexact Hl
    imodintro
    iframe Hnc Hpin Hhd
  · iintro Hd
    imod Hmc with -
    ihave Hrep := Hback $$ Hd
    imod Hclose $$ [Hw Hrep Hct Hs Hc Hl] with -
    · inext; ileft
      iunfold storeBody; ileft
      isplitr [Hl]
      · iunfold storeCore
        iexists w, i, p, (none : HandV), x
        iframe Hw Hrep Hct Hs Hc
        ipureintro; exact hc
      · iexact Hl
    imodintro
    iframe Hnc
    iunfold viewQ
    iframe Hpin Hhd
    isplitr
    · icases Hcl with (%hn | ⟨#Hc, -⟩ | #Hl)
      · ileft; ipureintro; exact hn
      · iright; ileft; iexact Hc
      · iright; iright; iexact Hl
    ipureintro; exact ho

end viewau

section raise
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `walN` is outside the store's invariant. -/
theorem walN_sub_notStore : (↑WalFs.walN : CoPset) ⊆ (⊤ : CoPset) \ ↑walStoreUN := by
  have h : (↑walStoreUN : CoPset) ## ↑WalFs.walN := ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h q ⟨hn, hq⟩⟩

/-- **`Exist`'s probe** (finding 3): at a created state, the store's view of the WAL is raised to named
(`walDirIsI_raiseNamed`, from the durable name), and the pin's `x` set, which records it; so `Exist`'s `false` (an
unnamed view, `wal.ExistFalseOk`) refutes the created state. -/
theorem walStore_raise (a : WalA GF) (γw : GName) (i : Nat) (p m : Bool) (x : Option (List w8)) :
    storeInv a γw -∗ Perennial.EtcdGrove.Robust.walAreaInv a -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (i, p, m, x) -∗
      ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half (none : HandV) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ∃ x' : Option (List w8), ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (i, p, m, x') ∗
        ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half (none : HandV) ∗ ⌜m = true → p = true ∧ x'.isSome = true⌝ := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hsi #Hai Hnc Hpin Hhd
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
  subst hm
  icases ghostVar_agree (auxOf γw).2.2.1 _ _ _ _ $$ Hhd Hhs with %he
  subst he
  rcases w with _ | ⟨md, _ | ⟨c', H⟩, k⟩
  · imod Hclose $$ [Hw Hrep Hct Hs Hhs Hl] with -
    · inext; ileft
      iunfold storeBody; ileft
      isplitr [Hl]
      · iunfold storeCore
        iexists Perennial.EtcdGrove.Robust.WalAbs.none, i, p, (none : HandV), x
        iframe Hw Hrep Hct Hs Hhs
        ipureintro; exact hc
      · iexact Hl
    imodintro
    iframe Hnc
    iexists x
    iframe Hpin Hhd
    ipureintro; intro h; cases h
  · irevert Hrep
    simp only [walRunRep]
    iintro ⟨%hk, (⟨-, (⟨%d, Hd, #Hcl, #Hn, %hd⟩ | HT)⟩ | ⟨%h, %hc', -⟩)⟩
    rotate_left
    · -- (G1) the torn blank WAL: its view raised from the files' durable name (`walFilesK_raise`)
      obtain ⟨rfl, rfl⟩ := hk
      iunfold walTornRun at HT
      icases HT with ⟨%σ, %id, %cid, %hmd, HT, #Hlo⟩
      ihave HZ : Robust.walFilesZ a id cid i σ $$ [HT]
      · icases HT with (⟨-, HZ⟩ | HN)
        · iexact HZ
        · iapply Robust.walFilesKN_K; iexact HN
      imod Robust.walFilesK_raise a id cid i σ ((⊤ : CoPset) \ ↑walStoreUN) walN_sub_notStore
        $$ [Hai Hnc HZ] with ⟨Hnc, HN⟩
      · iframe Hai Hnc HZ
      imod ghostVar_update_halves (GF := GF)
          ((i, true, true, some []) : Nat × Bool × Bool × Option (List w8)) (auxUOf γw).1 _ _ $$ Hpin Hs
        with ⟨Hpin, Hs⟩
      imod Hclose $$ [Hw HN Hct Hs Hhs Hl] with -
      · inext; ileft
        iunfold storeBody; ileft
        isplitr [Hl]
        · iunfold storeCore
          iexists Perennial.EtcdGrove.Robust.WalAbs.made md [] 0, i, true, (none : HandV), some ([] : List w8)
          iframe Hw Hct Hhs
          isplitl [HN]
          · simp only [walRunRep]
            isplitr
            · ipureintro; simp
            ileft
            isplitr
            · ipureintro; trivial
            iright
            iunfold walTornRun
            iexists σ, id, cid
            iframe Hlo
            isplitr
            · ipureintro; exact hmd
            iright; iexact HN
          isplitl [Hs]
          · rw [show walIsMade (Perennial.EtcdGrove.Robust.WalAbs.made md [] 0) = true from rfl]; iexact Hs
          ipureintro; exact hc
        · iexact Hl
      imodintro
      iframe Hnc
      iexists some ([] : List w8)
      iframe Hhd
      isplitl [Hpin]
      · rw [show walIsMade (Perennial.EtcdGrove.Robust.WalAbs.made md [] 0) = true from rfl]; iexact Hpin
      ipureintro; intro _; exact ⟨rfl, rfl⟩
    · cases hc'
    obtain ⟨rfl, rfl⟩ := hk
    iunfold Perennial.EtcdGrove.Robust.walAreaInv at Hai
    icases Hai with ⟨#Hinv, -, -⟩
    iunfold WalFs.walDiskAtI at Hd
    imod WalFs.walDirIsI_raiseNamed (L := hG.goose_localGS) walCodec walSrvMr a.R a.jr a.r ((⊤ : CoPset) \ ↑walStoreUN)
      walN_sub_notStore a.dir i d $$ Hinv Hnc Hn Hd with ⟨Hnc, Hd⟩
    imod ghostVar_update_halves (GF := GF)
        ((i, true, true, some []) : Nat × Bool × Bool × Option (List w8)) (auxUOf γw).1 _ _ $$ Hpin Hs
      with ⟨Hpin, Hs⟩
    imod Hclose $$ [Hw Hd Hct Hs Hhs Hl] with -
    · inext; ileft
      iunfold storeBody; ileft
      isplitr [Hl]
      · iunfold storeCore
        iexists Perennial.EtcdGrove.Robust.WalAbs.made md [] 0, i, true, (none : HandV), some ([] : List w8)
        iframe Hw Hct Hhs
        isplitl [Hd]
        · simp only [walRunRep]
          isplitr
          · ipureintro; simp
          ileft
          isplitr
          · ipureintro; trivial
          ileft
          iexists { d with named := true }
          iunfold WalFs.walDiskAtI
          iframe Hd Hcl Hn
          ipureintro; exact ⟨hd.1, hd.2.1, fun _ => rfl⟩
        isplitl [Hs]
        · rw [show walIsMade (Perennial.EtcdGrove.Robust.WalAbs.made md [] 0) = true from rfl]; iexact Hs
        ipureintro; exact hc
      · iexact Hl
    imodintro
    iframe Hnc
    iexists some ([] : List w8)
    iframe Hhd
    isplitl [Hpin]
    · rw [show walIsMade (Perennial.EtcdGrove.Robust.WalAbs.made md [] 0) = true from rfl]; iexact Hpin
    ipureintro; intro _; exact ⟨rfl, rfl⟩
  · irevert Hrep
    simp only [walRunRep]
    iintro H; iexfalso; iexact H

end raise

/-! ## `Exist` (C2) -/

section exist
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`wal.Exist(cfg.WALDir())` at the store** (C2; I-F; `bootstrap.go:75`, `wal/util.go` Exist): a read at the pinned
incarnation; `true` means a WAL is there (F3: with no file-system error, `Exist` answers `false` on no WAL), so the pin
says present and the store is `walSeenU`. -/
theorem walU_exist
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.specFree (GF := GF) walCodec walSrvMr)
    (ℓ : WalLoc) (dir : GoString) (hdir : dir = ℓ.dir) (γw : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ walProbeU ℓ γw }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #dir))
    {{ (b : Bool), RET #b; (⌜b = false⌝ ∗ isWalStoreU ℓ γw) ∨ (⌜b = true⌝ ∗ walSeenU ℓ γw) }} := by
  subst hdir
  iintro %Φ ⟨#Hpkg, Hst⟩ HΦ
  iunfold walProbeU at Hst
  icases Hst with ⟨%v, Hat, Hhd⟩
  obtain ⟨i, p, m, x0⟩ := v
  iunfold walStoreAt at Hat
  icases Hat with ⟨%a, %hp, #Hsi, #Hai, Hak, Hpin⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iunfold walAreaFreshAK at Hak
  icases Hak with ⟨%hpa, #Hao, #Hdd, Hpath, Hres, Hcp, Htok⟩
  obtain ⟨hdir, hia, hca, hsp⟩ := hpa
  rw [← hdir]
  iapply (wp_notCrashed_acc _ _ rfl)
  iintro Hnc
  imod walStore_raise a γw i p m x0 $$ Hsi Hai Hnc Hpin Hhd with ⟨Hnc, %x, Hpin, Hhd, %hx⟩
  imodintro
  iframe Hnc
  ihave Hau := walStore_viewAU a γw i p m x $$ Hsi Hpin Hhd
  wp_apply (hEx a.R a.jr a.r a.dir go!"wal" (1 : Qp) (viewQ a γw i p m x) i hia nameOk_wal)
    $$ [Hpath Hres Hcp Htok Hau] as %b ⟨Hpath, Hres2, Hcp, Htok, %o, HQ, %hb, %hnb⟩
  · iframe; iframe #
  iunfold viewQ at HQ
  icases HQ with ⟨-, Hpin, Hhd, %ho⟩
  iapply HΦ
  cases b with
  | false =>
    have hm : m = false := by
      cases m with
      | false => rfl
      | true =>
        obtain ⟨hpt, hxs⟩ := hx rfl
        obtain ⟨d, rfl⟩ : ∃ d, o = some d := Option.isSome_iff_exists.1 (ho.1.trans hpt)
        rcases hb rfl with h | ⟨d', h, -, hn⟩
        · cases h
        · cases h
          have := ho.2.2 rfl hxs _ rfl
          rw [hn] at this; cases this
    subst hm
    icases Hres2 with (⟨%hc, -⟩ | ⟨-, Hres⟩)
    · cases hc
    ileft
    isplitr
    · ipureintro; rfl
    iunfold isWalStoreU
    iexists i, p, x
    iframe Hhd
    iunfold walStoreAtF
    iexists a
    iframe Hsi Hai Hpin
    isplitr
    · ipureintro; exact hp
    iunfold walAreaFreshAKF
    iframe Hpath Hcp Htok Hao Hdd
    isplitr
    · ipureintro; exact ⟨hdir, hia, hca, hsp⟩
    ileft; iexact Hres
  | true =>
    have hfe : Fs.FsNoErrAt a.dir := by
      have hf := a.fits
      exact ⟨Fs.FsNoErr.on hp.2, ⟨by have := hf.1; omega, hf.2⟩⟩
    have hpt : p = true := by
      rw [← ho.1]
      cases o with
      | none => exact absurd (hnb rfl hfe) (by decide)
      | some _ => rfl
    subst hpt
    icases Hres2 with (⟨-, Hres⟩ | ⟨%hc, -⟩)
    rotate_left
    · cases hc
    iright
    isplitr
    · ipureintro; rfl
    iunfold walSeenU
    iexists i, m, x
    iframe Hhd
    iunfold walStoreAt
    iexists a
    iframe Hsi Hai Hpin
    isplitr
    · ipureintro; exact hp
    iunfold walAreaFreshAK
    iframe Hpath Hres Hcp Htok Hao Hdd
    ipureintro; exact ⟨hdir, hia, hca, hsp⟩

/-! ## `Unsaved` (C3) -/

/-- **`wal.Unsaved(cfg.Logger, cfg.WALDir())` at the store after `Exist`'s `true`** (C3; I-F; `bootstrap.go:89`,
`unsaved.go`): a read, the store unchanged. The pinned WAL is there and wrote nothing (`walNoWriteD`), so with no
file-system error (F3) `Unsaved` answers `(true, nil)` unless the incarnation is recorded torn or hard-stopped
(`wal.Unsaved.spec`'s F12 (D1) clause, which needs no clean token; G1: the torn blank WAL has none): then the store is
`walHardU`, with that witness. -/
theorem walU_unsaved
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (ℓ : WalLoc) (dir : GoString) (hdir : dir = ℓ.dir) (lg : Loc) (γw : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗ walSeenU ℓ γw }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #lg)) (Val #dir))
    {{ (b : Bool) (err : GoInterface), RET (PairV #b #err);
        (⌜b = true ∧ err = GoInterface.nil⌝ ∗ walSeenU ℓ γw) ∨
        (⌜¬ (b = true ∧ err = GoInterface.nil)⌝ ∗ walHardU ℓ γw) }} := by
  subst hdir
  iintro %Φ ⟨#Hpkg, #Hz, Hst⟩ HΦ
  iunfold walSeenU at Hst
  icases Hst with ⟨%i, %m, %x, Hat, Hhd⟩
  iunfold walStoreAt at Hat
  icases Hat with ⟨%a, %hp, #Hsi, #Hai, Hak, Hpin⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iunfold walAreaFreshAK at Hak
  icases Hak with ⟨%hpa, #Hao, #Hdd, Hpath, Hres, Hcp, Htok⟩
  obtain ⟨hdir, hia, hca, hsp⟩ := hpa
  rw [← hdir]
  ihave Hau := walStore_viewAU a γw i true m x $$ Hsi Hpin Hhd
  wp_apply (hUn lg a.R a.jr a.r a.dir go!"wal" (1 : Qp) (viewQ a γw i true m x) i false hia nameOk_wal hca a.fits)
    $$ [Hpath Hres Hcp Htok Hau] as %b %err ⟨Hpath, Hres, Hcp, Htok, %o, HQ, %hbt, -, Hf12, -⟩
  · iframe; iframe #
    all_goals (try simp only [Bool.false_eq_true, ↓reduceIte])
    all_goals (try iempintro)
  iunfold viewQ at HQ
  icases HQ with ⟨#Hv, Hpin, Hhd, %ho⟩
  have hd : ∃ d : WalDur, o = some d ∧ WalFs.walNzH d.H = [] ∧ d.cut = 0 ∧ d.pur = 0 := by
    obtain ⟨hs, hns, -⟩ := ho
    cases o with
    | none => simp at hs
    | some d =>
      obtain ⟨hH, hc, -, -, hpu⟩ := hns d rfl
      exact ⟨d, rfl, hH, hc, hpu⟩
  iapply HΦ
  by_cases hok : b = true ∧ err = GoInterface.nil
  · ileft
    isplitr
    · ipureintro; exact hok
    iunfold walSeenU
    iexists i, m, x
    iframe Hhd
    iunfold walStoreAt
    iexists a
    iframe Hsi Hai Hpin
    isplitr
    · ipureintro; exact hp
    iunfold walAreaFreshAK
    iframe Hpath Hres Hcp Htok Hao Hdd
    ipureintro; exact ⟨hdir, hia, hca, hsp⟩
  · have hbe : b = false ∨ err ≠ GoInterface.nil := by
      cases b
      · exact .inl rfl
      · exact .inr fun he => hok ⟨rfl, he⟩
    iright
    isplitr
    · ipureintro; exact hok
    iunfold walHardU
    iexists a, i, m, x
    iframe Hsi Hai Hpin Hhd
    isplitr
    · ipureintro; exact hp
    isplitl [Hpath Hres Hcp Htok]
    · iunfold walAreaFreshAK
      iframe Hpath Hres Hcp Htok Hao Hdd
      ipureintro; exact ⟨hdir, hia, hca, hsp⟩
    isplitl [Hf12]
    · icases Hf12 with (%h | #Ht | #Hh | %hfs)
      · exact absurd ⟨hbe, hd⟩ h
      · ileft; iexact Ht
      · iright; iexact Hh
      · exact absurd (Fs.FsNoErr.on hp.2) hfs
    -- (W02) the torn witness carries the pre-crash histories' shape: a clean incarnation is never torn
    -- (`walCleanI_not_torn`), the torn and unnamed arms hold `walPreLone` (`walRunRep_view`)
    iintro !> #Ht
    icases Hv with (%hn | #Hc | #Hl)
    · obtain ⟨d, hd1, -⟩ := hd
      rw [hd1] at hn; cases hn
    · icases WalFs.walCleanI_not_torn a.dir i $$ Hc with #Hnt
      iexfalso; iapply Hnt; iexact Ht
    · iexact Hl

end exist

/-! ## `Discard` (C4) -/

section paths
variable [GooseExts]

/-- **`wal.Discard`'s temporary directory fits** (copied from `robust/WalFreshDiscard.lean`'s `pathFits_walTmp`). -/
theorem pathFits_walTmp' {r dir : GoString} (hin : WalFs.InArea r dir go!"wal") (hf : Fs.DirFits dir) :
    Fs.PathFits (dir ++ go!".tmp") := by
  have e1 : dir = Fs.child r go!"wal" := by rw [hin.2]; simp [Fs.child]; rfl
  have e2 : dir ++ go!".tmp" = Fs.child r (go!"wal" ++ go!".tmp") := by rw [e1]; simp [Fs.child]
  have hw : Fs.WinOk r := fun q hq hl =>
    hf.2 q (hq.trans (by rw [e1]; exact (List.prefix_append _ _).isInfix)) hl
  have hb : (go!"wal" ++ go!".tmp").length = 7 := by rfl
  have hl := hf.1
  rw [e1] at hl
  simp only [Fs.child, List.length_append, List.length_cons] at hl
  have hw3 : (go!"wal").length = 3 := by rfl
  rw [e2]
  exact Fs.pathFits_child hw (by omega) (by omega)

end paths

section discard
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The client's update of `walU.Discard.spec` (`w ↦ none`) at the store's client mask. -/
abbrev discU (γw : GName) (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) : IProp GF :=
  Fs.osAUncX (L := hG.goose_localGS) (fun w => walAbsU (GF := GF) γw (1 : Qp).half w)
    (fun _ _ => walAbsU (GF := GF) γw (1 : Qp).half .none) Q (WalFs.walAuMask \ ↑walStoreUN)

/-- What `Discard`'s first update gives: the client's result, the pin at the renamed WAL, the handed bit clear. -/
def discQ1 (γw : GName) (i : Nat) (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) : IProp GF :=
  iprop((∃ w, Q w ()) ∗ ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (i + 1, true, false, (none : Option (List w8))) ∗
    ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half (none : HandV))

/-- What `Discard`'s second update gives: the client's result, the pin at no WAL, the handed bit clear. -/
def discQ2 (γw : GName) (i : Nat) (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) : IProp GF :=
  iprop((∃ w, Q w ()) ∗ ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (i + 2, false, false, (none : Option (List w8))) ∗
    ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half (none : HandV))

/-- **`Discard`'s first update on the store** (`wal.Discard.spec`'s `AU₁`, at the rename `unsaved.go:114`; I-F): the
pinned present WAL at `i` renamed away, unnamed at `i + 1`, clean by the update's wand; the client's update `w ↦ none`
committed there (F1: abstract `none` admits the unnamed WAL a crash may keep). -/
theorem walU_discAU1 (a : WalA GF) (γw : GName) (i : Nat) (m : Bool) (x : Option (List w8))
    (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) :
    storeInv a γw -∗ discU γw Q -∗ ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (i, true, m, x) -∗
      ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half (none : HandV) -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       Fs.osAUncX (L := hG.goose_localGS) (fun d : WalDur => WalFs.walDiskAtI a.dir i d)
        (fun d (_ : Unit) => iprop(WalFs.walDiskAtI a.dir (i + 1) { d with named := false } ∗
          □ (WalFs.walCleanI a.dir i -∗ WalFs.walCleanI a.dir (i + 1))))
        (fun _ _ => discQ1 γw i Q) WalFs.walAuMask) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hsi Hc Hpin Hhd
  iapply Fs.osAUncX_coiter _ _ _ iprop(discU γw Q ∗ ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (i, true, m, x) ∗
      ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half (none : HandV)) WalFs.walAuMask $$ [] [Hc Hpin Hhd]
  rotate_left
  · iframe Hc Hpin Hhd
  iintro !> ⟨Hc, Hpin, Hhd⟩
  unfold Fs.osAUncXPre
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
  icases walRunRep_view a i true x w $$ Hrep with ⟨%o, Hd, %ho, #Hcl, Hback⟩
  obtain ⟨d, rfl⟩ : ∃ d, o = some d := Option.isSome_iff_exists.1 ho.1
  icases Hcl with (%hn | #Hcl)
  · cases hn
  ihave Hacc := Fs.osAUncX_unfold _ _ _ _ $$ Hc
  unfold Fs.osAUncXPre
  imod Hacc $$ Hnc with ⟨%x0, Hα, Hnc, Hccl⟩
  ihave %ex := walAbsU_agree γw _ x0 _ w $$ Hα Hw
  subst ex
  imodintro
  iexists d
  iframe Hnc
  isplitl [Hd]
  · iunfold WalFs.walDiskAtI; iexact Hd
  isplit
  · -- abort
    iintro Hd
    icases Hccl with ⟨Hab, -⟩
    imod Hab $$ Hα with Hc
    ihave Hrep := Hback $$ [Hd]
    · iunfold WalFs.walDiskAtI at Hd; iexact Hd
    imod Hclose $$ [Hw Hrep Hct Hs Hhs Hl] with -
    · inext; ileft
      iunfold storeBody; ileft
      isplitr [Hl]
      · iunfold storeCore
        iexists x0, i, true, (none : HandV), x
        iframe Hw Hrep Hct Hs Hhs
        ipureintro; exact hc
      · iexact Hl
    imodintro
    isplitl [Hc]
    · iexact Hc
    iframe Hpin Hhd
  · -- commit: the rename
    iintro %u ⟨Hd, #Hwc⟩
    iunfold walAbsU at Hα Hw
    imod ghostVar_update_halves (GF := GF) Perennial.EtcdGrove.Robust.WalAbs.none γw _ _ $$ Hα Hw with ⟨Hα, Hw⟩
    imod ghostVar_update_halves (GF := GF) ((i + 1, true, false, none) : Nat × Bool × Bool × Option (List w8)) (auxUOf γw).1 _ _ $$ Hpin Hs
      with ⟨Hpin, Hs⟩
    icases Hccl with ⟨-, Hco⟩
    imod Hco $$ %u [Hα] with HQ
    · iunfold walAbsU; iexact Hα
    imod Hclose $$ [Hw Hd Hct Hs Hhs Hl] with -
    · inext; ileft
      iunfold storeBody; ileft
      isplitr [Hl]
      · iunfold storeCore
        iexists Perennial.EtcdGrove.Robust.WalAbs.none, i + 1, true, (none : HandV), (none : Option (List w8))
        iframe Hct Hhs
        isplitl [Hw]
        · iunfold walAbsU; iexact Hw
        isplitl [Hd]
        · simp only [walRunRep]
          iexists some { d with named := false }
          iunfold WalFs.walDiskAtI at Hd
          iframe Hd
          isplitr
          · ipureintro
            refine ⟨fun d' hd' => ?_, rfl, fun _ h => by cases h⟩
            cases hd'
            obtain ⟨h1, h2, h3, h4, h5⟩ := ho.2.1 d rfl
            exact ⟨h1, h2, h3, h4, h5⟩
          icases Hcl with (⟨#Hcl, %hs⟩ | #Hlo)
          · -- clean content: the renamed WAL clean too
            ihave #Hcl1 := Hwc $$ Hcl
            iright; ileft; iframe Hcl1
            isplitr
            · ileft; ipureintro; first | rfl | trivial
            ipureintro; intro d' hd'; cases hd'
            obtain ⟨h1, h2, h3, h4, h5⟩ := hs d rfl
            exact ⟨h1, h2, h3, h4, h5⟩
          · -- (G1) torn content: the renamed WAL unnamed, not known clean
            iright; iright; iframe Hlo
            ipureintro; exact ⟨trivial, fun d' hd' => by cases hd'; rfl⟩
        isplitl [Hs]
        · rw [show walIsMade Perennial.EtcdGrove.Robust.WalAbs.none = false from rfl]; iexact Hs
        ipureintro; intro _ h; cases h
      · iexact Hl
    imodintro
    iunfold discQ1
    isplitl [HQ]
    · iexists x0; iexact HQ
    isplitl [Hpin]
    · iexact Hpin
    iexact Hhd

/-- **`Discard`'s second update on the store** (`wal.Discard.spec`'s `AU₂`, crash-aware, at the parent's fsync
`unsaved.go:117`): from the first's result (the pin at the unnamed WAL, the state `none`), no WAL at `i + 2`; the store's
pin there, absent. -/
theorem walU_discAU2 (a : WalA GF) (γw : GName) (i : Nat)
    (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) :
    storeInv a γw -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(∀ d : WalDur, (fun _ => discQ1 γw i Q) d -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ d' : WalDur, WalFs.walDiskAtI a.dir (i + 1) d' }> @ WalFs.walAuMask, ∅
          <{ WalFs.walAbsentI a.dir (i + 2), COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
            discQ2 γw i Q }>)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hsi %d0 HQ1 Hnc
  iunfold discQ1 at HQ1
  icases HQ1 with ⟨HQ, Hpin, Hhd⟩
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
  · iexfalso; iapply storeLent_none _ _ $$ HL Hhd
  iunfold storeCore at Hb
  icases Hb with ⟨%w, %i', %p', %c, %x', Hw, Hrep, Hct, Hs, Hhs, %hc⟩
  icases ghostVar_agree (auxUOf γw).1 _ _ _ _ $$ Hpin Hs with %he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, hm, rfl⟩ := he
  have hw : w = .none := by
    cases w with
    | none => rfl
    | made _ _ _ => simp [walIsMade] at hm
  subst hw
  icases ghostVar_agree (auxOf γw).2.2.1 _ _ _ _ $$ Hhd Hhs with %he
  subst he
  icases walRunRep_view a (i + 1) true none .none $$ Hrep with ⟨%o, Hd, %ho, #Hcl, Hback⟩
  obtain ⟨d, rfl⟩ : ∃ d, o = some d := Option.isSome_iff_exists.1 ho.1
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hmc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists d
  isplitl [Hd]
  · iunfold WalFs.walDiskAtI; iexact Hd
  isplit
  · iintro Hd
    imod Hmc with -
    ihave Hrep := Hback $$ [Hd]
    · iunfold WalFs.walDiskAtI at Hd; iexact Hd
    imod Hclose $$ [Hw Hrep Hct Hs Hhs Hl] with -
    · inext; ileft
      iunfold storeBody; ileft
      isplitr [Hl]
      · iunfold storeCore
        iexists Perennial.EtcdGrove.Robust.WalAbs.none, i + 1, true, (none : HandV), (none : Option (List w8))
        iframe Hw Hrep Hct Hs Hhs
        ipureintro; exact hc
      · iexact Hl
    imodintro
    iframe Hnc HQ Hpin Hhd
  · iintro Hd
    imod Hmc with -
    imod ghostVar_update_halves (GF := GF) ((i + 2, false, false, none) : Nat × Bool × Bool × Option (List w8)) (auxUOf γw).1 _ _ $$ Hpin Hs
      with ⟨Hpin, Hs⟩
    imod Hclose $$ [Hw Hd Hct Hs Hhs Hl] with -
    · inext; ileft
      iunfold storeBody; ileft
      isplitr [Hl]
      · iunfold storeCore
        iexists Perennial.EtcdGrove.Robust.WalAbs.none, i + 2, false, (none : HandV), (none : Option (List w8))
        iframe Hw Hct Hhs
        isplitl [Hd]
        · simp only [walRunRep]
          iexists none
          iunfold WalFs.walAbsentI at Hd
          iframe Hd
          isplitr
          · ipureintro; exact ⟨fun d' hd' => (by cases hd'), rfl, fun _ h => by cases h⟩
          ileft; ipureintro; rfl
        isplitl [Hs]
        · rw [show walIsMade Perennial.EtcdGrove.Robust.WalAbs.none = false from rfl]; iexact Hs
        ipureintro; intro _ h; cases h
      · iexact Hl
    imodintro
    iframe Hnc
    iunfold discQ2
    iframe HQ Hhd
    iexact Hpin

/-- `walU_discard` for any predicate of the error (p2-su-err). -/
theorem walU_discardErr (E : GoInterface → IProp GF) [hPE : ∀ e, Persistent (E e)]
    (hDis : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Discard.specErr E (GF := GF) walSrvMr)
    (ℓ : WalLoc) (dir : GoString) (hdir : dir = ℓ.dir) (lg : Loc) (γw : GName)
    (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walSeenU ℓ γw ∗ discU γw Q }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Discard)) (Val #lg)) (Val #dir))
    {{ (err : GoInterface), RET #err;
        (⌜err = GoInterface.nil⌝ ∗ isWalStoreU ℓ γw ∗ ∃ w, Q w ()) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ E err) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ E err ∗ ∃ w, Q w ()) }} := by
  subst hdir
  iintro %Φ ⟨#Hpkg, #Hz, Hst, Hc⟩ HΦ
  iunfold walSeenU at Hst
  icases Hst with ⟨%i, %m, %x, Hat, Hhd⟩
  iunfold walStoreAt at Hat
  icases Hat with ⟨%a, %hp, #Hsi, #Hai, Hak, Hpin⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iunfold walAreaFreshAK at Hak
  icases Hak with ⟨%hpa, #Hao, #Hdd, Hpath, Hres, Hcp, Htok⟩
  obtain ⟨hdir, hia, hca, hsp⟩ := hpa
  rw [← hdir]
  ihave Hau1 := walU_discAU1 a γw i m x Q $$ Hsi Hc Hpin Hhd
  ihave Hau2 := walU_discAU2 a γw i Q $$ Hsi
  have hf := a.fits
  wp_apply (hDis lg a.R a.jr a.r a.dir go!"wal" (1 : Qp) i (fun _ => discQ1 γw i Q) (discQ2 γw i Q)
      hia nameOk_wal (by have := hf.1; omega) hca
      ⟨Fs.FsNoErr.on hp.2, pathFits_walTmp' hia hf, ⟨by have := hf.1; omega, hf.2⟩⟩)
    $$ [Hpath Hres Hcp Htok Hau1 Hau2] as %err ⟨Hpath, Hcp, Hq⟩
  · iframe Hpath Hres Hcp Htok Hau1 Hau2
    iframe #
  iapply HΦ
  icases Hq with (⟨%he, #Hf, -⟩ | ⟨%he, Hres, Htok, HQ2⟩ | ⟨%he, #Hf, %d, HQ1, -⟩)
  · iright; ileft; iframe Hf; ipureintro; exact he
  · ileft
    iunfold discQ2 at HQ2
    icases HQ2 with ⟨HQ, Hpin, Hhd⟩
    iframe HQ
    isplitr
    · ipureintro; exact he
    iunfold isWalStoreU
    iexists i + 2, false, (none : Option (List w8))
    iframe Hhd
    iunfold walStoreAtF
    iexists a
    iframe Hsi Hai Hpin
    isplitr
    · ipureintro; exact hp
    iunfold walAreaFreshAKF
    iframe Hpath Hcp Htok Hao Hdd
    isplitr
    · ipureintro; exact ⟨hdir, hia, hca, hsp⟩
    iright; iframe Hres
    ipureintro; rfl
  · iright; iright
    iunfold discQ1 at HQ1
    icases HQ1 with ⟨HQ, -, -⟩
    iframe Hf HQ
    ipureintro; exact he

/-- **`wal.Discard(cfg.Logger, cfg.WALDir())` at the store after `Exist`'s `true`** (C4; I-F; `bootstrap.go:96`,
`unsaved.go:107-120`): the client's update `w ↦ none` committed at the rename. Three outcomes (the hSC lead's decision
(b), 2026-12-11): success, the store back at no WAL; `RemoveAll(dir.tmp)`'s error, nothing done (the store's handle
lost with the update's frame; the invariant intact); the fsync's error after the rename, the update committed, no
handle (`wal.Discard.spec` loses the area's resources). -/
theorem walU_discard
    (hDis : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Discard.spec (GF := GF) walSrvMr)
    (ℓ : WalLoc) (dir : GoString) (hdir : dir = ℓ.dir) (lg : Loc) (γw : GName)
    (Q : Perennial.EtcdGrove.Robust.WalAbs → Unit → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walSeenU ℓ γw ∗ discU γw Q }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Discard)) (Val #lg)) (Val #dir))
    {{ (err : GoInterface), RET #err;
        (⌜err = GoInterface.nil⌝ ∗ isWalStoreU ℓ γw ∗ ∃ w, Q w ()) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err ∗ ∃ w, Q w ()) }} :=
  walU_discardErr fmtErrorOk hDis ℓ dir hdir lg γw Q

end discard

end WalU
end Skel
end etcd_dist
end EtcdGrove
end Perennial
