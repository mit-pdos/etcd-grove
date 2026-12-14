/-
Additive definitions, lemmas, and specs for the `NewStore` timer-handoff path (Interval 2,
#92 7705340581):
* `preNewImageWit`: fractional `(view, dls, fkd)` witness held by the caller's pre-writer timer
  invariant before `NewStore` builds `writerRes` (covering `OpenBackendIn` through `BatchTx`/
  `Unlock`/`ForceCommit` and `restore()`'s clean read).
* `restoreImageSplitM` & `restoreImageSplitM_of_openOn`: splits `bViewC 1 ∗ fkCl` into
  `preNewImageWit` and `restore()`'s clean half plus the linear reassembly wand.
* `mvcc.api.mvccNameOf` & `TimerSlot.activatePending`: allocates the standard `TimerSlot`
  (`observing`, `live`, `readRule`, retirement wand) directly from `writerInv s γ ∗ writerReg s γ`
  (still pending registration) + `shareTok γ.api quarter ∗ curAt γ (quarter.half.half.half) o`.
* `store.compactLockfree.specQ`, `newStoreHandoff`, `newClientT`, and `NewStore.specT`: additive
  specs for fractional-`shareTok` `compactLockfree` and timer-handoff `NewStore`.

Defs-tier module (no `wp_proof`, zero edits to existing mvcc specs or trusted boundary).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.NewStore
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__compactLockfree
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapTimer
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapLaws
import all Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.RestoreRecs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.NewStoreImage

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section timer_handoff_defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-! ### 1. Fractional pre-writer image witness (`preNewImageWit` and `restoreImageSplitM`) -/

/-- Fractional `(view, dls, fkd)` witness at `1/4` each, held by the caller's pre-writer timer
invariant from backend open until `NewStore` builds `writerRes` inside `restoreDone`. -/
def mvcc.preNewImageWit (d : mvcc.KBReal) (D : backend.Data) : IProp GF :=
  iprop(ghostVar d.γB.view (1 : Qp).half.half (backend.sData d.P D) ∗
        ghostVar d.γB.dls (1 : Qp).half.half (∅ : backend.VData) ∗
        ghostVar d.γB.fkd (1 : Qp).half.half (backend.fkVals D))

instance mvcc.preNewImageWit_timeless (d : mvcc.KBReal) (D : backend.Data) :
    Timeless (mvcc.preNewImageWit (GF := GF) d D) := by
  unfold mvcc.preNewImageWit; infer_instance

/-- The remainder of `restoreImageM` on `d.cm = true` once `preNewImageWit d D` has been parked
in the caller's pre-writer timer invariant: `restore()`'s clean half (`kbViewC (1/2)`) and records
(`kbRecs`), plus a linear wand reassembling the second half (`kbViewC (1/2) ∗ kbVals`) when
`preNewImageWit d D` is reclaimed atomically inside `Hready`. -/
def mvcc.restoreImageSplitM (d : mvcc.KBReal) (γb : GName) (L : mvcc.Log) (r : mvcc.CmpRecs)
    (D : backend.Data) : IProp GF :=
  iprop(∃ ents : List mvcc.KvEnt,
    mvcc.kbViewC (some d) γb (1 : Qp).half (mvcc.bucketOfEnts ents) ∗
    (mvcc.preNewImageWit d D -∗
      mvcc.kbViewC (some d) γb (1 : Qp).half (mvcc.bucketOfEnts ents) ∗
      mvcc.kbVals (some d) (mvcc.recBytes r.fin, mvcc.recBytes r.sched) ∅) ∗
    mvcc.kbRecs (some d) γb r ∗
    backend.fkVM d.γB true ∗
    ⌜mvcc.recsOk L r ∧ mvcc.recsPos r ∧ mvcc.entsCutAt L r.crev ents⌝)

/-- Split the opened backend's `bViewC 1` and `fkCl` into `preNewImageWit d D` (for the pre-writer
timer invariant) and `restoreImageSplitM d γb L r D` (for `NewStore.specT`). -/
theorem mvcc.restoreImageSplitM_of_openOn [backend_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    (d' : mvcc.KBReal) (γb : GName) (L : mvcc.Log) (r : mvcc.CmpRecs) (D : backend.Data)
    (hcm : d'.cm = true) (hbr : mvcc.bridgeParams d'.P)
    (h : mvcc.keyImageM true L r D) (hwf : backend.fkWfD d'.P D) :
    backend.bViewC d'.γB 1 (backend.vData d'.P (D, ⟨∅, W64 0⟩)) true ∗ backend.fkCl d'.γB d'.P D ⊢
      mvcc.preNewImageWit d' D ∗ mvcc.restoreImageSplitM (GF := GF) d' γb L r D := by
  have h0 := h
  unfold mvcc.keyImageM at h
  simp only [↓reduceIte] at h
  obtain ⟨ents, hk, hfin, hsched, hok, hpos, hcut⟩ := h
  have hfin' : backend.dget D go!"meta" go!"finishedCompactRev" = mvcc.recBytes r.fin := hfin
  have hsched' : backend.dget D go!"meta" go!"scheduledCompactRev" = mvcc.recBytes r.sched := hsched
  have hfv : backend.fkVals D = (mvcc.recBytes r.fin, mvcc.recBytes r.sched) := by
    unfold backend.fkVals; rw [hfin', hsched']
  have hvd : backend.vData d'.P (D, ⟨∅, W64 0⟩) = backend.sData d'.P D := rfl
  have hkv : mvcc.keyView (backend.sData d'.P D) (mvcc.bucketOfEnts ents) := by
    rw [← hvd]; exact mvcc.keyView_of_dget hbr hk
  iintro ⟨Hv, Hfk⟩
  iunfold backend.bViewC at Hv
  isimp only [hvd] at Hv
  icases Hv with ⟨Hv, Hcv, Hcl⟩
  have hvs := (ghostVar_fractional (GF := GF) d'.γB.view (backend.sData d'.P D)).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  have hcs := (ghostVar_fractional (GF := GF) d'.γB.cvw ()).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  have hls := (ghostVar_fractional (GF := GF) d'.γB.cln true).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  simp only [Qp.half_add_half] at hvs hcs hls
  icases hvs.1 $$ Hv with ⟨Hv1, Hv2⟩
  icases hcs.1 $$ Hcv with ⟨Hcv1, Hcv2⟩
  icases hls.1 $$ Hcl with ⟨Hcl1, Hcl2⟩
  iunfold backend.fkCl at Hfk
  isimp only [backend.fkWInit_of_wf hwf] at Hfk
  icases Hfk with ⟨Ho, Hd, Hx, #Hvr⟩
  iunfold backend.fkdOwn at Hd
  iunfold backend.dlsOwn at Hx
  have hds := (ghostVar_fractional (GF := GF) d'.γB.fkd (backend.fkVals D)).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  have hxs := (ghostVar_fractional (GF := GF) d'.γB.dls (∅ : backend.VData)).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  simp only [Qp.half_add_half] at hds hxs
  icases hds.1 $$ Hd with ⟨Hd1, Hd2⟩
  icases hxs.1 $$ Hx with ⟨Hx1, Hx2⟩
  isplitl [Hv2 Hx2 Hd2]
  · iunfold mvcc.preNewImageWit; iframe Hv2 Hx2 Hd2
  iunfold mvcc.restoreImageSplitM
  iexists ents
  isplitl [Hv1 Hcv1 Hcl1]
  · simp only [mvcc.kbViewC, mvcc.bkViewC]
    iexists (backend.sData d'.P D)
    isplitl [Hv1 Hcv1 Hcl1]
    · iunfold backend.bViewC
      iframe Hv1 Hcv1 Hcl1
    · ipureintro; exact hkv
  isplitl [Hcv2 Hcl2 Hd1 Hx1]
  · iintro Hpre
    iunfold mvcc.preNewImageWit at Hpre
    icases Hpre with ⟨Hv2, Hx2, Hd2⟩
    isplitl [Hv2 Hcv2 Hcl2]
    · simp only [mvcc.kbViewC, mvcc.bkViewC]
      iexists (backend.sData d'.P D)
      isplitl [Hv2 Hcv2 Hcl2]
      · iunfold backend.bViewC
        iframe Hv2 Hcv2 Hcl2
      · ipureintro; exact hkv
    · simp only [mvcc.kbVals]
      rw [← hfv]
      isplitl [Hd1 Hd2]
      · iunfold backend.fkdOwn; iapply hds.2; iframe Hd1 Hd2
      · iunfold backend.dlsOwn; iapply hxs.2; iframe Hx1 Hx2
  isplitl [Ho]
  · unfold mvcc.kbRecs
    by_cases hr : r = mvcc.CmpRecs.empty
    · have habs : backend.fkAbsD D := by
        intro n k hk'
        obtain ⟨rfl, hk'⟩ := hk'
        subst hr
        rcases hk' with rfl | rfl
        · rw [hsched']; rfl
        · rw [hfin']; rfl
      simp only [hr, ↓reduceIte]
      rw [mvcc.kbNoCmpF_some, backend.fkInit_of_abs habs]
      unfold mvcc.bkNoCmpF backend.fkFlag
      iexact Ho
    · simp only [hr, ↓reduceIte]
      iexists _
      unfold backend.fkFlag
      iframe Ho
      unfold backend.fkOpenD backend.fkVD
      iexists (true, _)
      rw [← hfv]
      iunfold backend.fkVR at Hvr
      iexact Hvr
  isplitr
  · unfold backend.fkVM backend.fkVD
    iexists _, _, _
    iunfold backend.fkVR at Hvr
    iexact Hvr
  ipureintro; exact ⟨hok, hpos, hcut⟩

/-! ### 2. Activating `TimerSlot` directly from pending `writerReg` + `writerInv` -/

/-- Explicit public conversion between internal `StoreNames` and `MvccName` (definitional inside
modules with `import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api`). -/
@[no_expose] def mvcc.api.mvccNameOf (γ : mvcc.StoreNames) : mvcc.api.MvccName := γ

/-- Activate `TimerSlot` right at `writerReg_allocP` and `writerInv` allocation inside
`NewStore`'s `restoreDone`, before `compactLockfree` (`u = true`) and before `isMvcc` or
`mvccBackend` are constructed. Produces the exact `TimerSlot.observing`, `TimerSlot.live`,
and `TimerSlot.readRule` consumed by `SnapshotRow.timer`, `SnapshotRow.read`, and
`TimerSlot.snapshotLive`. -/
theorem mvcc.api.TimerSlot.activatePending (s : Loc) (γ : mvcc.StoreNames) (d : mvcc.KBReal)
    (o : mvcc.StoreObjs) (E₀ : CoPset) (hk : γ.kb = some d) (hcm : d.cm = true) :
    mvcc.writerInv (GF := GF) s γ ∗ mvcc.writerReg s γ ∗
      mvcc.api.shareTok γ.api mvcc.api.TimerSlot.quarter ∗
      mvcc.curAt γ (DFrac.own mvcc.api.TimerSlot.quarter.half.half.half) o ={E₀}=∗
    ∃ r g : GName,
      mvcc.api.TimerSlot.observing (mvcc.api.mvccNameOf γ) d g ∗
      mvcc.api.TimerSlot.live r ∗
      □ mvcc.api.TimerSlot.readRule (mvcc.api.mvccNameOf γ) d r ∗
      □ (∀ E : CoPset, ⌜↑mvcc.api.mvccN ⊆ E⌝ -∗
          mvcc.api.TimerSlot.live r -∗ mvcc.api.TimerSlot.observing (mvcc.api.mvccNameOf γ) d g ={E}=∗
          mvcc.api.shareTok γ.api mvcc.api.TimerSlot.quarter ∗
            mvcc.curAt γ (DFrac.own mvcc.api.TimerSlot.quarter.half.half.half) o) := by
  iintro ⟨#Hwi, #Hrg, Ht, Hcur⟩
  let C := mvcc.api.TimerSlot.handles (GF := GF) s s γ γ.phys
  have hkp : (γ.withPhys γ.phys).kb = some d := by rw [mvcc.StoreNames.withPhys_self]; exact hk
  have hu : mvcc.api.TimerSlot.usable C γ.api d (mvcc.api.TimerSlot.active γ γ.phys o) :=
    mvcc.api.TimerSlot.active_usable s s γ γ.phys o d hkp hcm
  imod mvcc.api.TimerSlot.startSlot C (mvcc.api.TimerSlot.resources γ γ.phys o d)
      γ.api d none hu E₀ $$ [Ht Hcur] with ⟨%r, %g, #Hi, Hlive, Hkey⟩
  · simp only [mvcc.api.TimerSlot.resources, mvcc.api.TimerSlot.active]
    rw [mvcc.StoreNames.withPhys_self]
    iframe Ht Hcur
  imodintro
  iexists r, g
  isplitl [Hkey]
  · iunfold mvcc.api.TimerSlot.observing
    unfold mvcc.api.mvccNameOf
    iexists γ.phys, o, r, C
    isplitr; · ipureintro; exact hu
    iframe Hi Hkey
  isplitl [Hlive]; · iexact Hlive
  isplitr
  · iunfold mvcc.api.TimerSlot.readRule
    unfold mvcc.api.mvccNameOf
    iintro !> %σ %P %S %X %E %he ⟨Hr, Hσ, Ho⟩
    iunfold mvcc.api.mvccState at Hσ
    iunfold mvcc.api.mvccState
    iapply mvcc.api.TimerSlot.readSlot C (mvcc.api.TimerSlot.resources γ γ.phys o d)
      γ.api d r g σ P S X E he
    iframe Hi Hr Hσ Ho
    imodintro
    unfold C mvcc.api.TimerSlot.handles
    rw [mvcc.StoreNames.withPhys_self]
    iframe Hwi Hrg
  · iintro !> %E %he Hlive Hobs
    iunfold mvcc.api.TimerSlot.observing at Hobs
    isimp only [mvcc.api.mvccNameOf] at Hobs
    icases Hobs with ⟨%_, %_, %_, %_, -, -, Hkey⟩
    imod mvcc.api.TimerSlot.openSlot C (mvcc.api.TimerSlot.resources γ γ.phys o d)
        γ.api d r g none E (nclose_subseteq' "timer" he) $$ [$Hi $Hkey] with ⟨Ha, ⟨-, Hcancel⟩⟩
    imod Hcancel $$ Hlive with -
    isimp only [mvcc.api.TimerSlot.resources, mvcc.api.TimerSlot.active,
      mvcc.StoreNames.withPhys_self] at Ha
    imodintro
    iexact Ha

/-! ### 3. Fractional-`shareTok` `compactLockfree.specQ` and timer-handoff `NewStore.specT` -/

/-- Additive fractional-share spec for `store.compactLockfree`: takes any positive fraction `q`
of `shareTok γ.api` (in particular `TimerSlot.callerShare = 3/4`) instead of full `slotFr γ` (`1`),
allowing the remaining `quarter` to stay live inside `TimerSlot` during resumed compaction. -/
abbrev mvcc.store.compactLockfree.specQ : Prop :=
  ∀ (s : Loc) (γ : mvcc.StoreNames) (rev : w64) (cp : Int) (P : IProp GF) (hk : Option val)
    (Pre Q Post : IProp GF) (dq : DFrac) (X Y : IProp GF) (q : Qp),
  mvcc.storeCmp γ → cp < sint.Z rev → 1 ≤ sint.Z rev →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isStore s γ ∗ mvcc.muInvLag s γ (sint.Z rev) cp ∗ mvcc.compactRightR s γ (sint.Z rev) ∗
      mvcc.crevPermAt γ (sint.Z rev) ∗
      mvcc.lockCtxM γ P hk Pre Q Post dq ∗ mvcc.storeRT γ ∗ mvcc.kbWTSupplyM γ.kb ∗
      ghostVar γ.wr 1 () ∗ mvcc.api.shareTok γ.api q ∗ X ∗ mvcc.storeReq γ X (fun _ => Y) }}
    (App (Val (s @!! go.GoType.PointerType store.ty @!! go!"compactLockfree")) (Val #rev))
  {{ (ch : GoChan) (err : GoInterface), RET (PairV #ch #err); mvcc.storeRT γ ∗ mvcc.lockBackM γ P hk dq ∗
      ghostVar γ.wr 1 () ∗ mvcc.api.shareTok γ.api q ∗ ⌜err = GoInterface.nil⌝ ∗
      mvcc.muInvAt s γ 1 (sint.Z rev) ∗ mvcc.compactRightR s γ (sint.Z rev) ∗
      mvcc.crevLb γ.idx (sint.Z rev) ∗ Post ∗
      mvcc.compactChan ch (mvcc.compactDone s γ (sint.Z rev)) ∗ mvcc.lagTok γ (sint.Z rev) cp ∗ Y }}

/-- Caller's atomic handoff at `NewStore`'s `restoreDone` (`writerReg_allocP` + `writerInv`):
opens the caller's pre-writer timer invariant (from `⊤` to `E`), releases `preNewImageWit d D`
so `NewStore` can build `writerRes`, and closes back to `⊤` with the newly activated pending-writer
`TimerSlot` (`readRule`, `live`) and `mvccState` (producing caller post `Z γ r_t`). -/
def mvcc.api.newStoreHandoff (d : mvcc.KBReal) (D : backend.Data) (L : mvcc.Log) (c : Int)
    (E : CoPset) (Z : mvcc.api.MvccName → GName → IProp GF) : IProp GF :=
  iprop(|={⊤, E}=> mvcc.preNewImageWit d D ∗
    (∀ (γ : mvcc.api.MvccName) (r_t : GName),
      □ mvcc.api.TimerSlot.readRule γ d r_t ∗ mvcc.api.TimerSlot.live r_t ∗
        mvcc.api.mvccState γ ⟨L, c, none⟩ ={E, ⊤}=∗ Z γ r_t))

/-- Post-handoff client resources returned by `NewStore.specT` (on `wq = true`, `d.cm = true`):
the `1/4` pending part and persistent notified-log lower bound for `watchStoreInv`, the `1/4`
compaction auth for `mvccOpen`, the `callerShare` (`3/4`) backend token and `curAt`, plus
the activated `TimerSlot` observation key, retirement wand, and caller handoff post `Z`. -/
def mvcc.api.newClientT (γ : mvcc.StoreNames) (d : mvcc.KBReal) (L : mvcc.Log) (c : Int) (s : Loc)
    (Z : mvcc.api.MvccName → GName → IProp GF) : IProp GF :=
  iprop(mvcc.api.pndPart γ.api (1 : Qp).half.half none ∗
    mvcc.api.nlLb γ.api L ∗
    mvcc.api.crevAuth γ.api (1 : Qp).half.half c ∗
    mvcc.api.crevAtLeast γ.api c ∗
    mvcc.api.shareTok γ.api mvcc.api.TimerSlot.callerShare ∗
    mvcc.api.locIs γ.api s ∗
    ownTokAuth γ.api.rdk 0 ∗
    ∃ (o : mvcc.StoreObjs) (r_t g_t : GName),
      mvcc.curAt γ (DFrac.own mvcc.api.TimerSlot.callerShare.half.half.half) o ∗
      mvcc.api.TimerSlot.observing (mvcc.api.mvccNameOf γ) d g_t ∗
      Z (mvcc.api.mvccNameOf γ) r_t ∗
      □ (∀ N : CoPset, ⌜↑mvcc.api.mvccN ⊆ N⌝ -∗
          mvcc.api.TimerSlot.live r_t -∗ mvcc.api.TimerSlot.observing (mvcc.api.mvccNameOf γ) d g_t ={N}=∗
          mvcc.api.shareTok γ.api mvcc.api.TimerSlot.quarter ∗
            mvcc.curAt γ (DFrac.own mvcc.api.TimerSlot.quarter.half.half.half) o))

/-- Additive timer-handoff spec for `NewStore(lg, b, le, cfg)` on a compacting real backend
(`d.cm = true`, `wq = true`). Takes `restoreImageSplitM` + `newStoreHandoff` (switching atomically
at `writerReg_allocP`/`writerInv` allocation before `compactLockfree`), returning `newClientT`. -/
abbrev mvcc.NewStore.specT : Prop :=
  ∀ [ReceiptBoundLe GF (2 ^ 48)] (lg : Loc) (b le : GoInterface) (cfg : StoreConfig)
    (d : mvcc.KBReal) (D : backend.Data) (γb γl : GName) (P : IProp GF) (rd0 : GoFunc)
    (γi : mvcc.IdxNames) (γok : GName) (M : GMap w64 mvcc.Log) (Perm : Int → IProp GF)
    (R : mvcc.Log) (r : mvcc.CmpRecs) (Ls : List w64)
    (hk : Option val) (Pre Q Post X Y : IProp GF) (dq : DFrac)
    (E : CoPset) (Z : mvcc.api.MvccName → GName → IProp GF),
  d.cm = true →
  mvcc.api.MvccReachable ⟨[[], []] ++ R, r.crev, none⟩ →
  {{ ⌜mvcc.batchLimitOk cfg.CompactionBatchLimit' ∧ mvcc.restoreLogOk R⌝ ∗
      zapLoggerOrNil lg ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      (∀ (s : Loc) (γ : mvcc.StoreNames), ⌜γ.bucket = γb ∧ γ.kb = some d ∧ γ.idx = γi⌝ →
        mvcc.storeSessT b s γ P) ∗
      (∀ (s : Loc) (γ : mvcc.StoreNames), ⌜γ.bucket = γb ∧ γ.kb = some d ∧ γ.idx = γi⌝ →
        mvcc.restoreFixM d γ -∗ mvcc.storeBackendTR b s γ P r) ∗
      (∀ γ : mvcc.StoreNames, ⌜γ.bucket = γb ∧ γ.kb = some d ∧ γ.idx = γi⌝ →
        mvcc.keyCleanReadR b (mvcc.bucketViewC γ) iprop(mvcc.storeRT γ ∗ mvcc.restoreRegM d)
          (mvcc.kbRecs γ.kb γ.bucket r) r) ∗ mvcc.restoreRegM d ∗
      mvcc.restoreImageSplitM d γb ([[], []] ++ R) r D ∗ mvcc.restoreRcptM d ([[], []] ++ R) ∗
      mvcc.kbNoDelOff (some d) ∗ mvcc.kbRegRight (some d) ∗
      mvcc.kbWT (some d) ∗ mvcc.kbWT (some d) ∗ mvcc.kbSRM (some d) ∗
      ([∗list] _x ∈ List.replicate mvcc.nReaders (), mvcc.kbRT (some d)) ∗
      lease.lessorRdOf γl ∗ mvcc.isLessor le γl ∗ lease.rdOwn γl rd0 ∗
      lease.leaseOwn γl Ls ∅ ∗
      ⌜∀ it lid, (mvcc.pendItems ([[], []] ++ R) []).lookup it = some lid →
        lid ∈ Ls ∧ (it.Key'.length : Int) < 2 ^ 63 - 1⌝ ∗
      mvcc.idxFresh γi ∗ ghostMapAuth γok 1 M ∗
      (⌜([[], []] ++ R).length ≤ 2⌝ ∨ (W64 (([[], []] ++ R).length : Int)) ↪[γok]□ ([[], []] ++ R) ∨
        (W64 0) ↪[γok]□ ([] : mvcc.Log)) ∗
      (⌜r.finRev = -1⌝ ∨ □ Perm r.finRev) ∗ (⌜r.crev = -1⌝ ∨ □ Perm r.crev) ∗
      mvcc.resumeCtxM d r P hk Pre Q Post dq X Y ∗
      (if r.resumes then mvcc.kbWTSupplyM (some d) else iprop(True)) ∗
      mvcc.api.newStoreHandoff d D ([[], []] ++ R) r.crev E Z }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.mvcc.NewStore)) (Val #lg))
      (Val #b)) (Val #le)) (Val #cfg))
  {{ (s : Loc), RET #s; ∃ γ : mvcc.StoreNames,
      ⌜γ.bucket = γb ∧ γ.leases = γl ∧ γ.kb = some d ∧ γ.watchQ = true ∧ γ.idx = γi ∧ γ.cok = γok ∧
        γ.cm = d.cm⌝ ∗
      mvcc.isStore s γ ∗
      (∃ rd : GoFunc, lease.rdOwn γl rd ∗ mvcc.rdCalls rd (go.GoType.PointerType store.ty) #s) ∗
      ghostMapAuth γ.cok 1 M ∗ mvcc.hookP γ P ∗
      (∃ rv wv : Loc,
        s.[store, go!"ReadView"] ↦
          (interface.mkOk (go.GoType.PointerType readView.ty) #rv : GoInterface) ∗
        mvcc.isReadView rv s γ ∗
        s.[store, go!"WriteView"] ↦
          (interface.mkOk (go.GoType.PointerType writeView.ty) #wv : GoInterface) ∗
        mvcc.isWriteView wv s γ) ∗
      ([∗list] _x ∈ List.replicate (mvcc.nReaders - mvcc.nJobRd (some d)) (),
        mvcc.storeReaderC s γ) ∗
      mvcc.idxCert γ.idx ([[], []] ++ R) ∗
      mvcc.logQ γ ([[], []] ++ R) ∗
      mvcc.storeCloserM s γ r.crev ∗
      mvcc.fieldShare s γ (1 : Qp).half.half ∗ mvcc.wsDep γ ∗
      mvcc.retiredAt γ (mvcc.nJobRd (some d)) ∗
      mvcc.crevPermIs γ Perm ∗ mvcc.writerReg s γ ∗
      mvcc.api.newClientT γ d ([[], []] ++ R) r.crev s Z ∗
      lease.leaseOwn γl Ls (mvcc.pendItems ([[], []] ++ R) []) ∗
      mvcc.resumeBackM d r hk dq Post Y ∗ £ 1 ∗ mvcc.revLentI γ false }}

end timer_handoff_defs

end EtcdGrove
end Perennial
