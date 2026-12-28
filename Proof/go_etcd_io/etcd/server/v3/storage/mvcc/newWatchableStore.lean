/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.newWatchableStore
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.NewStore
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.newWatcherGroup
public import Spec.go_uber_org.zap.NewNop
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore__Write
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.TODO
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvWatchFrac
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.NewWatchableLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.NewWatchableAt

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

theorem mvcc.newWatchableStore.wp_proof
    (hNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (hNewStore : mvcc.NewStore.spec (GF := GF) (hG := hG))
    (hNewWG : mvcc.newWatcherGroup.spec (GF := GF) (hG := hG))
    (hsplit : adt.ownIvt_split.spec (GF := GF) (hG := hG))
    (hWrite : mvcc.watchableStore.Write.spec (GF := GF) (hG := hG))
    (hTODO : traceutil.TODO.spec (GF := GF) (hG := hG)) :
    mvcc.newWatchableStore.spec (GF := GF) (hG := hG) := by
  intro _ lg b le cfg d γb γl P rd0 γi γok γtag M Perm R r Ls hk Pre Q Post X Y dq
  wp_start as ⟨%Hpre, #Hzl, #Hpkg, Hsess, Hbtr, Hkcr, Hreg, Himg, Hrcpt, #Hnd, Hrg, Hwt1, Hwt2, Hsrm, Hrts, Hlrd,
    #Hlessor, Hro, Hlo, %Hpend, Hifresh, Hok0, Hcert0, Hfin, Hcrv, Hres, Hsup⟩
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_auto
  wp_join iprop(∃ lg' : Loc, lg_ptr ↦ lg' ∗ zapLoggerOrNil lg') with [lg] as ⟨%lg', lg, #Hzl'⟩
  · wp_apply hNop as %l #Hlz
    ihave #Hl := zapLoggerOk_orNil l $$ Hlz
    isplitr
    · ipureintro; rfl
    iexists l; iframe lg; iexact Hl
  · iexists lg; iframe lg; iexact Hzl
  wp_apply (hNewStore _ b le cfg d γb γl P rd0 true γi γok M Perm R r Ls hk Pre Q Post X Y dq)
    $$ [$Hsess $Hbtr $Hkcr $Hreg $Himg $Hrcpt $Hnd $Hrg $Hwt1 $Hwt2 $Hsrm $Hrts $Hlrd $Hlessor $Hro
      $Hlo $Hifresh $Hok0 $Hcert0 $Hfin $Hcrv $Hres $Hsup] as %st
    ⟨%γs, ⟨%hγb, %hγl, %hγk, %hγw, %hγi, %hγok, %hγcm⟩, #Hst, ⟨%rd1, Hro, -⟩, Hok, #HhookP, Hviews,
      Hreaders, #Hcert, HlogQ, Hsclose, Hcrh, Hfw, Hwsd, Hfrag, Hret, #HcpIs, #Hwreg,
      ⟨%pr, %hpr, Hnc⟩, Hlo, Hrb, Hlc, HrevL⟩
  · iframe #; ipureintro; exact ⟨Hpre, Hpend⟩
  -- (M2, the storage side, P3) the frozen fact by the mode: off, the compaction revision's half
  -- `NewStore` returns frozen; on, nothing (the closer by the mode, `storeCloserM`, holds the right)
  imod mvcc.wsFrozenM_of_new γs d.cm hγcm $$ Hcrh with #Hfrz
  ihave Hreaders := mvcc.storeReaders_of st γs _ $$ Hreaders
  wp_apply chan.wp_make2 (V := Unit) $$ [] as %vc %γv ⟨#Hvc, %Hvcap, Hvown⟩
  · ipureintro; decide
  wp_apply hNewWG as %gu Hgu
  wp_apply hNewWG as %gs Hgs
  wp_apply chan.wp_make1 (V := Unit) as %stc %γstc ⟨#Hstc, %Hstcap, Hstown⟩
  iStructNamed «$r0»
  icases Hviews with ⟨%rv0, %wv0, HRV, -, HWV, -⟩
  ipersist store
  ipersist victimc
  ipersist stopc
  ihave #Hst' := Hst
  iunfold mvcc.isStore at Hst'
  iNamed Hst'
  wp_alloc rv as Hrv
  (try wp_auto)
  wp_alloc wv as Hwv
  (try wp_auto)
  ihave #Hlessor1 := Hlessor
  iunfold mvcc.isLessor at Hlessor1
  icases Hlessor1 with ⟨%lp, %Hli, -, -, -, -, #HSetRD⟩
  subst Hli
  -- the read view, read-only for good
  iStructNamed Hrv
  ipersist kv
  ipersist HRV
  -- the write view too
  iStructNamedSuffix Hwv "W"
  ipersist kvW
  ipersist HWV
  -- the ghost state
  imod ghost_map_alloc_empty (K := Loc) (V := mvcc.WatcherNames) (GF := GF) with ⟨%γm, Hmeta⟩
  -- the notified log, the lock's whole (2026-11-06)
  imod mono_list_own_alloc (GF := GF) (([[], []] ++ R) : mvcc.Log) with ⟨%γwl, Hwl1, -⟩
  imod ghostVar_alloc (GF := GF) (mvcc.wsInitAt ([[], []] ++ R)) with ⟨%γwst, Hwst⟩
  imod ownTokAuth_alloc (GF := GF) with ⟨%γt, Hta⟩
  imod ownTokAuth_add (2 ^ 63 - 3) γt 0 $$ Hta with ⟨Hta, Htw⟩
  imod mono_nat_own_alloc (GF := GF) (mvcc.wsInitAt ([[], []] ++ R)).Lmu.length with ⟨%γrel, Hrel, -⟩
  let γ : mvcc.WsNames := ⟨γs, γm, γwl, γwst, γt, γrel, γtag⟩
  ihave Hwt : mvcc.watchBudget γ 1 (∅ : GMap Loc mvcc.WatcherNames) $$ [Hta]
  · iunfold mvcc.watchBudget
    iexists 0 + (2 ^ 63 - 3)
    iframe Hta
    ipureintro; rw [GMap.map_size_empty]; omega
  ihave Hsy := Hgs $$ %(mvcc.syncedAddr «$r0_ptr») synced
  ihave Hun := Hgu $$ %(mvcc.unsyncedAddr «$r0_ptr») unsynced
  -- the outer quarter of the committed log's authority, `s.mu`'s (unit W-K)
  ihave HlogQ : mvcc.logQ γs ([[], []] ++ R) $$ [HlogQ]
  · have h : (if true = true then mvcc.logQ (GF := GF) γs ([[], []] ++ R) else iprop(True)) =
        mvcc.logQ γs ([[], []] ++ R) := by simp
    rw [← h]; iexact HlogQ
  -- the inner store's fields: the watchable store's share (D22 receiver epochs, S3)
  ihave Hwsf : mvcc.wsFields «$r0_ptr» γ 1 $$ [Hfw Hwsd]
  · iunfold mvcc.wsFields; iexists st; iframe store Hfw; iunfold mvcc.wsDep at Hwsd; iexact Hwsd
  -- the API's slot: the lock's quarter of the pending revision, out of the client's parts
  -- `NewStore` returns (three quarters, a watchable store's), and a lower bound of the notified log
  have hpr' : pr = (1 : Qp).half.half + (1 : Qp).half := by
    unfold mvcc.pndW at hpr
    rw [hγw] at hpr
    simp only [↓reduceIte] at hpr
    rw [Qp.ext_iff] at hpr ⊢
    simp only [Qp.val_add, Qp.val_half, Qp.val_one] at hpr ⊢
    grind
  subst hpr'
  iunfold mvcc.api.newClient at Hnc
  icases Hnc with ⟨Hab, Hpn, Hcr2, Hcr4, #Hclb, Htok, Hnl, #Hloc, Hrdk⟩
  icases ((mvcc.api.pndPart_fractional (GF := GF) γs.api none).fractional (1 : Qp).half.half
    (1 : Qp).half).1 $$ Hpn with ⟨Hpq, Hpn⟩
  ihave #Hnlb : mvcc.api.nlLb (GF := GF) γs.api (([[], []] ++ R) : mvcc.Log) $$ [Hnl]
  · iunfold mvcc.api.nlAuth at Hnl; iunfold mvcc.api.nlLb
    iapply monoListLbOwn_get _ 1 _ $$ Hnl
  ihave Hrel : mvcc.relAuth γ 1 (mvcc.wsInitAt ([[], []] ++ R)).Lmu $$ [Hrel Hpq]
  · iunfold mvcc.relAuth; iframe Hrel; iunfold mvcc.wsSlot; isplitl [Hpq]
    · iexact Hpq
    · simp only [mvcc.wsInitAt]; iexact Hnlb
  ihave Hbody : mvcc.watchStoreInv «$r0_ptr» γ 1 $$ [Hwst Hwl1 Hsy Hun victims Hmeta Hwt HlogQ Hrel Hwsf]
  · iunfold mvcc.watchStoreInv
    iexists mvcc.wsInitAt ([[], []] ++ R)
    isplitl [Hwst Hwl1 Hsy Hun victims Hmeta Hwt HlogQ]
    rotate_left
    · iframe Hrel Hwsf; ipureintro
      exact ⟨mvcc.wsInitAt_settled _, mvcc.wsInitAt_srBelow _, mvcc.wsInitAt_unsRst _⟩
    iunfold mvcc.watchStoreBody
    simp only [named, mvcc.wsInitAt]
    iframe Hwst Hsy Hun victims Hmeta Hwt
    isplitl [Hwl1 HlogQ]
    · iunfold mvcc.wlogQ; iframe Hwl1; iexact HlogQ
    isplitr
    · iexact Hcert
    isplitr
    · iunfold mvcc.wsWatchFrozen; itrivial
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    isplitr
    · ipureintro; rfl
    isplitr
    · rw [List.zip_nil_left]; iapply BigSepL.bigSepL_nil.2; iempintro
    isplitr
    · iapply BigSepM.bigSepM_empty.2; iempintro
    isplitr
    · iapply BigSepM.bigSepM_empty.2; iempintro
    isplitr
    · iapply BigSepM.bigSepM_empty.2; iempintro
    isplitr
    · iapply BigSepM.bigSepM_empty.2; iempintro
    isplitr
    · iapply BigSepM.bigSepM_empty.2; iempintro
    ipureintro; exact mvcc.wsInitAt_ok _
  haveI := mvcc.watchStoreInv_fractional hsplit «$r0_ptr» γ
  imod sync.init_RWMutex (mvcc.watchStoreInv «$r0_ptr» γ) (mvcc.wsMuAddr «$r0_ptr») $$ Hbody mu with Hmus
  icases sync.ownRWMutex_slots_guard _ _ $$ Hmus with ⟨Hmus, #Hmug⟩
  -- the channels
  imod start_bag (V := Unit) (fun _ => iprop(True)) _ vc γv trivial $$ Hvc Hvown with #Hvcb
  imod alloc_broadcast_chan (E := ⊤) iprop(True) γstc stc $$ Hstc Hstown with Hstop
  ihave #Hstop0 := ownBroadcastChan_Unknown _ _ _ _ $$ Hstop
  ihave #Hws : mvcc.isWatchableStore «$r0_ptr» st γ $$ []
  · iunfold mvcc.isWatchableStore
    iexists vc, stc, rv, γv
    simp only [named]
    iframe store Hst HRV kv Hmug victimc Hvcb stopc Hfrz
    isplitr
    · iexists wv; iframe HWV kvW
    isplitr
    · iunfold mvcc.isStopChan
      iexists γstc; iexact Hstop0
    ipureintro; exact hγw
  ipersist s
  (try wp_auto)
  wp_apply HSetRD $$ [Hro] as Hro
  · rw [hγl]; iexact Hro
  (try wp_auto)
  iapply HΦ
  iexists st, γ
  isplitr
  · ipureintro; exact ⟨hγb, hγl, hγk, hγi, hγok, rfl, hγcm⟩
  isplitr
  · iexact Hws
  isplitl [Hro]
  · iexists _; rw [← hγl]; iframe Hro
    isplitl []
    · -- the deleter: `s.Write(traceutil.TODO())`, as a `lease.TxnDelete`
      iunfold mvcc.rdIs
      isplitr
      · ipureintro; intro h; injection h with _ _ h3; cases h3
      iintro !> %Pw %Pre %Q %fw %G %Φ' !> ⟨Hrd, Hwt, Hh, Hpre, #Hfw, HG, #HFG⟩ HΦ'
      ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.traceutil $$ []
      · iPkgInit
      ihave #Hmpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
      · iPkgInit
      wp_auto
      wp_apply hTODO as %tr ⟨%Htrnn, Htr⟩
      wp_apply (hWrite «$r0_ptr» st γ tr Pw Pre Q fw true G)
        $$ [$Hrd $Hwt $Hh $Hpre $Htr $HG] as %tw %ilog %crev ⟨Htw, HQ, Hh', HG⟩
      · iframe #
        ipureintro; exact Htrnn
      iapply HΦ'
      iframe HQ Hh' HG
      iexists ilog, crev
      iexact Htw
    -- the same closure, generically: `rd()` is the watchable store's `Write` at a fresh trace
    iunfold mvcc.rdCalls
    isplitr
    · ipureintro; intro h; injection h with _ _ h3; cases h3
    iintro !> %Pre %Ψ %hTODO' #Hw %Φ' !> HPre HΦ'
    ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.traceutil $$ []
    · iPkgInit
    wp_auto
    wp_apply hTODO' as %tr ⟨%Htrnn, Htr⟩
    wp_apply Hw $$ [$HPre $Htr] as %t Ht
    · ipureintro; exact Htrnn
    (try wp_auto)
    iapply HΦ'; iexact Ht
  iframe HhookP Hsclose wg Hfrag Hret Hlo Hrb
  isplitl [Htw]
  · iunfold mvcc.watchToks; iexact Htw
  isplitl [Hok]
  · iexact Hok
  icases mvcc.rep_nReadersRev _ $$ Hmus with ⟨Hmus, HmusV⟩
  isplitr [Hstop Hab Hpn Hcr2 Hcr4 Htok Hnl Hlc Hrdk HrevL HmusV]
  · have hjr : mvcc.nJobRd (some d) ≤ mvcc.nReaders := by
      have := mvcc.nReaders_val; have := mvcc.nJobRd_le (some d); omega
    icases mvcc.rep_sub _ (mvcc.nJobRd (some d)) _ hjr $$ Hmus with ⟨Hmus, -⟩
    iapply mvcc.watchReaders_of «$r0_ptr» st γ
    iframe Hreaders Hmus
  iframe HcpIs Hwreg Hlc
  isplitl [Hstop]
  · iexists stc
    iframe stopc
    iunfold mvcc.stopCloser
    iexists γstc; iexact Hstop
  isplitr [HrevL HmusV]
  rotate_left
  · -- the `Rev` slots: the inner store's, each with one of the watchable store's lock
    iunfold mvcc.revStockI at HrevL
    icases HrevL with ⟨%s0, #Hl0, Hrk, Hrs⟩
    ihave %Hs0 : ⌜s0 = st⌝ $$ []
    · iapply mvcc.api.locIs_agree γ.st.api s0 st; iframe Hl0 Hloc
    subst Hs0
    iunfold mvcc.revStockW
    iframe Hrk Hrs
    iexact HmusV
  iunfold mvcc.api.newClient
  iframe Hab Hpn Hcr2 Hcr4 Hclb Htok Hnl Hloc Hrdk

end proof

end EtcdGrove
end Perennial
