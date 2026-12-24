/-
Proof of `Spec/go_etcd_io/etcd/client/v3/leasing/NewKV.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.leasing.NewKV
public import Spec.go_etcd_io.etcd.client.v3.leasing.leasingKV__Close
public import Spec.go_etcd_io.etcd.client.v3.leasing.leasingKV__monitorSession
public import Spec.go_etcd_io.etcd.client.v3.leasing.leasingKV__waitSession
public import Spec.go_etcd_io.etcd.client.v3.leasing.leaseCache__clearOldRevokes
public import Spec.go_etcd_io.etcd.client.v3.Client__Ctx
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingNewLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasing

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.leasing go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.leasing.Assumptions]

theorem NewKV.wp_proof
    (hCtx : EtcdGrove.Client.Ctx.spec (GF := GF) (hG := hG))
    (hMS : leasingKV.monitorSession.spec (GF := GF) (hG := hG))
    (hCOR : leaseCache.clearOldRevokes.spec (GF := GF) (hG := hG))
    (hClose : leasingKV.Close.spec (GF := GF) (hG := hG))
    (hWS : leasingKV.waitSession.spec (GF := GF) (hG := hG)) :
    NewKV.spec (GF := GF) (hG := hG) := by
  intro _ cl pfx osl ks R
  wp_start as ⟨#Hcci, #Hcl, %Hpre0⟩
  have Hks : ks.Nodup := Hpre0.2.2
  have Hpre : pfx ≠ [] ∧ pfx.length ≤ 2 ^ 26 ∧ threadBound GF ≤ 2 ^ 30 - 1 :=
    ⟨Hpre0.1, Hpre0.2.1, by have := ThreadBoundLe.le (GF := GF) (2 ^ 29); omega⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hctxp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hv3 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Hcl' := Hcl
  iunfold isLeasingEtcdClient at Hcl'
  icases Hcl' with ⟨%kv, %cctx, %ccs, #HKV, #HDo, #HTxnR, #HadmR, #HLC, #Hcctxf, #Hcctx, #Hccc, #HcctxC⟩
  ihave #HLC' := HLC
  iunfold isLeasingClient at HLC'
  icases HLC' with ⟨#HKVf, -⟩
  (try wp_auto)
  wp_apply hCtx cl (GoInterface.ok cctx) $$ [$Hv3 $Hcctxf]
  wp_apply context.wp_WithCancel iprop(True) cctx ccs $$ [$Hctxp $Hcctx $Hccc]
    as %ictx %γi %cancel ⟨#Hcancel, #Hictx, #Hicc, #Hifrom⟩
  ihave #HictxC := metadata.outgoingCtxOkC_from cctx ictx $$ [$Hifrom $HcctxC]
  ihave #Hcancel' := context.cancel_spec_forget _ _ _ $$ Hcancel
  (try wp_auto)
  wp_apply (wp_map_make1 (K := GoString) (V := time.Time) go.string time.Time.ty) as %rm Hrm
  (try wp_auto)
  wp_apply chan.wp_make1 (V := Unit) as %sc %γsc ⟨#Hsc, %_, Hsoc⟩
  (try wp_auto)
  iStructNamedPrefix «$r0» "C"
  iStructNamedPrefix Cleases "L"
  -- the ghost state
  imod ghostVar_alloc (GF := GF) (leaseCacheSt0 rm) with ⟨%γst, Hst⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γready, Hready, -⟩
  imod mono_list_own_alloc (GF := GF) ([] : List (GoString × Loc)) with ⟨%γinst, Hinst, -⟩
  imod mono_list_own_alloc (GF := GF) [leaseCacheSt0 rm] with ⟨%γlog, Hlog, -⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γsess, Hsess, -⟩
  imod toksL_alloc (GF := GF) ks Hks with ⟨%γkm, %km, Hkm, Htoks, %Hkm⟩
  imod sync.init_WaitGroup leasingWgWGN (lkvWg «$r0_ptr») $$ Cwg
    with ⟨%γwg, #HisWg, Hwgo, Hwaiters⟩
  imod ownTokAuth_alloc (GF := GF) with ⟨%γwr, Hwra⟩
  imod ownTokAuth_alloc (GF := GF) with ⟨%γwo, Hwoa⟩
  imod ownTokAuth_alloc (GF := GF) with ⟨%γwc, Hwca⟩
  imod ownTokAuth_add leasingWgOwedMax γwc 0 $$ Hwca with ⟨Hwca, Hcaps⟩
  imod ownToks_0 (GF := GF) γwc with Hcap0
  imod ghostVar_alloc (GF := GF) () with ⟨%γop, Hop⟩
  imod ownTokAuth_alloc (GF := GF) with ⟨%γrp, Hrpa⟩
  imod ownToks_0 (GF := GF) γrp with Hrp0
  have Hwgb : threadBound GF + leasingWgOwedMax ≤ 2 ^ 31 := by
    have := Hpre.2.2; unfold leasingWgOwedMax; omega
  obtain ⟨γ, hγ⟩ : ∃ γ : LeasingNames, γ = ⟨⟨γst, γready, γinst⟩, γsess, γlog, γwg, γwr, γwo, γwc,
      γop, γrp, γkm, ks⟩ := ⟨_, rfl⟩
  -- `sessionc`, a broadcast channel announcing `sessionReadyQ γ`
  imod alloc_broadcast_chan (sessionReadyQ γ) γsc sc $$ Hsc Hsoc with Hpend
  icases ownBroadcastChan_open _ _ _ _ $$ Hpend with ⟨%γch, #Hint, Hown⟩
  ihave #Hscunk : ownBroadcastChan sc γsc (sessionReadyQ γ) .Unknown $$ []
  · iapply ownBroadcastChan_close _ _ _ _ γch
    iframe #
  ihave Hpend : ownBroadcastChan sc γsc (sessionReadyQ γ) .Pending $$ [Hown]
  · iapply ownBroadcastChan_close _ _ _ _ γch
    iframe #
    iexact Hown
  -- `session` and `sessionc`, halves
  icases ((fractional_of_dfractional (fun dq => typedPointsto (GF := GF)
      (structFieldRef leasingKV go!"session" «$r0_ptr») (null : Loc) dq)).fractional
      (1 : Qp).half (1 : Qp).half).1 $$ [Csession] with ⟨Hs1, Hs2⟩
  · rw [Qp.half_add_half]; iexact Csession
  icases ((fractional_of_dfractional (fun dq => typedPointsto (GF := GF)
      (structFieldRef leasingKV go!"sessionc" «$r0_ptr») sc dq)).fractional
      (1 : Qp).half (1 : Qp).half).1 $$ [Csessionc] with ⟨Hsc1, Hsc2⟩
  · rw [Qp.half_add_half]; iexact Csessionc
  -- the lease cache
  imod leasingCache_init «$r0_ptr» γ pfx rm sc Hpre.2.2 $$ [Hrpa Hcci Lmu Lentries Lrevokes Hrm Lheader
    Hst Hready Hinst Hs1 Hsc1 Hlog Hsess Hkm] with ⟨#Hcache, #Hpool, Hr⟩
  · subst hγ
    iframe
    iframe #
    isplitr
    · unfold sessioncOk
      iexists γsc
      iexact Hscunk
    ipureintro; exact Hkm
  -- the wait group's counter invariant
  have hwg : γ.wg = γwg := by subst hγ; rfl
  rw [← hwg]
  imod inv_alloc leasingWgN ⊤ (leasingWgInv (GF := GF) γ)
    $$ [Hwgo Hwaiters Hwra Hrp0 Hwoa Hcap0 Hwca] with #HwgInv
  · inext
    subst hγ
    unfold leasingWgInv
    iexists W32 0, 0, 0, 0
    rw [show sint.nat (W32 0) = 0 from rfl]
    iframe
    isplitr
    · ipureintro; decide
    isplitr
    · ipureintro; rfl
    ileft; ipureintro; rfl
  ihave Hcaps : ownToks γ.wc 2 $$ [Hcaps]
  · subst hγ; unfold leasingWgOwedMax; iexact Hcaps
  ihave Hop : leasingOpen γ 1 $$ [Hop]
  · subst hγ; unfold leasingOpen; iexact Hop
  ipersist Ccl
  ipersist Ckv
  ipersist Cpfx
  ipersist Cctx
  ipersist Ccancel
  ipersist CsessionOpts
  ipersist lkv
  ipersist cctx
  ihave #HTxn' : isEtcdTxnKVOn (GF := GF) kv [] (leasingOwn pfx) $$ []
  · iapply isEtcdTxnKVR_on kv [] R $$ [$HTxnR $HadmR]
  ihave #Hlkv : isLeasingKV «$r0_ptr» γ pfx $$ []
  · unfold isLeasingKV
    iexists cl, kv, ictx, _, cancel, osl
    isplitr
    · ipureintro; exact ⟨Hpre.1, Hpre.2.1⟩
    iframe #
    ipureintro; exact Hwgb
  ihave #Hcanc : isLeasingCancel «$r0_ptr» $$ []
  · unfold isLeasingCancel concurrency.cancelSpec
    iexists cancel
    iframe #
  -- `lkv.wg.Add(2)`
  wp_apply wp_leasingWg_Add2 «$r0_ptr» γ 1 _ Hwgb $$ [$Hsync $HisWg $HwgInv $Hpool $Hcaps $Hop]
    as ⟨H2, Hop⟩
  icases ownToks_add_1 1 1 γ.wo $$ H2 with ⟨Hr1, Hr2⟩
  -- the session monitor
  wp_apply wp_fork_tok_body $$ [Hr1 Hs2 Hsc2 Hpend]
  · iintro Htok
    -- the monitor's calls take its thread token's level 0
    icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, Hrest⟩
    wp_apply wp_with_defer as %defer defer
    (try wp_auto)
    wp_apply hMS «$r0_ptr» γ pfx $$ [$Hpkg $Hlt $Hlkv Hs2 Hsc2 Hpend] as ⟨Hlt, -⟩
    · unfold sessionMonitor
      iexists null, sc, γsc, false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe
      imodintro
      unfold sessionOk
      simp only [↓reduceIte]
      itrivial
    (try wp_auto)
    wp_apply wp_leasingWg_DoneOwed «$r0_ptr» γ $$ [$Hsync $HisWg $HwgInv Hr1] as -
    · unfold leasingWgRunningOwed; iexact Hr1
    (try wp_auto)
    iapply (threadTok_level0 (GF := GF)).2
    iframe
  -- `clearOldRevokes`
  wp_apply wp_fork_tok_body $$ [Hr2]
  · iintro Htok
    wp_apply wp_with_defer as %defer defer
    (try wp_auto)
    wp_apply hCOR (lkvLeases «$r0_ptr») γ.lc pfx (leasingX «$r0_ptr» γ) ictx _
      $$ [$Hpkg $Hcache $Hictx]
    · imodintro
      iintro %st %rv %_ HX
      imod leasingX_step «$r0_ptr» γ st { st with revokes := rv }
        (keepKeys_of_eq rfl rfl) $$ HX with ⟨HX, -⟩
      imodintro
      iexact HX
    (try wp_auto)
    wp_apply wp_leasingWg_DoneOwed «$r0_ptr» γ $$ [$Hsync $HisWg $HwgInv Hr2] as -
    · unfold leasingWgRunningOwed; iexact Hr2
    (try wp_auto)
    iexact Htok
  (try wp_auto)
  -- `lkv.waitSession(cctx)`, with the reader slot left out of the pool
  wp_apply hWS «$r0_ptr» γ pfx ictx _ $$ [$Hpkg $Hlkv $Hr $Hictx] as %err ⟨Hr, Herr⟩
  (try wp_auto)
  iapply HΦ
  unfold newKVResult
  iexists «$r0_ptr», γ
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; exact hadm
  iframe Hlkv
  isplitr
  · unfold lkvCommits
    iexists kv
    iframe #
  iframe Hop
  isplitr
  · ipureintro; subst hγ; rfl
  isplitl [Htoks]
  · subst hγ; unfold leasingToks; simp only [↓reduceIte]; iexact Htoks
  isplitr
  · unfold leasingCloseFn
    imodintro
    iintro %Φ' Hop' HΦ'
    iapply hClose «$r0_ptr» γ pfx $$ [$Hpkg $Hlkv $Hcanc $Hop']
    inext
    iintro -
    iexact HΦ'
  iexact Herr

end proof

end leasing
end EtcdGrove
end Perennial
