/- The internal simple-provider path of authStore.WithRoot. -/
module
public import Proof.go_etcd_io.etcd.server.v3.auth.RootValues
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__Revision
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error
public import Spec.google_golang_org.grpc.metadata.New

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 8192

noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

theorem auth.authStore.WithRoot.wp_proofOn [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hRev : auth.authStore.Revision.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hLog : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hMD : metadata.New.spec (GF := GF) (hG := hG))
    (hIn : metadata.NewIncomingContext.spec (GF := GF) (hG := hG))
    (hWV : _root_.Perennial.context.WithValue.spec (GF := GF) (hG := hG)) :
    auth.authStore.WithRoot.specOn (GF := GF) (hG := hG) := by
  intro st γa RD ctx cd
  wp_start as ⟨HRD, #Hst, #Hsrc, #Hctx, #Hfrom, #HIE⟩
  ihave #Hcp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hmdp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata $$ []
  · iPkgInit
  ihave #Hzp : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hbg := rootCtx_bg ctx cd $$ [$Hcp $Hctx $Hfrom]
  wp_method_call; wp_call
  (try wp_auto)
  wp_method_call
  wp_apply HIE $$ HRD as %b ⟨HRD, -⟩
  cases b
  · (try wp_auto)
    iapply HΦ; iframe HRD; iexists none; iframe Hbg
    ipureintro; left; rfl
  iunfold rootStore at Hst
  icases Hst with ⟨⟨%R, #Hinv⟩, %p, %hp, #Htp, #Hsimple⟩
  (try wp_auto)
  rw [decide_eq_false hp]
  (try wp_auto)
  wp_apply hWV ctx indexKey _ 1 indexKey_comparable as %qi ⟨#Hci, #Hki, #Hvi⟩
  (try wp_auto)
  iunfold rootSource at Hsrc
  wp_apply Hsrc $$ %p [] as %pre %err Hres
  icases Hres with (⟨%hs, Hfresh⟩ | %he)
  · obtain ⟨hpre, rfl⟩ := hs
    (try wp_auto)
    wp_apply hWV (rootCtxAt qi) prefixKey _ 1 prefixKey_comparable as %qp ⟨#Hcpr, #Hkp, #Hvp⟩
    ihave Hval := root_assignValues ctx qi qp pre $$ [$Hcp $Hci $Hki $Hvi $Hcpr $Hkp $Hvp]
    (try wp_auto)
    wp_apply hRev st R (.on γa) none $$ [] as %rev -
    · iframe Hinv; iunfold authOwnOpt; itrivial
    (try wp_auto)
    wp_apply tokenSimple.assign.wp_proofAt p γa (rootCtxAt qp) go!"root" rev (W64 0) pre hpre
      $$ [$Hsimple $Hval Hfresh] as -
    · iunfold tokFresh; iexact Hfresh
    ihave #Hauth : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
    · iPkgInit
    ihave Hai : (authInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hauth
    icases Hai with ⟨-, -, -, -, -, #Hfield, -⟩
    (try wp_auto)
    wp_apply (wp_map_make1 (K := GoString) (V := GoString) go.string go.string) as %mp Hm
    (try wp_auto)
    wp_apply (wp_mapInsert (K := GoString) (V := GoString) go.string) $$ Hm as Hm
    (try wp_auto)
    wp_apply hMD mp (simpleTok pre (W64 0)) $$ [Hm] as %md #Hmd
    · iExactEq Hm; rfl
    (try wp_auto)
    wp_apply hIn ctx md as %q ⟨#Hf, #Hk, #Hv⟩
    (try wp_auto)
    iapply HΦ; iframe HRD; iexists some (simpleTok pre (W64 0))
    isplitl []
    · iapply rootCtx_token ctx cd q _ _ ⟨pre, W64 0, rfl, hpre⟩
      iframe Hcp Hctx Hfrom Hmd; iunfold rootFields; iframe Hf Hk Hv
    ipureintro; right; exact ⟨pre, rfl⟩
  · cases err with
    | nil => exact (he rfl).elim
    | ok ei =>
      iunfold authInv at Hinv
      icases Hinv with ⟨-, -, ⟨%lg, #Hlg, #Hl⟩, -⟩
      (try wp_auto)
      wp_apply hErr as %f -
      (try wp_auto)
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl ⟨-, -⟩
      (try wp_auto)
      wp_apply hLog lg $$ [$Hl]
      (try wp_auto)
      iapply HΦ; iframe HRD; iexists none; iframe Hbg
      ipureintro; left; rfl

end Perennial.EtcdGrove
