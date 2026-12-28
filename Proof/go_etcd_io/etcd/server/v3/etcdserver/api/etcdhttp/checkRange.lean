/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/checkRange.lean`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.checkRange
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Range
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Attach

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

theorem etcdhttp.checkRange.wp_proof
    (hAttach : EtcdServer.Attach.spec (GF := GF) (hG := hG))
    (hRange : EtcdServer.Range.spec (GF := GF) (hG := hG)) :
    etcdhttp.checkRange.spec (GF := GF) (hG := hG) := by
  intro ctx s E ρ γr fl serializable γg nv c Q F
  wp_start as ⟨#Hs, #Hctx, Hcall, #Hdep, #HF⟩
  ihave #Hs' := Hs
  iunfold etcdhttp.healthReadSrv at Hs'
  icases Hs' with ⟨#Hreq, #Hrd, #Halb, -, -, -, -, #Hsc⟩
  ihave %hon := isServerReadM_authOn _ s E γr $$ Hrd
  have hany : E.authMode ≠ .any := by obtain ⟨γa, h⟩ := hon; rw [h]; intro h'; cases h'
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold etcdhttp.healthCall at Hcall
  icases Hcall with ⟨⟨%hnv, HA⟩, Hlg, #Hc, Hrr, HRD⟩
  iunfold srvAttachRes at HA
  icases HA with ⟨Hwr, Htk, Htok⟩
  ihave #Hctx' := Hctx
  iunfold etcdhttp.healthCtx at Hctx'
  icases Hctx' with ⟨⟨%cd, #Hcd⟩, -⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply hAttach s γg ctx cd $$ [$Hwr $Htok] as %ctx' %detach %err ⟨Hwr, Hatt⟩
  · iframe #
  icases Hatt with (⟨%he, Hat, ⟨%cc, %γ', %hcc, #Hcc, #Hfrom⟩, #Hdet⟩ | ⟨#Herr, #Hstop, Htok⟩)
  rotate_left
  · -- the server is stopping
    ihave %hfl : ⌜fl = true⌝ $$ [Htk]
    · cases fl with
      | true => ipureintro; rfl
      | false =>
        obtain rfl := hnv rfl
        ihave %hF := srvStoreRight_stopped γg E.γ E.γlv $$ [$Htk $Hstop]
        exact hF.elim
    ihave %he : ⌜err ≠ GoInterface.nil⌝ $$ []
    · iunfold txn.errVarIs at Herr
      icases Herr with ⟨%e, -, %h⟩
      ipureintro; subst h; intro h; cases h
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl he
      | ok ei => exact ⟨ei, rfl⟩
    (try wp_auto)
    iapply HΦ
    isplitl
    · iunfold etcdhttp.healthCall
      iframe Hlg Hc Hrr HRD
      isplitr
      · ipureintro; exact hnv
      iunfold srvAttachRes; iframe Hwr Htk Htok
    iright
    iunfold etcdhttp.healthReadErr
    isplitr
    · ipureintro; exact he
    iright
    isplitr
    · ipureintro; exact hfl
    iright; iexact Herr
  subst he hcc
  ihave #Hctx2 := etcdhttp.healthCtx_from ctx cc _ $$ [$Hctx $Hcc $Hfrom]
  wp_auto_lc 1
  iapply fupd_wp
  imod srvStoreRight_take γg E.γ E.γlv nv $$ [$Htk $Hat] with ⟨HR, Hback⟩
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 HR with HR
  imodintro
  iunfold srvReqRd at HR
  icases HR with ⟨Hrds, Hlv⟩
  imod etcdhttp.healthReqIs_alloc «$a1_ptr» _ serializable rfl $$ [$«$a1»] with ⟨#Hreqis, #HreqC⟩
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hpub0
  ihave ⟨⟨%cd1, #Hisc⟩, #Hlib, #Hspc, #Htr⟩ := etcdhttp.healthCtx_range cc $$ []
  · iframe #
  ihave ⟨%tok, #Htok'⟩ := auth.ctxToken_of_libCtxOk cc $$ Hlib
  ihave #HtokN : □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok cc) tok) $$ []
  · iintro !> -; iexact Htok'
  ihave Hcall : srvRdCall s E γr c $$ [Hrds Hlg Hrr HRD]
  · iunfold srvRdCall; iframe Hrds Hlg Hrr HRD Hc
  wp_apply +noauto (hRange s E ρ γr c cc cd1 tok «$a1_ptr» (etcdhttp.healthOp serializable) none false Q F 0 hany)
      $$ [Hcall] as %resp %err ⟨Hcall, Hout⟩
  · iframe Hcall
    iframe Hreq Hrd Halb Hpub0 Hisc Hlib Hspc HtokN Htr Hreqis HreqC HF
    isplitl []; · iunfold traceutil.ownTraceOpt; itrivial
    isplitl []; · ipureintro; exact etcdhttp.healthOp_sortTarget serializable
    iExactEq Hdep; rfl
  iunfold srvRdCall at Hcall
  icases Hcall with ⟨Hrds, Hlg, -, Hrr, HRD⟩
  iapply fupd_wp
  imod Hback $$ [Hrds Hlv] with ⟨Htk, Hat⟩
  · inext; iunfold srvReqRd; iframe Hrds Hlv
  ihave Hout : |={⊤}=> ((⌜err = GoInterface.nil⌝ ∗ etcdhttp.healthReadOk E γr c F Q serializable) ∨
        etcdhttp.healthReadErr fl serializable err) $$ [Hout]
  · icases Hout with (⟨⟨%he, -⟩, -, Hok⟩ | ⟨⟨-, %he⟩, -, -, -, #Hw, -⟩)
    · subst he
      ihave #Hok' := etcdhttp.healthReadOk_of s E _ γr c F serializable resp Q $$ Hrd Hok
      imodintro; ileft; iframe Hok'; ipureintro; rfl
    · imod etcdhttp.healthRead_err s E ρ γr fl 0 tok serializable err he $$ Hs Hw with #He
      imodintro; iright; iexact He
  imod Hout with Hout
  imodintro
  wp_auto
  wp_apply Hdet $$ Hat
  iintro Htok
  (try wp_auto)
  iapply HΦ
  iframe Hout
  iunfold etcdhttp.healthCall
  iframe Hlg Hc Hrr HRD
  isplitr
  · ipureintro; exact hnv
  iunfold srvAttachRes; iframe Hwr Htk Htok

end proof

end EtcdGrove
end Perennial
