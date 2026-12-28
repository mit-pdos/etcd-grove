/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/discovery__registerSelf.lean` over `registerSelf` (`discovery.go`).
Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__registerSelf
public import Spec.context.WithTimeoutBackgroundMd
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Ops
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__logAndBackoffForRetry
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.getMemberKey
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.go_etcd_io.etcd.client.v3.kv__Put
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Logger__Info

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery
  go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Assumptions]

set_option maxHeartbeats 1600000 in
theorem discovery.registerSelf.wp_proof
    (hWT : context.WithTimeoutBackgroundMd.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (wp_Put : EtcdGrove.kv.Put.spec (GF := GF) (hG := hG))
    (wp_Error : EtcdGrove.zap.Error.spec (GF := GF) (hG := hG))
    (wp_String : EtcdGrove.zap.String.spec (GF := GF) (hG := hG))
    (wp_Warn : EtcdGrove.zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_Info : EtcdGrove.zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_backoff : discovery.logAndBackoffForRetry.spec (GF := GF) (hG := hG))
    (wp_key : getMemberKey.spec (GF := GF) (hG := hG))
    (wp_idString : EtcdGrove.types.ID.String.spec (GF := GF) (hG := hG)) :
    discovery.registerSelf.spec (GF := GF) (hG := hG) := by
  intro d dc dq t tok id γ dup contents htok hcon
  unfold discTextOk at htok hcon
  iloeb as IH
  wp_start as ⟨Hlt, Hd, #Hputs⟩
  ihave #Hinit := discInit_of_isPkgInit $$ Hpkg
  ihave #Hnr : globalAddr nRetries ↦□ W64 4294967295 $$ []
  · iunfold discInit at Hinit
    icases Hinit with ⟨-, #H, -⟩; iexact H
  ihave ⟨%xtm, #Hxtm, #Hxtmok⟩ := discErr_ok (X := ErrTooManyRetries) (m := go!"discovery: too many retries")
    (by simp [discErrMsgs]) $$ Hinit
  ihave #Pty : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  iunfold ownDisc at Hd
  icases Hd with ⟨%lg, %cl, %clk, %n0, Hd⟩
  iNamed Hd
  ihave #Hcli' := Hcli
  iunfold discCli at Hcli'
  icases Hcli' with ⟨⟨%api, #HKV, #Hkv⟩, -, -⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hputs' := Hputs
  iunfold discPuts at Hputs'
  iunfold regPut at Hputs'
  icases Hputs' with ⟨%Q, #HAU, #HQ⟩
  have hidl := types.idStr_length id
  have hkl := memberKey_length tok (types.idStr id)
  try wp_auto
  wp_apply context.wp_Background
  try wp_auto
  wp_apply (client.wp_WithTimeout_bgMd hWT wp_ErrAny hAs _) $$ []
    as %cctx %cd %cancel ⟨#Hcancel, #Hok, #Hce, -, -, -⟩
  try wp_auto
  wp_apply wp_idString id as %ids %hids
  subst hids
  try wp_auto
  wp_apply wp_key tok (types.idStr id) (by omega)
  try wp_auto
  have hpo := regPut_ok (memberKey tok (types.idStr id)) contents
  wp_apply (wp_Put api γ none dup cctx cd (memberKey tok (types.idStr id)) contents slice.nil [] Q) $$ [Hlt]
    as %resp %err ⟨Hlt, Hout⟩
  · iframe Hlt
    iframe #
    isplitl []
    · iapply optsAt_nil
    isplitl []
    · ipureintro; exact ⟨hpo.1, hpo.2.1, rfl, by intro w h; cases h⟩
    isplitl []
    · rw [hpo.2.2]
      cases dup <;> simp only [intuitionisticallyIf, Bool.false_eq_true, ↓reduceIte] <;> (try imodintro) <;> iexact HAU
    ipureintro; exact regPut_size _ _ (by omega) (by omega)
  try wp_auto
  wp_apply Hcancel
  try wp_auto
  icases Hout with (⟨%Herr, %mp, %σ, -, Hq, -, -⟩ | ⟨%Herr, -, -⟩)
  · subst Herr
    imod HQ $$ %σ Hq with #Hpast
    try wp_auto
    try wp_auto
    wp_apply wp_String as %g1 -
    try wp_auto
    wp_apply wp_String as %g2 -
    try wp_auto
    wp_apply wp_slice_literal (l := [g1, g2])
    isplitr
    · ipureintro; rfl
    iintro %gsl -
    try wp_auto
    wp_apply wp_Info lg _ _ $$ []
    · iframe #
    try wp_auto
    iapply HΦ
    iframe Hlt
    isplitl [Htmo Hret]
    · iunfold ownDisc
      iexists lg, cl, clk, _
      iframe
      iframe #
    ileft
    isplitr
    · ipureintro; rfl
    iexists kvOpStep (.put (putKeyOp (memberKey tok (types.idStr id)) contents)) σ
    iframe Hpast
    ipureintro
    exact reg_put (memberKey_pfx tok id) σ
  · obtain ⟨Hne, Hnull⟩ := Herr
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
    try wp_auto
    wp_apply wp_String as %f1 -
    try wp_auto
    wp_apply wp_Error as %f2 -
    try wp_auto
    wp_apply wp_slice_literal (l := [f1, f2])
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    try wp_auto
    wp_apply wp_Warn lg _ _ $$ []
    · iframe #
    try wp_auto
    ihave Hd : ownDisc d dc dq t tok id γ dup $$ [Hret Htmo]
    · iunfold ownDisc
      iexists lg, cl, clk, _
      iframe
      iframe #
    iclear Hlg Hlgo Htok Hid Hc Hcli Hcfg Hclk Hclko
    wp_method_call
    wp_call
    iunfold ownDisc at Hd
    icases Hd with ⟨%lg, %cl, %clk, %n1, Hd⟩
    iNamed Hd
    try wp_auto
    wp_if_destruct
    · try wp_auto
      wp_apply wp_backoff d dc dq t tok id γ dup _ $$ [Hret Htmo] as Hd
      · iunfold ownDisc
        iexists lg, cl, clk, _
        iframe
        iframe #
      try wp_auto
      wp_method_call
      wp_apply IH $$ [Hlt Hd] as %err1 ⟨Hlt, Hd, Hpost⟩
      · iframe Hlt Hd
        iframe #
      try wp_auto
      iapply HΦ
      iframe Hlt Hd
      iexact Hpost
    · try wp_auto
      iapply HΦ
      iframe Hlt
      isplitl [Hret Htmo]
      · iunfold ownDisc
        iexists lg, cl, clk, _
        iframe
        iframe #
      iright
      iapply discErr_readable (X := ErrTooManyRetries) (m := go!"discovery: too many retries") (by simp [discErrMsgs]) _ $$ Hinit Hxtm

end proof

end v3discovery
end EtcdGrove
end Perennial
