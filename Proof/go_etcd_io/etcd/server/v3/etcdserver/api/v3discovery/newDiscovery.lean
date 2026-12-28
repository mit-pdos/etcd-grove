/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/newDiscovery.lean` over `newDiscovery`
(`discovery.go`). Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.newDiscovery
public import Spec.go_etcd_io.etcd.client.v3.New
public import Spec.go_etcd_io.etcd.client.v3.NewClientConfig
public import Spec.go_uber_org.zap.NewNop
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__With
public import Perennial.Spec.strings.Join
public import Spec.github_com.jonboulle.clockwork.NewRealClock

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [cl_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Assumptions]

theorem newDiscovery.wp_proof (wp_NewNop : EtcdGrove.zap.NewNop.spec (GF := GF) (hG := hG))
    (wp_String : EtcdGrove.zap.String.spec (GF := GF) (hG := hG))
    (wp_Join : _root_.Perennial.strings.Join.spec (GF := GF) (hG := hG))
    (wp_With : EtcdGrove.zap.Logger.With.spec (GF := GF) (hG := hG))
    (wp_NewClientConfig : EtcdGrove.clientv3.NewClientConfig.spec (GF := GF) (hG := hG))
    (wp_New : EtcdGrove.clientv3.New.specN (GF := GF) (hG := hG))
    (wp_clock : EtcdGrove.clockwork.NewRealClock.spec (GF := GF) (hG := hG)) :
    newDiscovery.spec (GF := GF) (hG := hG) := by
  intro _S _ok _hX _ lg dc dq dqs dqa C au eps V P id γ dup Hoff
  wp_start as ⟨Hlt, #Hlg, Hdc, Hcfg, #Hserv⟩
  iunfold discCfgOk at Hcfg
  icases Hcfg with ⟨Hsec, Hau, %Heps, #Hcfgok, #Hauth⟩
  ihave #Hepsl : C.ConfigSpec'.Endpoints' ↦*□ eps $$ []
  · iunfold clientCfgOkN, clientCfgOkRest at Hcfgok
    icases Hcfgok with ⟨⟨#H, -⟩, -⟩
    iapply (show ((clientConfigOf C.ConfigSpec' au).Endpoints' ↦*□ eps : IProp GF) ⊢ C.ConfigSpec'.Endpoints' ↦*□ eps from .rfl) $$ H
  try wp_auto
  wp_bind (If _ _ _)
  wp_if_join (fun v => iprop(⌜v = executeVal⌝ ∗ ∃ lg' : Loc, lg_ptr ↦ lg' ∗ zapLoggerOk lg')) with [lg]
  · try wp_auto
    wp_apply wp_NewNop as %l #Hl
    try wp_auto
    isplitr
    · first | itrivial | (ipureintro; rfl)
    iexists l; iframe; iframe #
  · try wp_auto
    isplitr
    · first | itrivial | (ipureintro; rfl)
    iexists lg; iframe
    iunfold zapLoggerOrNil at Hlg
    icases Hlg with (%h | #h)
    · exact absurd h (by assumption)
    · iexact h
  iintro %v ⟨%hv, %lg', lg, #Hlgo⟩
  subst hv
  icases dcfg_strs dc dq C $$ Hdc with ⟨Htk, Hep, Hback⟩
  try wp_auto
  wp_apply wp_String as %f1 -
  try wp_auto
  wp_apply wp_Join C.ConfigSpec'.Endpoints' eps DFrac.discard go!"," $$ [] as -
  · iframe #
    ipureintro; exact Heps
  try wp_auto
  wp_apply wp_String as %f2 -
  try wp_auto
  wp_apply wp_slice_literal (l := [f1, f2])
  isplitr
  · ipureintro; rfl
  iintro %fsl ⟨Hfsl, -⟩
  try wp_auto
  wp_apply wp_With $$ [Hfsl] as %lg2 #Hlg2
  · iframe Hfsl; iframe #
  try wp_auto
  ihave Hdc := Hback $$ Htk Hep
  icases dcfg_spec dc dq C $$ Hdc with ⟨Hcs, Hback⟩
  wp_apply wp_NewClientConfig _ lg2 dq dqs dqa C.ConfigSpec' au $$ [Hcs Hsec Hau] as %c ⟨Hc, Hcs, Hsec, Hau⟩
  · iframe
  ihave Hdc := Hback $$ Hcs
  try wp_auto
  wp_apply wp_New (clientConfigOf C.ConfigSpec' au) eps V P Hoff $$ [Hlt] as %cl %err ⟨Hlt, Hres⟩
  · iframe Hlt
    iframe #
  icases Hres with (⟨%He, Hnc, Hct, -⟩ | %He)
  · subst He
    iunfold discServes at Hserv
    imod Hserv $$ %cl Hnc Hct with #Hcli
    icases dcfg_strs dc dq C $$ Hdc with ⟨Htk, Hep, Hback⟩
    try wp_auto
    wp_apply +noauto wp_clock as %clk #Hclk
    iapply wp_fupd
    try wp_auto
    irename «$r0» => Hd0
    iStructNamed Hd0
    ipersist lg
    ipersist clusterToken
    ipersist memberID
    ipersist c
    ipersist cfg
    ipersist clock
    ihave Hdc := Hback $$ Htk Hep
    icases dcfg_tmo dc dq C $$ Hdc with ⟨Htmo, Hback⟩
    imodintro
    iapply HΦ
    iframe Hlt
    isplitl [Hsec Hau]
    · iunfold discCfgOk
      iframe
      iframe #
      ipureintro; exact Heps
    ileft
    isplitr
    · ipureintro; rfl
    iframe Hback
    iunfold ownDisc
    iexists _, _, _, _
    iframe
    iframe #
  · obtain ⟨Hne, rfl, Htot⟩ := He
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
    try wp_auto
    iapply HΦ
    iframe Hlt
    isplitl [Hsec Hau]
    · iunfold discCfgOk
      iframe
      iframe #
      ipureintro; exact Heps
    iright
    iframe Hdc
    ipureintro; exact ⟨Hne, Htot⟩

end proof

end v3discovery
end EtcdGrove
end Perennial
