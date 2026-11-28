/-
Proof of `Spec/go_etcd_io/etcd/client/v3/Client__dialWithBalancer.lean` (item 5, client construction).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Client__dialWithBalancer
public import Spec.go_etcd_io.etcd.client.v3.Client__Endpoints
public import Spec.go_etcd_io.etcd.client.v3.Client__dialWithBalancerForKey

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem Client.dialWithBalancer.wp_proof
    (wp_Endpoints : Client.Endpoints.spec (GF := GF) (hG := hG))
    (wp_dialWithBalancerForKey : Client.dialWithBalancerForKey.spec (GF := GF) (hG := hG)) :
    Client.dialWithBalancer.spec (GF := GF) (hG := hG) := by
  intro c cfg cr r esl eps atb P n cx
  wp_start as ⟨Hlt, #Hc, #Hcfg, #Hdo, #Hatb, #Htb, #Hcr, #Heps, #Hesl, %Hplain, #Hr, Hro, #Hcx⟩
  wp_auto
  wp_apply wp_Endpoints c $$ [$Hc $Hlt] as %esl' ⟨Hlt, %eps', Hesl', Heq⟩
  ihave %Heq' := Heq $$ Heps Hesl
  subst Heq'
  simp only [go_etcd_io.etcd.client.v3.defaultChannelKey]
  (try wp_auto)
  wp_apply wp_dialWithBalancerForKey c cfg cr cx go!"default" r esl' _ atb P n
    $$ [$Hpkg $Hlt $Hc $Hcfg $Hdo $Hatb $Htb $Hcr $Hesl' $Hro] as %conn %err Hres
  · ipureintro; exact Hplain
  iapply HΦ
  iexact Hres

end proof

end EtcdGrove
end Perennial
