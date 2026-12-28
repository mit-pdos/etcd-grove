/-
Proof of `Spec/go_etcd_io/etcd/client/v3/Client__Dial.lean` (item 5, client construction).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Client__Dial
public import Spec.go_etcd_io.etcd.client.v3.internal.resolver.New
public import Spec.go_etcd_io.etcd.client.v3.Client__credentialsForEndpoint
public import Spec.go_etcd_io.etcd.client.v3.Client__dial
public import Spec.google_golang_org.grpc.WithResolvers
public import Proof.go_etcd_io.etcd.client.v3.internal.resolver.ResolverAt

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

theorem Client.Dial.wp_proof
    (wp_resolverNew : resolver.New.spec (GF := GF) (hG := hG))
    (wp_credentialsForEndpoint : Client.credentialsForEndpoint.spec (GF := GF) (hG := hG))
    (wp_WithResolvers : grpc.WithResolvers.spec (GF := GF) (hG := hG))
    (wp_dial : Client.dial.spec (GF := GF) (hG := hG))
    (wp_Build : resolver.EtcdManualResolver.Build.spec (GF := GF) (hG := hG)) :
    Client.Dial.spec (GF := GF) (hG := hG) := by
  intro c cfg cr esl ep atb P n
  wp_start as ⟨Hlt, #Hc, #Hcfg, #Hdo, #Hdir, #Hatb, #Htb, #Hcr, #Heps, #Hesl, %Hp1, %Hcr0⟩
  have Hplain := plainEndpoints_singleton ep Hp1
  ihave #Hgrpc : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  ihave #Hrp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.internal.resolver $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_credentialsForEndpoint c ep cr $$ [$Hcr]
  · ipureintro; exact Hp1
  wp_apply wp_slice_literal (V := GoString) [ep]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  ipersist Hsl
  (try wp_auto)
  wp_apply wp_resolverNew _ [ep] $$ [$Hrp $Hsl] as %r ⟨-, Hro, -⟩
  wp_apply wp_slice_literal (V := GoInterface) [resolverIface r]
  isplitr
  · ipureintro; rfl
  iintro %bl ⟨Hbl, -⟩
  ipersist Hbl
  (try wp_auto)
  wp_apply wp_WithResolvers _ [resolverIface r] $$ [$Hgrpc $Hbl] as %o #Ho
  wp_apply wp_slice_literal (V := GoInterface) [o]
  isplitr
  · ipureintro; rfl
  iintro %ol ⟨Hol, -⟩
  ipersist Hol
  (try wp_auto)
  ihave Hrb := etcdResolver_grpc (GF := GF) wp_Build r [ep] Hplain $$ [$Hrp $Hro]
  wp_apply wp_dial c cfg cr _ (resolverIface r) esl [ep] atb P n
    $$ [$Hlt $Hc $Hcfg $Hdo $Hdir $Hatb $Htb $Heps $Hesl $Hrb]
    as %conn %err Hres
  · isplitr
    · ipureintro; exact Hplain
    isplitr
    · iunfold dialOptsAt
      iexists [o]
      iframe Hol
      iapply BigSepL2.bigSepL2_singleton.2; iexact Ho
    ipureintro; exact Hcr0
  iapply HΦ
  iexact Hres

end proof

end EtcdGrove
end Perennial
