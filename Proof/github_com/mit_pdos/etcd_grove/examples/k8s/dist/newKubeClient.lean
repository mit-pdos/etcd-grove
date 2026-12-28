/- Lean-first (no Rocq counterpart).
`newKubeClient(eps)`'s proof: the loop (invariant: the level-0 token), each turn `zap.NewNop()`,
`[]grpc.DialOption{grpc.WithNoProxy()}` (read-only) and `kubernetes.New` of the configuration's literal
(`clientCfgOk`: the endpoints read-only, the one `WithNoProxy` option, no TLS, no credentials; anonymous,
`clientAuthPre_anon`); on success its client returned, with `clientNoProxy` from the client's `cfg` field (as
`etcdstart.NewClients`), on failure `time.Sleep` and the next turn (as `client.ConnectRetry`). -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.newKubeClient
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.New
public import Spec.go_uber_org.zap.NewNop
public import Spec.google_golang_org.grpc.WithNoProxy
public import Perennial.Spec.time.Sleep
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.k8s

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : dist.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem newKubeClient.wp_proof
    (wp_kNew : kubernetes.New.spec (GF := GF) (hG := hG))
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (wp_WithNoProxy : grpc.WithNoProxy.spec (GF := GF) (hG := hG))
    (wp_Sleep : time.Sleep.spec (GF := GF) (hG := hG)) :
    newKubeClient.spec (GF := GF) (hG := hG) := by
  intro eps epsL V Htb Hpl
  wp_start as ⟨Hlt, #Heps⟩
  ihave #Pkc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.kubernetes $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Pgrpc : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  (try wp_auto)
  ihave HI : ("Hlt" ∷ levelTok 0 : IProp GF) $$ [Hlt]
  · iexact Hlt
  wp_for HI
  (try wp_auto)
  wp_apply wp_NewNop as %lg #Hlg
  (try wp_auto)
  wp_apply wp_WithNoProxy as %o #Ho
  wp_apply wp_slice_literal (V := GoInterface) [o]
  try (isplitr; (ipureintro; rfl))
  iintro %dol ⟨Hdol, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  (try wp_auto)
  imod ownSlice_persist _ _ _ $$ Hdol with #Hdol
  haveI : ThreadBoundLe GF (2 ^ 30) := ⟨Htb⟩
  wp_apply (wp_kNew _ epsL V (fun _ => iprop(False))) $$ [$Hlt] as %kc %cerr ⟨Hlt, Hcl⟩
  · ihave #Htracing : tracingOff (GF := GF) $$ []
    · iapply _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.tracingOff_of_init
      iPkgInit
    iframe #
    iunfold clientCfgOk
    simp only
    iframe #
    isplitr
    · isplitr
      · iexists 1
        isplitl []; rotate_left
        · iapply clientDirect_noProxy
        iunfold noProxyOptsAt, dialOptsAt
        iexists [o]
        iframe Hdol
        (try simp only [List.replicate_succ, List.replicate_zero])
        iapply BigSepL2.bigSepL2_singleton.2
        iexact Ho
      ipureintro
      refine ⟨Hpl, ?_⟩
      simp
    iapply clientAuthPre_anon; rfl
  icases Hcl with (⟨%Hcerr, %cl, #Hkc, #Hnc, -, #Hcfg⟩ | %Hcfail)
  · subst Hcerr
    ihave #HNP : clientNoProxy (GF := GF) cl $$ []
    · iunfold clientNoProxy
      iexists _, 1
      isplitr
      · ipureintro; omega
      isplitr
      · iexact Hcfg
      iunfold noProxyOptsAt, dialOptsAt
      iexists [o]
      (try simp only)
      iframe Hdol
      (try simp only [List.replicate_succ, List.replicate_zero])
      iapply BigSepL2.bigSepL2_singleton.2
      iexact Ho
    (try wp_auto)
    wp_for_post
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iexists cl
    iframe #
  · cases cerr with
    | nil => exact absurd rfl Hcfail
    | ok ei =>
      (try wp_auto)
      wp_apply wp_Sleep
      (try wp_auto)
      wp_for_post
      iframe

end proof

end k8s_dist
end EtcdGrove
end Perennial
