/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/lib/etcdstart/NewClients.lean` (2026-10-23; linkv3p's
`newClient` proof until then, the partition plan's S3a). Lean-first (no Rocq counterpart). `New` over
`clientCfgOk` of the configuration's literal (the endpoints read-only, one dial option,
`grpc.WithNoProxy()`'s since 2026-11-24, no TLS, no credentials, the logger; `DialTimeout` and the
keepalive pair unconstrained, the default retries); the client's `cfg` field, from `New`'s post, gives
`clientNoProxy`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NewClients

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]

/-- Both clients send the same anonymous configuration. Keep the part of the
constructor's result needed by the caller alongside the read-only configuration. -/
private theorem NewClients.wp_proofAt
    (wp_WithNoProxy : grpc.WithNoProxy.spec (GF := GF) (hG := hG))
    (eps : GoSlice) (addrs : List GoString) (lg : Loc) (V : client.WEnv GF)
    (Htb : threadBound GF ≤ 2 ^ 30) (Hplain : plainEndpoints addrs)
    (S : Loc → go_etcd_io.etcd.client.v3.Config → IProp GF) (Q : Loc → IProp GF)
    (wp_New : ∀ [ThreadBoundLe GF (2 ^ 30)] (cfg : go_etcd_io.etcd.client.v3.Config),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
          isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗
          (clientCfgOk cfg addrs ∗ clientAuthPre cfg addrs (fun _ => iprop(False))) }}
        (App (Val (@! go_etcd_io.etcd.client.v3.New)) (Val #cfg))
      {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗
          ((⌜err = GoInterface.nil⌝ ∗ S cl cfg) ∨
          ⌜err ≠ GoInterface.nil ∧ cl = null⌝) }})
    (keep : ∀ cl cfg, S cl cfg ⊢ clientF cl go!"cfg" ↦□ cfg ∗
      (⌜cfg.Token' = [] ∧ cfg.Username' = go!"" ∧ cfg.Password' = go!""⌝ -∗ clientNoProxy cl -∗ Q cl)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗ tracingOff ∗
        levelTok 0 ∗ (zapLoggerOk lg ∗ eps ↦*□ addrs) }}
      (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NewClients))
        (Val #eps)) (Val #lg))
    {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗
        ((⌜err = GoInterface.nil⌝ ∗ Q cl) ∨
        ⌜err ≠ GoInterface.nil ∧ cl = null⌝) }} := by
  wp_start as ⟨#Htracing, Hlt, #Hzlg, #Heps⟩
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Pg : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  wp_auto
  -- (2026-11-24) `[]grpc.DialOption{grpc.WithNoProxy()}`, read-only from here on
  wp_apply wp_WithNoProxy as %o #Ho
  wp_apply wp_slice_literal (V := GoInterface) [o]
  try (isplitr; (ipureintro; rfl))
  iintro %dol ⟨Hdol, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  (try wp_auto)
  imod ownSlice_persist _ _ _ $$ Hdol with #Hdol
  -- `clientv3.New(Config{Endpoints: eps, DialTimeout: ..., DialKeepAliveTime: ..., Logger: lg})`
  haveI : ThreadBoundLe GF (2 ^ 30) := ⟨Htb⟩
  wp_apply wp_New $$ [$Hlt] as %cl %cerr ⟨Hlt, Hcl⟩
  · iframe #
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
      refine ⟨?_, ?_⟩
      · exact Hplain
      · simp
    iapply clientAuthPre_anon; rfl
  icases Hcl with (⟨%Hcerr, HP⟩ | %Hcfail)
  · subst Hcerr
    icases keep cl _ $$ HP with ⟨#Hcfg, HQ⟩
    -- the client dials with no proxy: its configuration's one option is `WithNoProxy()`'s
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
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    iapply HQ
    · ipureintro; exact ⟨rfl, rfl, rfl⟩
    iexact HNP
  · obtain ⟨Hcerr, Hnull⟩ := Hcfail
    iapply HΦ
    iframe Hlt
    iright
    ipureintro; exact ⟨Hcerr, Hnull⟩

theorem NewClients.wp_proof (wp_New : clientv3.New.spec (GF := GF) (hG := hG))
    (wp_WithNoProxy : grpc.WithNoProxy.spec (GF := GF) (hG := hG)) :
    NewClients.spec (GF := GF) (hG := hG) := by
  intro eps addrs lg V Htb Hplain
  refine NewClients.wp_proofAt wp_WithNoProxy eps addrs lg V Htb Hplain
    (fun cl cfg => iprop(isNewClient cl addrs V ∗ clientTokAt cl addrs (fun _ => iprop(False)) ∗
      clientF cl go!"cfg" ↦□ cfg)) _ (fun cfg =>
      wp_New cfg addrs V (fun _ => iprop(False))) ?_
  intro cl cfg
  iintro ⟨#Hnc, #Htok, #Hcfg⟩
  iframe Hcfg
  iintro %H #HNP
  iframe Hnc Htok HNP
  iexists cfg
  iframe Hcfg
  ipureintro; exact H

theorem NewClients.wp_proofMaint (wp_New : clientv3.New.maintSpec (GF := GF) (hG := hG))
    (wp_WithNoProxy : grpc.WithNoProxy.spec (GF := GF) (hG := hG)) :
    NewClients.maintSpec (GF := GF) (hG := hG) := by
  intro Htb eps ep lg V Hplain Hp
  refine NewClients.wp_proofAt wp_WithNoProxy eps [ep] lg V (ThreadBoundLe.le (GF := GF) _) (plainEndpoints_singleton ep Hplain)
    (fun cl cfg => iprop(isNewClient cl [ep] V ∗ clientTokAt cl [ep] (fun _ => iprop(False)) ∗
      clientF cl go!"cfg" ↦□ cfg ∗ clientMaintenance cl [ep] cfg)) _
    (fun cfg => wp_New cfg [ep] V (fun _ => iprop(False))) ?_
  intro cl cfg
  iintro ⟨#Hnc, #Htok, #Hcfg, HM⟩
  iframe Hcfg
  iintro %H #HNP
  iframe Hnc Htok HNP
  isplitr
  · iexists cfg; iframe Hcfg; ipureintro; exact H
  iapply clientMaintenance_singleton cl ep cfg H.2.1 Hp $$ HM

/-- `NewClients` with the client's `Maintenance` at any endpoints, from `New.maintSpec`. -/
theorem NewClients.wp_proofRemote (wp_New : clientv3.New.maintSpec (GF := GF) (hG := hG))
    (wp_WithNoProxy : grpc.WithNoProxy.spec (GF := GF) (hG := hG)) :
    NewClients.remoteSpec (GF := GF) (hG := hG) := by
  intro eps addrs lg V Htb Hplain
  refine NewClients.wp_proofAt wp_WithNoProxy eps addrs lg V Htb Hplain
    (fun cl cfg => iprop(isNewClient cl addrs V ∗ clientTokAt cl addrs (fun _ => iprop(False)) ∗
      clientF cl go!"cfg" ↦□ cfg ∗ clientMaintenance cl addrs cfg)) _
    (fun cfg => wp_New cfg addrs V (fun _ => iprop(False))) ?_
  intro cl cfg
  iintro ⟨#Hnc, #Htok, #Hcfg, #HM⟩
  iframe Hcfg
  iintro %H #HNP
  iframe Hnc Htok HNP
  iexists cfg
  iframe Hcfg HM
  ipureintro; exact H

/-- `NewClients` with the client's `KV` field owned (etcd-grove#100, `kvFieldO`), from `New.specO`. -/
theorem NewClients.wp_proofO (wp_New : clientv3.New.specO (GF := GF) (hG := hG))
    (wp_WithNoProxy : grpc.WithNoProxy.spec (GF := GF) (hG := hG)) :
    NewClients.specO (GF := GF) (hG := hG) := by
  intro eps addrs lg V Htb Hplain
  refine NewClients.wp_proofAt wp_WithNoProxy eps addrs lg V Htb Hplain
    (fun cl cfg => iprop(kvFieldO cl addrs iprop(isNewClient cl addrs V ∗
      clientTokAt cl addrs (fun _ => iprop(False)) ∗ clientMaintenance cl addrs cfg) ∗
      clientF cl go!"cfg" ↦□ cfg)) _ (fun cfg =>
      wp_New cfg addrs V (fun _ => iprop(False))) ?_
  intro cl cfg
  iintro ⟨HF, #Hcfg⟩
  iframe Hcfg
  iintro %H #HNP
  iapply (kvFieldO_mono cl addrs _ _)
  iframe HF
  iintro ⟨#Hnc, #Htok, -⟩
  iframe Hnc Htok HNP
  iexists cfg
  iframe Hcfg
  ipureintro; exact H

end proof

end etcdstart
end EtcdGrove
end Perennial
