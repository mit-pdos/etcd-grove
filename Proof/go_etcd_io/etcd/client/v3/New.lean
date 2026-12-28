/-
Proof of `Spec/go_etcd_io/etcd/client/v3/New.lean` (item 5, client construction).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.New
public import Spec.go_etcd_io.etcd.client.v3.newClient

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem clientv3.New.wp_proofMaint (wp_newClient : newClient.spec (GF := GF) (hG := hG)) :
    clientv3.New.maintSpec (GF := GF) (hG := hG) := by
  intro _ cfg eps V P
  wp_start as ⟨Hlt, #Hcfg, #Hauth⟩
  ihave #Hcfg' := Hcfg
  iunfold clientCfgOk at Hcfg'
  icases Hcfg' with ⟨#Heps, -, %Hpure, -⟩
  ihave %Hel := ownSlice_len _ _ _ $$ Heps
  wp_auto
  rw [decide_eq_false (show ¬ (cfg.Endpoints'.len = W64 0) by
    intro h; rw [h] at Hel; have h0 := Hel.1
    exact Hpure.1.1 (List.eq_nil_of_length_eq_zero (by rw [h0]; rfl)))]
  wp_auto
  ipersist cfg
  wp_apply wp_newClient cfg_ptr cfg eps V P $$ [$Hlt $cfg $Hcfg $Hauth] as %cl %err Hres
  · iframe #
  iapply HΦ
  iexact Hres

/-- `New` with the client's `KV` field owned (etcd-grove#100). -/
theorem clientv3.New.wp_proofO (wp_newClient : newClient.specO (GF := GF) (hG := hG)) :
    clientv3.New.specO (GF := GF) (hG := hG) := by
  intro _ cfg eps V P
  wp_start as ⟨Hlt, #Hcfg, #Hauth⟩
  ihave #Hcfg' := Hcfg
  iunfold clientCfgOk at Hcfg'
  icases Hcfg' with ⟨#Heps, -, %Hpure, -⟩
  ihave %Hel := ownSlice_len _ _ _ $$ Heps
  wp_auto
  rw [decide_eq_false (show ¬ (cfg.Endpoints'.len = W64 0) by
    intro h; rw [h] at Hel; have h0 := Hel.1
    exact Hpure.1.1 (List.eq_nil_of_length_eq_zero (by rw [h0]; rfl)))]
  wp_auto
  ipersist cfg
  wp_apply wp_newClient cfg_ptr cfg eps V P $$ [$Hlt $cfg $Hcfg $Hauth] as %cl %err Hres
  · iframe #
  iapply HΦ
  iexact Hres

/-- `New` with the fact `Authenticate` gave (#101 item 6). -/
theorem clientv3.New.wp_proofF (wp_newClient : newClient.specF (GF := GF) (hG := hG)) :
    clientv3.New.specF (GF := GF) (hG := hG) := by
  intro _ cfg eps V P F
  iintro %Φ Hpre HΦ
  iapply wp_fupd
  irevert HΦ
  irevert Hpre
  iintro ⟨#Hg, #Hg2, Hlt, #Hcfg, #Hauth, %Hne, #Hreg⟩ HΦ
  ihave #Hcfg' := Hcfg
  iunfold clientCfgOk at Hcfg'
  icases Hcfg' with ⟨#Heps, -, %Hpure, -⟩
  ihave %Hel := ownSlice_len _ _ _ $$ Heps
  wp_func_call
  wp_call
  wp_auto
  rw [decide_eq_false (show ¬ (cfg.Endpoints'.len = W64 0) by
    intro h; rw [h] at Hel; have h0 := Hel.1
    exact Hpure.1.1 (List.eq_nil_of_length_eq_zero (by rw [h0]; rfl)))]
  wp_auto
  ipersist cfg
  wp_apply wp_newClient cfg_ptr cfg eps V P (some F) $$ [$Hlt $cfg $Hcfg $Hauth] as %cl %err ⟨Hlt, Hres⟩
  · iframe #
    simp only [newAuthFact]
    iframe #
    ipureintro; exact Hne
  icases Hres with (⟨%He, H, #Hc, #HF⟩ | %He)
  · imod (kvFieldO_persist cl eps _) $$ H with ⟨#Hnc, #Htok, HM⟩
    imodintro
    iapply HΦ
    iframe Hlt
    ileft
    iunfold tokFact at HF
    iframe Hnc Htok Hc HM HF
    ipureintro; exact He
  · imodintro
    iapply HΦ
    iframe Hlt
    iright
    ipureintro; exact He

/-- `New.specN`: a configuration with no logger (#102 item 3, 2026-12-28). -/
theorem clientv3.New.wp_proofN (wp_newClient : newClient.specN (GF := GF) (hG := hG)) :
    clientv3.New.specN (GF := GF) (hG := hG) := by
  intro _S _ok _hX _ cfg eps V P Hoff
  iintro %Φ Hpre HΦ
  iapply wp_fupd
  irevert HΦ
  irevert Hpre
  iintro ⟨#Hg, #Hg2, Hlt, #Hcfg, #Hauth⟩ HΦ
  ihave #Hcfg' := Hcfg
  iunfold clientCfgOkN, clientCfgOkRest at Hcfg'
  icases Hcfg' with ⟨⟨#Heps, -, %Hpure, -⟩, -⟩
  ihave %Hel := ownSlice_len _ _ _ $$ Heps
  wp_func_call
  wp_call
  wp_auto
  rw [decide_eq_false (show ¬ (cfg.Endpoints'.len = W64 0) by
    intro h; rw [h] at Hel; have h0 := Hel.1
    exact Hpure.1.1 (List.eq_nil_of_length_eq_zero (by rw [h0]; rfl)))]
  wp_auto
  ipersist cfg
  wp_apply wp_newClient cfg_ptr cfg eps V P Hoff $$ [$Hlt $cfg $Hcfg $Hauth] as %cl %err ⟨Hlt, Hres⟩
  · iframe #
  icases Hres with (⟨%He, H, #Hc⟩ | %He)
  · imod (kvFieldO_persist cl eps _) $$ H with ⟨#Hnc, #Htok, HM⟩
    imodintro
    iapply HΦ
    iframe Hlt
    ileft
    iframe Hnc Htok Hc
    ipureintro; exact He
  · imodintro
    iapply HΦ
    iframe Hlt
    iright
    ipureintro; exact He

/-- Project the original interface for clients that do not use Maintenance. -/
theorem clientv3.New.wp_proof (wp_newClient : newClient.spec (GF := GF) (hG := hG)) :
    clientv3.New.spec (GF := GF) (hG := hG) := by
  intro _ cfg eps V P
  iintro %Φ Hpre HΦ
  iapply (clientv3.New.wp_proofMaint wp_newClient cfg eps V P) $$ Hpre
  inext
  iintro %cl %err ⟨Hlt, Hres⟩
  iapply HΦ
  iframe Hlt
  icases Hres with (⟨%He, Hcl, Htok, Hcfg', -⟩ | %Hfail)
  · ileft; iframe Hcl Htok Hcfg'; ipureintro; exact He
  iright; ipureintro; exact Hfail

end proof

end EtcdGrove
end Perennial
