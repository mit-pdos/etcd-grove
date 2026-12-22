/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__restoreAlarms.lean`. Lean-first (no Rocq
counterpart); placed at the server-construction unit's stage N0 (2026-10-16), unit N1's to prove.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__restoreAlarmsObs
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.NewAlarmBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.NewAlarmStoreObs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.restoreAlarms.wp_proof
    (hAB : schema.NewAlarmBackend.spec (GF := GF) (hG := hG))
    (hAS : v3alarm.NewAlarmStore.spec (GF := GF) (hG := hG)) :
    EtcdServer.restoreAlarms.spec (GF := GF) (hG := hG) := by
  intro s lg d W Pk qo a0 dq S r hS hhas
  wp_start as ⟨#Hlg, #HlgnnZ, Hbe, #Hb, Ho, Hwb, Hwb2, Hpl, Htk, Hrb, Hct, Ha0, %Hal⟩
  ihave %Hlgnn := zapLoggerOk_ne_null _ $$ HlgnnZ
  wp_auto
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hapkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm $$ []
  · iPkgInit
  wp_apply hAB lg _ $$ [] as %ab ⟨%abl, %Hab, #Habl, #Habb, %Hablnn⟩
  wp_apply hAS lg ab abl d W Pk qo S r [] (· = []) hS hhas rfl $$ [Ho Hwb Hwb2 Hpl Htk Hrb Hct]
    as %a %err ⟨⟨%Herr, %Hann⟩, Ho, Hpl, Htk, Hrb, Hct, #Has, Hon, #Hap⟩
  · iframe #; iframe Ho Hwb Hwb2 Hpl Htk Hrb Hct
    ipureintro; exact ⟨Hlgnn, Hab, Hablnn, Hal, List.nodup_nil⟩
  rw [alarmBk_nil]
  ihave Hon : alarmEmpty a d.be $$ [Hon]
  · iunfold alarmEmpty; iexact Hon
  subst Herr
  wp_auto
  iapply HΦ
  iframe Ho Hbe Hpl Htk Hrb Hct
  isplitr
  · ipureintro; rfl
  iexists a
  iframe
  iframe #
  ipureintro; exact Hann

theorem EtcdServer.restoreAlarms.wp_proofObs
    (hAB : schema.NewAlarmBackend.spec (GF := GF) (hG := hG))
    (hAS : v3alarm.NewAlarmStore.specObs (GF := GF) (hG := hG)) :
    EtcdServer.restoreAlarms.specObs (GF := GF) (hG := hG) := by
  intro s lg d W Pk qo a0 dq S r Pr Q hS hhas
  wp_start as ⟨#Hlg, #HlgnnZ, Hbe, #Hb, Ho, Hwb, Hwb2, Hpl, Htk, Hrb, Hct, Ha0, %Hal, Hupd, Hcb⟩
  ihave %Hlgnn := zapLoggerOk_ne_null _ $$ HlgnnZ
  wp_auto
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hapkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm $$ []
  · iPkgInit
  wp_apply hAB lg _ $$ [] as %ab ⟨%abl, %Hab, #Habl, #Habb, %Hablnn⟩
  ihave Hcb : backend.alarmSyncObs d.γB d.P W Pk Pr d.be qo S (r.insert go!"alarm" (alarmBk [])) Q $$ [Hcb]
  · rw [alarmBk_nil]; iexact Hcb
  wp_apply hAS lg ab abl d W Pk qo S r [] Pr Q (· = []) hS hhas rfl $$ [Ho Hwb Hwb2 Hpl Htk Hrb Hct Hupd Hcb]
    as %a %err ⟨⟨%Herr, %Hann⟩, Ho, Hpl, Htk, Hrb, HQ, Hct, #Has, Hon, #Hap⟩
  · iframe #; iframe Ho Hwb Hwb2 Hpl Htk Hrb Hct Hupd Hcb
    ipureintro; exact ⟨Hlgnn, Hab, Hablnn, Hal, List.nodup_nil⟩
  rw [alarmBk_nil]
  ihave Hon : alarmEmpty a d.be $$ [Hon]
  · iunfold alarmEmpty; iexact Hon
  subst Herr
  wp_auto
  iapply HΦ
  iframe Ho Hbe Hpl Htk Hrb HQ Hct
  isplitr
  · ipureintro; rfl
  iexists a
  iframe
  iframe #
  ipureintro; exact Hann

end proof

end EtcdGrove
end Perennial
