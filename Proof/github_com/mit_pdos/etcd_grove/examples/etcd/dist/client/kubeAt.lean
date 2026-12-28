/- Lean-first (no Rocq counterpart); #102 item 15, 2026-12-24. The proof of `kubeAt`: the `Get` reads the state at the revision. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeAt
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeValue
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__GetV
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open mvcc (findKey)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

set_option maxHeartbeats 1600000 in
theorem kubeAt.wp_proof
    (wp_kubeValue : kubeValue.spec (GF := GF) (hG := hG))
    (h_get : kubernetes.kvGetFuture.law (GF := GF) (hG := hG))
    (wp_Get : kubernetes.Client.Get.specV (GF := GF) (hG := hG)) :
    kubeAt.spec (GF := GF) (hG := hG) := by
  intro ci cd kc key rev m o Γ γ γh σ₀ hk hcn hm
  wp_start as ⟨Hlt, #Hctx, #Hce, #Hkc, #HK, #Hwas⟩
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pkc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.kubernetes $$ []
  · iPkgInit
  ihave %Hr1 : ⌜0 ≤ sint.Z rev⌝ $$ []
  · iunfold kubeWas at Hwas
    icases Hwas with ⟨%σ', -, %h⟩
    ipureintro
    obtain ⟨h1, h2, -⟩ := h
    rw [h1]; word
  imod kubeReadAu0 (Gg := hG.goose_globalGS) γ Γ.kv γh σ₀ $$ HK with #Hau
  iunfold kubeCl at Hkc
  icases Hkc with ⟨%cl, #Hkc, #Hh⟩
  ihave Hkf := Hkc
  iStructNamed Hkf
  (try wp_auto)
  rw [method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty) (m := go!"Get")]
  wp_call
  (try wp_auto)
  wp_apply (wp_Get (go_etcd_io.etcd.client.v3.kubernetes.Client.mk cl
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty) #kc))
      (kubeView Γ) ci cd key ⟨rev⟩ (fun _ _ => kubeSaw (Gg := hG.goose_globalGS) γ γh σ₀ [] [])
      (kubeView_kvField Γ) (kubeView_rangeLaw h_get Γ) Hr1 hk) $$ [$Hlt] as %resp %err ⟨Hlt, Hout⟩
  · iframe #
    iintro %_ %_
    imodintro
    imodintro
    simp only [kubeView]
    iapply BigAndL.bigAndL_singleton.2
    iright; iexact Hau
  icases Hout with (⟨%He, %σ, #HQ, %Hσ, #Hkv⟩ | ⟨%He, -⟩)
  · subst He
    obtain ⟨-, hle, -, -⟩ := Hσ
    iunfold kubeSaw at HQ
    icases HQ with ⟨#Hs, -, -⟩
    ihave %Hf := kubeWas_read (Gg := hG.goose_globalGS) γh σ₀ σ key rev o hle $$ [Hwas Hs]
    · iframe #
    ihave #Hkv' : kubernetes.kvOut resp.KV' o $$ []
    · rw [← Hf]; iexact Hkv
    iclear Hkv
    irename Hkv' => Hkv
    (try wp_auto)
    wp_apply (wp_kubeValue resp.KV' o hcn) $$ []
    · iframe #
    (try wp_auto)
    cases o with
    | none =>
      (try simp only [kubeN, Option.map_none, Option.getD_none])
      (try wp_auto)
      iapply HΦ; iexact Hlt
    | some v =>
      have h1 := hcn.pos
      have h2 := hcn.lt
      iunfold kubernetes.kvOut at Hkv
      icases Hkv with ⟨%Hl, #Hkv⟩
      iunfold txn.kvIs at Hkv
      icases Hkv with ⟨%ks, %vs, -, -, -, #Hm, -⟩
      have hne : (W64 (kubeN (some v) : Int) : w64) ≠ W64 0 := by intro h; word
      have hvm := hm v rfl
      subst hvm
      (try wp_auto)
      (try simp only [hne])
      (try wp_auto)
      iapply HΦ; iexact Hlt
  · cases err with
    | nil => exact absurd rfl He
    | ok ei =>
      (try wp_auto)
      iapply HΦ; iexact Hlt

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
