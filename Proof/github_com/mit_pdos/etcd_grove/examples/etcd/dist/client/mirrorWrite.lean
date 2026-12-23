/- Lean-first (no Rocq counterpart); #102 item 8, 2026-12-22.

The proof of `mirrorWrite`: each round's put (`wp_mirPut`) or delete (`wp_mirDelete`) of a key of the prefix, its
result dropped.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.mirrorWrite
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MirrorCallsDist
public import Spec.strconv.Itoa
public import Perennial.Spec.context.Background
public import Perennial.Proof.context.Link
public import Perennial.Proof.context.Results
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx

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

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem mirrorWrite.wp_proof
    (wp_Itoa : EtcdGrove.strconv.Itoa.spec (GF := GF) (hG := hG))
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_KV_Put : kv.Put.spec (GF := GF) (hG := hG))
    (wp_KV_Delete : kv.Delete.spec (GF := GF) (hG := hG)) :
    mirrorWrite.spec (GF := GF) (hG := hG) := by
  intro cl api i Γ γh σ₀ hAs
  wp_start as ⟨Hlt, #Hkc, #Hmi⟩
  ihave #HcliKV := kvCallsAt_kv cl api Γ $$ Hkc
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  (try wp_auto)
  ihave IB : (∃ (j : w64), "j" ∷ j_ptr ↦ j ∗ "Hlt" ∷ levelTok 0 : IProp GF) $$ [j Hlt]
  · iexists W64 0
    simp only [named]
    iframe
  wp_for IB
  wp_if_destruct
  · (try wp_auto)
    wp_apply wp_Itoa as %s %Hs
    have hlen : s.length ≤ 66 := by rw [Hs]; exact fmtInt_length_le _ _
    have hk : mirrorPfx <+: go!"mi/k" ++ s := ⟨go!"k" ++ s, by simp [mirrorPfx]⟩
    have hkl : (go!"mi/k" ++ s).length ≤ 70 := by
      rw [List.length_append]
      have : (go!"mi/k").length = 4 := rfl
      omega
    (try wp_auto)
    wp_apply wp_Background
    (try wp_auto)
    wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
      as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, -⟩
    (try wp_auto)
    wp_if_destruct
    · (try wp_auto)
      wp_apply (wp_mirDelete wp_KV_Delete cl api Γ γh σ₀ ctx cd (go!"mi/k" ++ s) hk
        (opSizeOk_opDeleteModel (K := 70) (E := 0) (V := 0) (optsKeep_nil _ _ _) hkl (by decide))) $$ [$Hlt]
        as %resp %err Hlt
      · iframe #
      (try wp_auto)
      wp_apply Hcancel
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1
      simp only [named]
      iframe
    · (try wp_auto)
      wp_apply wp_Itoa as %s1 %Hs1
      have hl1 : s1.length ≤ 66 := by rw [Hs1]; exact fmtInt_length_le _ _
      (try wp_auto)
      wp_apply wp_Itoa as %s2 %Hs2
      have hl2 : s2.length ≤ 66 := by rw [Hs2]; exact fmtInt_length_le _ _
      (try wp_auto)
      wp_apply (wp_mirPut wp_KV_Put cl api Γ γh σ₀ ctx cd (go!"mi/k" ++ s) _ hk
        (opSizeOk_opPutModel (K := 70) (E := 0) (V := 200) (optsKeep_nil _ _ _) hkl
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (by decide))) $$ [$Hlt]
        as %resp %err ⟨Hlt, -⟩
      · iframe #
      (try wp_auto)
      wp_apply Hcancel
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1
      simp only [named]
      iframe
  · (try wp_auto)
    iapply HΦ; iframe

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
