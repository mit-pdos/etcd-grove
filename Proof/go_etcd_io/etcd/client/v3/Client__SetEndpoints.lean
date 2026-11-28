/-
Proof of `Spec/go_etcd_io/etcd/client/v3/Client__SetEndpoints.lean` (item 5, client construction).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Client__SetEndpoints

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

theorem Client.SetEndpoints.wp_proof : Client.SetEndpoints.spec (GF := GF) (hG := hG) := by
  intro c mu M γk esl0 sl eps dq
  wp_start as ⟨#Hmu, #Hguard, Heps, HM, #Hsl, Hhalf⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard mu (chanLockR c M γk) $$ [$Hsync $Hguard] as ⟨Hwl, HR⟩
  iunfold chanLockR at HR
  icases HR with ⟨%m, Hm, -, Hk⟩
  icombine Hm Hhalf gives %Hmeq
  subst Hmeq
  (try wp_auto)
  -- the pool, empty: no resolver to update
  wp_apply (wp_map_for_range (K := GoString) (V := go_etcd_io.etcd.client.v3.channel)
    (fun _ _ => iprop(True))) $$ HM
  iintro %keys %Hkeys
  obtain ⟨Hmem, Hsize, -⟩ := Hkeys
  isplitl []
  · itrivial
  isplitl []
  · iintro !> %i %key %v %h -
    obtain ⟨-, h2⟩ := h
    simp at h2
  iintro - HM
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Unlock_guard mu (chanLockR c _ γk) $$ [$Hsync $Hwl Hm Hk]
  · iunfold chanLockR; iexists _; iframe Hm Hk; ipureintro; left; rfl
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
