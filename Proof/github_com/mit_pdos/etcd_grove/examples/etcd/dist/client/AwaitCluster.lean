/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/AwaitCluster.lean`: the client
(`newClient.spec`; on its failure, `false`), the deferred `Close` (`Client.Close.spec`, at `clientCoreAt_of_new`),
then the loop of `readyTries` tries, each the request timeout's context (`client.wp_WithTimeout_bg`),
`cli.Get(ctx, "dist/ready")` through the `KV` field by `kv.Get.spec` at the client's `isKv`
(`kvClient_of_new`, `isKv_of_kvClientAt`), the cancel, and on `nil` `true`, else `time.Sleep`. A liveness wait:
the read learns nothing, so it is made with no read update (`kv.Get.spec`'s trivial `Q`; the spec's
`kvReadAu` is not needed). Lean-first (no Rocq counterpart); K12 S5.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AwaitCluster
public import Spec.go_etcd_io.etcd.client.v3.kv__Get
public import Spec.go_etcd_io.etcd.client.v3.Client__Close
public import Perennial.Spec.context.Background
public import Perennial.Spec.time.Sleep
public import Spec.context.ErrAny
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 1600000 in
theorem AwaitCluster.wp_proof
    (wp_newClient : newClient.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_KV_Get : kv.Get.spec (GF := GF) (hG := hG))
    (wp_Close : EtcdGrove.Client.Close.spec (GF := GF) (hG := hG))
    (wp_Sleep : time.Sleep.spec (GF := GF) (hG := hG)) :
    AwaitCluster.spec (GF := GF) (hG := hG) := by
  intro π eps epsL Γ hne Htb Hpe hauth
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty := Or.inr (by go_type_set)
  wp_start as ⟨Hlt, #Heps, #Hms, #Hau⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (wp_newClient eps epsL (Classical.choice hne) Htb Hpe) $$ [$Hlt] as %cl %cerr ⟨Hlt, Hc⟩
  · iframe #
  icases Hc with (⟨%Hcerr, #Hnc, -, #Hnp, -⟩ | %Hcfail)
  rotate_left
  · obtain ⟨Hcerr, -⟩ := Hcfail
    cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei => ?_
    wp_auto
    iapply HΦ; iframe Hlt
  subst Hcerr
  ihave #Hcore := clientCoreAt_of_new cl epsL (Classical.choice hne) $$ [Hnc Hnp]
  · iframe #
  ihave ⟨%api, #Hkc⟩ := kvClient_of_new cl epsL (Classical.choice hne) Γ $$ [Hnc Hnp Hms]
  · iframe #
  ihave #Hkc' := Hkc
  iunfold kvClientAt at Hkc'
  icases Hkc' with ⟨-, -, #Hkvf, -⟩
  ihave #Hkv := isKv_of_kvClientAt cl api epsL (Classical.choice hne) Γ hauth $$ Hkc
  ihave #Hnil := optsAt_nil (GF := GF)
  ihave #Hres := optsAt_res slice.nil [] iprop(True) $$ Hnil
  (try wp_auto)
  ihave HI : (∃ (k : w64), "t" ∷ t_ptr ↦ k ∗ "Hlt" ∷ levelTok 0 : IProp GF) $$ [t Hlt]
  · iexists _
    iframe
  wp_for HI
  by_cases hk : sint.Z k < sint.Z (W64 60)
  · simp only [decide_eq_true hk, ↓reduceIte]
    (try wp_auto)
    wp_apply context.wp_Background
    (try wp_auto)
    wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
      as %ectx %ecd %ecancel ⟨#Hecancel, #Hectx, #Hece, -⟩
    (try wp_auto)
    rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Get_unfold.method_unfold]
    wp_pures
    wp_auto
    wp_apply (wp_KV_Get api Γ.kv false ectx ecd go!"dist/ready" slice.nil [] iprop(True)
        (fun _ => iprop(True))) $$ [Hlt]
      as %resp %err ⟨Hlt, -, Hout⟩
    · (try iframe Hlt)
      iframe #
      isplitl []
      · itrivial
      isplitl []
      · rw [show (opGetModel go!"dist/ready" []).base.sortSet = false from rfl]
        iapply sortNamesIf_false
      isplitl []
      · ipureintro; exact ⟨by simp [opGetPanics, opFold, OpFull.newOp, OpModel.zero], rfl⟩
      isplitl []
      · imodintro; ileft; ipureintro; rfl
      ipureintro
      exact opSizeOk_opGetModel (K := 16) (E := 0) (V := 0) (optsKeep_nil _ _ _) (by decide) (by decide)
    (try wp_auto)
    wp_apply Hecancel
    icases Hout with (⟨%Herr, -⟩ | ⟨%Herr, -⟩)
    · subst Herr
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      wp_apply wp_Close as %ce -
      · iframe #
      (try wp_auto)
      iapply HΦ
      iframe Hlt
    · cases err with
      | nil => exact absurd rfl Herr.1
      | ok e =>
        (try wp_auto)
        wp_apply wp_Sleep
        (try wp_auto)
        wp_for_post
        iframe
        iexists _
        iframe
  · simp only [decide_eq_false hk, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    wp_apply wp_Close as %ce -
    · iframe #
    (try wp_auto)
    iapply HΦ
    iframe Hlt

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
