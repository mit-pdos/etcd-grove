/-
Lean-first (no Rocq counterpart).

# `quotaPut` of `examples/etcd/dist/client/quota.go` (#102 item 16)
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaPut
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Spec.context.WithTimeoutBackground
public import Spec.context.ErrAny
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaDefs
public import Spec.go_etcd_io.etcd.client.v3.kv__PutO

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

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
theorem quotaPut.wp_proof
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_Put : kv.Put.specO (GF := GF) (hG := hG)) :
    quotaPut.spec (GF := GF) (hG := hG) := by
  intro π Γ cl eps g σ₀ b key hAs hkey
  wp_start as ⟨Hlt, #Hcl, #Hinv, #Hb⟩
  iunfold quCl at Hcl
  icases Hcl with ⟨%Hauth, %api, %mp, %V, #Hkc, -, -⟩
  ihave #HcliKV := kvClientAt_kv cl api eps V Γ $$ Hkc
  ihave #Hkv := isKv_of_kvClientAt cl api eps V Γ Hauth $$ Hkc
  ihave #HkvW := client.isKv_W api Γ.kv none false $$ Hkv
  ihave #Hnil := optsAt_nil (GF := GF)
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, -⟩
  (try wp_auto)
  wp_apply (wp_slice_make2 (V := w8) (W64 16384)) as %vsl ⟨Hvsl, -⟩
  · ipureintro; decide
  ihave ⟨%v, Hvsl, %Hv⟩ : (∃ v : GoString, vsl ↦* v ∗ ⌜v.length = 16384⌝ : IProp GF) $$ [Hvsl]
  · iexists _
    iframe Hvsl
    ipureintro
    rw [List.length_replicate]
  (try wp_auto)
  wp_apply wp_bytes_to_string vsl v (DFrac.own 1) $$ [Hvsl] as -
  · iexact Hvsl
  (try wp_auto)
  have hsz : opSizeOk (opPutModel key v []) :=
    opSizeOk_opPutModel (K := 100) (E := 0) (V := 16384) (optsKeep_nil _ _ _) hkey (Nat.le_of_eq Hv) (by decide)
  ihave Hau := quWriteAu Γ.kv g σ₀ b (.put (putKeyOp key v)) key v (fun _ => rfl) rfl Hv $$ [Hinv Hb]
  · iframe #
  wp_apply (wp_Put api Γ.kv none false ctx cd key v slice.nil [] (fun _ => quPutQ g b key))
    $$ [Hlt Hau] as %resp %err ⟨Hlt, Hout⟩
  · (try iframe Hlt)
    iframe #
    isplitl []
    · ipureintro
      refine ⟨?_, rfl, rfl, KVOp.inWO_none _⟩
      unfold opPutModel OpFull.putPanics opFold OpFull.putInit OpFull.newOp OpModel.zero
      simp
    isplitl [Hau]
    · simp only [show putWireOf (opPutModel key v []) = putKeyOp key v from rfl]
      iexact Hau
    ipureintro; exact hsz
  (try wp_auto)
  wp_apply Hcancel
  (try wp_auto)
  iapply HΦ
  iframe Hlt
  icases Hout with (⟨%Herr, %m, %σ, -, #HQ, -⟩ | ⟨%Herr, #Hke, -⟩)
  · ileft
    iframe HQ
    ipureintro; exact Herr
  · iright
    iunfold quErr
    iunfold kvErr at Hke
    icases Hke with ⟨-, #Hst, -⟩
    iframe Hst
    ipureintro; exact Herr.1

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
