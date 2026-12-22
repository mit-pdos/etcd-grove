/- Lean-first (no Rocq counterpart).

# `cli.Put`/`cli.Delete` of the mirror workload across machines (#102 item 8, 2026-12-22)

The promoted methods of `New`'s client at the cluster's KV (`kvCallsAt`), from the client's specs `kv.Put.spec` and
`kv.Delete.spec` taken as hypotheses, for a caller that reads nothing of the write's outcome: the write's one-shot
update has no result. Of a put's reply, its message and that its
revision is positive.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kv__Put
public import Spec.go_etcd_io.etcd.client.v3.kv__Delete
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MirrorWorkDefs
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist

section calls
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 800000 in
/-- **`cli.Put(ctx, key, val)`** of a key of the workload's prefix. -/
theorem wp_mirPut (wp_Put : kv.Put.spec (GF := GF) (hG := hG)) (cl api : Loc) (Γ : DistView) (γh : GName)
    (σ₀ : KVState) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (key val : GoString)
    (hk : mirrorPfx <+: key) (hsz : opSizeOk (opPutModel key val [])) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
        kvCallsAt cl api Γ ∗ mirKV (Gg := hG.goose_globalGS) Γ.kv γh σ₀ ∗ ctxOk ci cd ∗ ctxErrClient ci cd }}
      (App (App (App (App (Val (cl @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!!
          go!"Put")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #val)) (Val #slice.nil))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ m : PutRespM, putRespMsg resp m ∗ ⌜1 ≤ sint.Z m.hdr.revision⌝) ∨ ⌜err ≠ GoInterface.nil⌝) }} := by
  iintro %Φ ⟨#Pc, Hlt, #Hkc, #Hmi, #Hctx, #Hce⟩ HΦ
  iunfold kvCallsAt at Hkc
  icases Hkc with ⟨#Hkvf, #Hkv⟩
  ihave #Hopts := optsAt_nil (GF := GF)
  ihave Hau := mirWriteAu (Gg := hG.goose_globalGS) Γ.kv γh σ₀ (kvOpStep (.put (putKeyOp key val)))
    (pfxLocal_putKey _ _ _ hk) $$ Hmi
  rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Put_unfold.method_unfold]
  wp_pures
  wp_auto
  ihave #HkvW := client.isKv_W api Γ.kv none false $$ Hkv
  wp_apply (wp_Put api Γ.kv none false ci cd key val slice.nil [] (fun _ => iprop(True)))
    $$ [Hlt Hau] as %resp %err ⟨Hlt, Hout⟩
  · (try iframe Hlt)
    iframe #
    isplitl []
    · ipureintro
      refine ⟨?_, rfl, rfl, KVOp.inWO_none _⟩
      unfold opPutModel OpFull.putPanics opFold OpFull.putInit OpFull.newOp OpModel.zero
      simp
    isplitl [Hau]
    · simp only [show putWireOf (opPutModel key val []) = putKeyOp key val from rfl]
      iexact Hau
    ipureintro; exact hsz
  iapply HΦ
  iframe Hlt
  icases Hout with (⟨%Herr, %m, %σ, #Hm, -, %Hs, -⟩ | ⟨%Herr, -⟩)
  · ileft
    isplitl []
    · ipureintro; exact Herr
    iexists m
    iframe Hm
    ipureintro
    have hf := Hs.2.2.1.lt
    rw [Hs.1]; word
  · iright
    ipureintro; exact Herr.1

set_option maxHeartbeats 800000 in
/-- **`cli.Delete(ctx, key)`** of a key of the workload's prefix. -/
theorem wp_mirDelete (wp_Delete : kv.Delete.spec (GF := GF) (hG := hG)) (cl api : Loc) (Γ : DistView)
    (γh : GName) (σ₀ : KVState) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (key : GoString)
    (hk : mirrorPfx <+: key) (hsz : opSizeOk (opDeleteModel key [])) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
        kvCallsAt cl api Γ ∗ mirKV (Gg := hG.goose_globalGS) Γ.kv γh σ₀ ∗ ctxOk ci cd ∗ ctxErrClient ci cd }}
      (App (App (App (Val (cl @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!!
          go!"Delete")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #slice.nil))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 }} := by
  iintro %Φ ⟨#Pc, Hlt, #Hkc, #Hmi, #Hctx, #Hce⟩ HΦ
  iunfold kvCallsAt at Hkc
  icases Hkc with ⟨#Hkvf, #Hkv⟩
  ihave #Hopts := optsAt_nil (GF := GF)
  ihave Hau := mirWriteAu (Gg := hG.goose_globalGS) Γ.kv γh σ₀
    (kvOpStep (.deleteRange (deleteWireOf (opDeleteModel key [])))) (pfxLocal_deleteKey _ _ hk) $$ Hmi
  rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Delete_unfold.method_unfold]
  wp_pures
  wp_auto
  ihave #HkvW := client.isKv_W api Γ.kv none false $$ Hkv
  wp_apply (wp_Delete api Γ.kv none false ci cd key slice.nil [] (fun _ => iprop(True)))
    $$ [Hlt Hau] as %resp %err ⟨Hlt, -⟩
  · (try iframe Hlt)
    iframe #
    isplitl []
    · ipureintro
      refine ⟨?_, rfl, KVOp.inWO_none _⟩
      unfold opDeletePanics opGetPanics opDeleteModel OpFull.deletePanics opFold OpFull.deleteInit OpFull.newOp
        OpModel.zero
      simp
    ipureintro; exact hsz
  iapply HΦ
  iframe Hlt

end calls

end etcd_dist_client
end EtcdGrove
end Perennial

end
