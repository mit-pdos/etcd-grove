/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/countRange.lean` (etcd-grove#100).
Lean-first (no Rocq counterpart).

The request context (`context.WithTimeout(context.Background(), RequestTimeout)`); the options
`WithRange(end)`, `WithCountOnly()` (`optsAt_pair`); `cli.Get` is `(*kv).Get` through the client's `KV` field
(`isKv_of_kvClientAt`, `ptr_Get_unfold`), by `kv.Get.spec` with the caller's read update; `cancel()`; on
`nil` the reply's `Count`, the count of the selection at the state the update fired at (the current store:
the get asks no revision), else `0, false`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.countRange
public import Spec.go_etcd_io.etcd.client.v3.kv__Get
public import Spec.go_etcd_io.etcd.client.v3.WithRange
public import Spec.go_etcd_io.etcd.client.v3.WithCountOnly
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas
public import Perennial.Spec.context.Background

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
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
theorem countRange.wp_proof
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_WithRange : EtcdGrove.WithRange.spec (GF := GF) (hG := hG))
    (wp_WithCountOnly : EtcdGrove.WithCountOnly.spec (GF := GF) (hG := hG))
    (wp_Get : kv.Get.spec (GF := GF) (hG := hG)) :
    countRange.spec (GF := GF) (hG := hG) := by
  intro π cl api eps V Γ key e Q hauth hsz hAs
  wp_start as ⟨Hlt, #Hkc, #Hau⟩
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hkc' := Hkc
  iunfold kvClientAt at Hkc'
  icases Hkc' with ⟨-, -, #Hkvf, -⟩
  ihave #Hkv := isKv_of_kvClientAt cl api eps V Γ hauth $$ Hkc
  (try wp_auto)
  -- `ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)`
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %cctx %ccd %ccancel ⟨#Hccancel, #Hcctx, #Hcce, -⟩
  (try wp_auto)
  -- the options
  wp_apply (wp_WithRange e) as %f1 #Hf1
  wp_apply wp_WithCountOnly as %f2 #Hf2
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  ipersist Hosl
  ihave #Hopts := optsAt_pair (GF := GF) _ ([f1, zero_val GoFunc].set (sint.nat (W64 (0 + 1))) f2) f1 f2
      (withRangeM e) withCountOnlyM rfl $$ [Hosl Hf1 Hf2]
  · iframe #
  ihave #Hopts' := optsAt_res _ _ iprop(True) $$ Hopts
  (try wp_auto)
  -- `cli.Get(ctx, key, opts...)`
  rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Get_unfold.method_unfold]
  wp_pures
  wp_auto
  have hser : (rangeWireOf (opGetModel key (countGetOpts e))).base.serializable = false := by
    simp [rangeWireOf, opGetModel, opFold, countGetOpts, withRangeM, withCountOnlyM, OpFull.getInit,
      txn.rangeOpOf, OpFull.newOp, OpModel.zero]
  have hss : (opGetModel key (countGetOpts e)).base.sortSet = false := by
    first | rfl | simp [opGetModel, opFold, countGetOpts, withRangeM, withCountOnlyM, OpFull.getInit,
      OpFull.newOp, OpModel.zero]
  have hpan : ¬ opGetPanics (countGetOpts e) ∧ (opGetModel key (countGetOpts e)).t = W64 1 := by
    refine ⟨?_, ?_⟩
    · unfold opGetPanics opFold OpFull.newOp countGetOpts withRangeM withCountOnlyM
      simp
    · first | rfl | simp [opGetModel, opFold, countGetOpts, withRangeM, withCountOnlyM, OpFull.getInit]
  have hszo : opSizeOk (opGetModel key (countGetOpts e)) := by
    unfold opSizeOk
    simp [opGetModel, opFold, countGetOpts, withRangeM, withCountOnlyM, OpFull.getInit, OpFull.newOp,
      OpModel.zero]
    omega
  ihave #Hsort : sortNamesIf (GF := GF) (opGetModel key [withRangeM e, withCountOnlyM]).base.sortSet $$ []
  · rw [show (opGetModel key [withRangeM e, withCountOnlyM]).base.sortSet = false from hss]
    iapply sortNamesIf_false
  wp_apply (wp_Get api Γ.kv false cctx ccd key _ [withRangeM e, withCountOnlyM] iprop(True) Q) $$ [Hlt]
    as %resp %err ⟨Hlt, -, Hout⟩
  · (try iframe Hlt)
    iframe #
    isplitl []
    · ipureintro; exact hpan
    isplitl []
    · imodintro
      iright
      isplitl []
      · ipureintro; exact hser
      iunfold kvReadAu at Hau
      iunfold kvAu at Hau
      iexact Hau
    ipureintro; exact hszo
  (try wp_auto)
  wp_apply Hccancel
  icases Hout with (⟨%Herr, %m, %σ, #Hm, #HQ, %Hsel⟩ | ⟨%Herr, -⟩)
  · subst Herr
    (try isimp only [hser, Bool.false_eq_true, ↓reduceIte] at HQ)
    iunfold rangeRespMsg at Hm
    icases Hm with ⟨%Hnn, %h, %sl, %ps, #Hh, #Hhf, #Hkvf', #Hsl, #Hkvs, #Hmore, #Hcount⟩
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iright
    isplitl []
    · ipureintro; rfl
    iexists σ
    iframe HQ
    ipureintro
    have hc := Hsel.2.2.1
    simp [KVState.readRev, withRangeM, OpFull.getInit, OpFull.newOp, OpModel.zero, opGetModel, opFold,
      countGetOpts] at hc ⊢
    exact hc
  · cases err with
    | nil => exact absurd rfl Herr.1
    | ok ei =>
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      ileft
      ipureintro; rfl

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
