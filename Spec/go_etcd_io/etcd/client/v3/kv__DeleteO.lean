/-
`(*clientv3.kv).Delete(ctx, key, opts...)` with the reply owned (#100, 2026-12-19): `kv.Delete.spec` with `client.delRespMsgK` in place of
`delRespMsg`, its previous key-values' `Key` fields owned, as the registered reply model hands it out (`client/v3/InvKVConn.lean`;
evidence `examples/axiomcx/respkvown`): what `client/v3/namespace`'s wrapper writes (`unprefix…Response`). The one
proved spec of `kv.Delete` (`kv.Delete.wp_proofO`); `kv.Delete.spec` is its corollary (`kv.Delete.spec_of_specO`: `client.delRespMsgK_persist`), as
`kv.Get.specO`. Not linked by `etc/gen-link.py`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kv__Delete

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `kv.Delete.spec` with the reply's key-values' `Key` fields owned (see the file header). -/
abbrev kv.Delete.specO : Prop :=
  ∀ (kv : Loc) (γ : KVNames) (wl : Option KVWl) (dup : Bool) (ctx : GoInterfaceOk)
    (ctx_desc : context.ContextDesc (IProp GF)) (key : GoString) (opts_sl : GoSlice)
    (opts : List (OpFull → OpFull)) (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (isKvW kv γ wl dup ∗
      ctxOk ctx ctx_desc ∗ ctxErrClient ctx ctx_desc ∗ optsAt opts_sl opts ∗
      ⌜¬ opDeletePanics key opts ∧ (opDeleteModel key opts).t = W64 3 ∧
        KVOp.inWO wl (.deleteRange (deleteWireOf (opDeleteModel key opts)))⌝ ∗
      □?dup (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ (kvOpStep (.deleteRange (deleteWireOf (opDeleteModel key opts))) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>) ∗
      ⌜opSizeOk (opDeleteModel key opts)⌝) }}
    (App (App (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Delete")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #opts_sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ (m : DelRespM) (σ : KVState), client.delRespMsgK resp m ∗ Q σ ∗
        ⌜m.deleted = W64 ((rangeIn σ.kvs (deleteWireOf (opDeleteModel key opts))).length : Int) ∧
          m.prevs = (if (deleteWireOf (opDeleteModel key opts)).base.prevKV then rangeIn σ.kvs (deleteWireOf (opDeleteModel key opts)) else []) ∧
          m.hdr.revision = W64 ((kvOpStep (.deleteRange (deleteWireOf (opDeleteModel key opts))) σ).rev : Int) ∧ kvRevFits (σ.rev + 1) ∧
          kvLogOk σ ∧ kvLogOk (kvOpStep (.deleteRange (deleteWireOf (opDeleteModel key opts))) σ)⌝) ∨
      (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err)) }}

/-- **`kv.Delete.spec` is a corollary**: the reply's message persisted (`client.delRespMsgK_persist`). -/
theorem kv.Delete.spec_of_specO (h : kv.Delete.specO (GF := GF) (hG := hG)) : kv.Delete.spec (GF := GF) (hG := hG) := by
  intro api γ wl dup ci cd key sl gs Q
  iintro %Φ Hpre HΦ
  iapply wp_fupd
  iapply (h api γ wl dup ci cd key sl gs Q) $$ Hpre
  inext
  iintro %resp %err ⟨Hlt, Hout⟩
  icases Hout with (⟨%He, %m, %σ, Hm, Hr⟩ | Herr)
  · imod client.delRespMsgK_persist _ _ $$ Hm with #Hm
    imodintro
    iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro; exact He
    iexists m, σ
    isplitl []
    · iexact Hm
    iexact Hr
  · imodintro
    iapply HΦ
    iframe Hlt
    iright
    iexact Herr

end spec

end EtcdGrove
end Perennial
