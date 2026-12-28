/-
`(*clientv3.kv).Put(ctx, key, val, opts...)` with the reply owned (#100, 2026-12-19): `kv.Put.spec` with `client.putRespMsgK` in place of
`putRespMsg`, its previous key-value's `Key` field owned, as the registered reply model hands it out (`client/v3/InvKVConn.lean`;
evidence `examples/axiomcx/respkvown`): what `client/v3/namespace`'s wrapper writes (`unprefix…Response`). The one
proved spec of `kv.Put` (`kv.Put.wp_proofO`); `kv.Put.spec` is its corollary (`kv.Put.spec_of_specO`: `client.putRespMsgK_persist`), as
`kv.Get.specO`. Not linked by `etc/gen-link.py`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kv__Put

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

/-- `kv.Put.spec` with the reply's key-values' `Key` fields owned (see the file header), and the client's update told that no `NOSPACE`
alarm was on when it fires (`kvOpAu1S`, `spaceOffAt`; #102 item 16). -/
abbrev kv.Put.specO : Prop :=
  ∀ (kv : Loc) (γ : KVNames) (wl : Option KVWl) (dup : Bool) (ctx : GoInterfaceOk)
    (ctx_desc : context.ContextDesc (IProp GF)) (key val : GoString) (opts_sl : GoSlice)
    (opts : List (OpFull → OpFull)) (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (isKvW kv γ wl dup ∗
      ctxOk ctx ctx_desc ∗ ctxErrClient ctx ctx_desc ∗ optsAt opts_sl opts ∗
      ⌜¬ (opPutModel key val opts).putPanics ∧ (opPutModel key val opts).t = W64 2 ∧
        (putWireOf (opPutModel key val opts)).leaseID = W64 0 ∧
        KVOp.inWO wl (.put (putWireOf (opPutModel key val opts)))⌝ ∗
      □?dup (kvOpAu1S γ (.put (putWireOf (opPutModel key val opts))) Q) ∗
      ⌜opSizeOk (opPutModel key val opts)⌝) }}
    (App (App (App (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Put")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #val)) (Val #opts_sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ (m : PutRespM) (σ : KVState), client.putRespMsgK resp m ∗ Q σ ∗
        ⌜m.hdr.revision = W64 ((σ.rev + 1 : Nat) : Int) ∧
          m.prev = (if (putWireOf (opPutModel key val opts)).base.prevKV then
            (σ.store.lookup (putWireOf (opPutModel key val opts)).key).map (KVRec.toKv (putWireOf (opPutModel key val opts)).key) else none) ∧
          kvRevFits (σ.rev + 1) ∧ kvLogOk σ ∧
          kvLogOk (kvOpStep (.put (putWireOf (opPutModel key val opts))) σ) ∧
          ¬ putRefusedAt (putWireOf (opPutModel key val opts)) σ⌝ ∗
        kvRevLb γ m.hdr.revision) ∨
      (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err ∗
        (⌜dup = false⌝ -∗ ∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
          ⌜d ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ d ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
          (⌜d = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ -∗
            ∃ σ : KVState, Q σ ∗ ⌜putRefusedAt (putWireOf (opPutModel key val opts)) σ⌝)))) }}

/-- **`kv.Put.spec` is a corollary**: the reply's message persisted (`client.putRespMsgK_persist`), an update told less (`writeAu_told`). -/
theorem kv.Put.spec_of_specO (h : kv.Put.specO (GF := GF) (hG := hG)) : kv.Put.spec (GF := GF) (hG := hG) := by
  intro api γ wl dup ci cd key val sl gs Q
  iintro %Φ ⟨#Hp, Hlt, #Hkv, #Hctx, #Hce, #Hopts, %Hm, Hu, %Hsz⟩ HΦ
  iapply wp_fupd
  ihave Hu := (intuitionisticallyIf_mono (writeAu_told γ _ Q)) $$ Hu
  iapply (h api γ wl dup ci cd key val sl gs Q) $$ [Hlt Hu]
  · iframe Hp Hlt Hkv Hctx Hce Hopts Hu
    ipureintro; exact ⟨Hm, Hsz⟩
  inext
  iintro %resp %err ⟨Hlt, Hout⟩
  icases Hout with (⟨%He, %m, %σ, Hm, Hr⟩ | Herr)
  · imod client.putRespMsgK_persist _ _ $$ Hm with #Hm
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
