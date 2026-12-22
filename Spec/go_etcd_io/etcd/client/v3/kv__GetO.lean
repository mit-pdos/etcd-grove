/-
`(*clientv3.kv).Get(ctx, key, opts...)` with the reply owned (K8-25): `kv.Get.spec` with `rangeRespMsgO`
in place of `rangeRespMsg`, what `kv.Do.spec` gives (`kv.Get.spec` persists it, which a caller that
takes the reply's key-value slice, `kubernetes.Client.Get`/`List` over `listRespIs`, cannot use). The one
proved spec of `kv.Get` (`kv.Get.wp_proofO`, in `Proof/.../kv__Get.lean`); `kv.Get.spec` is its corollary
(`kv.Get.spec_of_specO`: `rangeRespMsgO_persist`). Not linked by `etc/gen-link.py`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kv__Get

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

/-- `kv.Get.spec` with the reply's message owned (`rangeRespMsgO`; see the file header), over `isKvW kv γ wl dup`
at any workload `wl` (a range does not depend on it; ledger 2026-12-19, KVO2): `kv.Get.spec`'s `isKv` gives it
(`isKv_W`). -/
abbrev kv.Get.specO : Prop :=
  ∀ (kv : Loc) (γ : KVNames) (wl : Option KVWl) (dup : Bool) (ctx : GoInterfaceOk)
    (ctx_desc : context.ContextDesc (IProp GF)) (key : GoString) (opts_sl : GoSlice)
    (opts : List (OpFull → OpFull)) (R : IProp GF) (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (isKvW kv γ wl dup ∗
      ctxOk ctx ctx_desc ∗ ctxErrClient ctx ctx_desc ∗ optsAtRes opts_sl opts R ∗ R ∗
      sortNamesIf (opGetModel key opts).base.sortSet ∗
      ⌜¬ opGetPanics opts ∧ (opGetModel key opts).t = W64 1⌝ ∗
      □ (⌜Q = fun _ => iprop(True)⌝ ∨ (⌜(rangeWireOf (opGetModel key opts)).base.serializable = false⌝ ∗
        AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>)) ∗
      ⌜opSizeOk (opGetModel key opts)⌝) }}
    (App (App (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Get")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #opts_sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (R ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ (m : RangeRespM) (σ : KVState), rangeRespMsgO resp m ∗
          (if (rangeWireOf (opGetModel key opts)).base.serializable then iprop(kvPast γ σ) else iprop(□ Q σ)) ∗
          ⌜sint.Z (rangeWireOf (opGetModel key opts)).base.rev ≤ (σ.rev : Int) ∧
            txn.srvRangeOk (rangeWireOf (opGetModel key opts)) (σ.at (σ.readRev (rangeWireOf (opGetModel key opts)).base.rev)).kvs m.kvs m.more ∧
            m.count = txn.srvCount (rangeWireOf (opGetModel key opts)) (σ.at (σ.readRev (rangeWireOf (opGetModel key opts)).base.rev)).kvs true ∧
            m.hdr.revision = W64 (σ.rev : Int) ∧ kvRevFits σ.rev ∧ kvLogOk σ⌝) ∨
        (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err))) }}

/-- **`kv.Get.spec` is a corollary**: the reply's message persisted (`rangeRespMsgO_persist`). -/
theorem kv.Get.spec_of_specO (h : kv.Get.specO (GF := GF) (hG := hG)) : kv.Get.spec (GF := GF) (hG := hG) := by
  intro api γ dup ci cd key sl gs R Q
  iintro %Φ ⟨#Hpi, Hlt, #Hkv, Hpre⟩ HΦ
  ihave #HkvW := isKv_W api γ none dup $$ Hkv
  iapply wp_fupd
  iapply (h api γ none dup ci cd key sl gs R Q) $$ [$Hpi $Hlt $HkvW $Hpre]
  inext
  iintro %resp %err ⟨Hlt, HR, Hout⟩
  icases Hout with (⟨%He, %m, %σ, Hm, HQ, %Hs⟩ | Herr)
  · imod rangeRespMsgO_persist _ _ $$ Hm with #Hm
    imodintro
    iapply HΦ
    iframe Hlt HR
    ileft
    isplitl []
    · ipureintro; exact He
    iexists m, σ
    iframe Hm HQ
    ipureintro; exact Hs
  · imodintro
    iapply HΦ
    iframe Hlt HR
    iright
    iexact Herr

end spec

end EtcdGrove
end Perennial
