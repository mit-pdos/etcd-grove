/- Lean-first (no Rocq counterpart).

txnwork's `callRange`, `callPut`, `callDel` and `callTxn` **through the namespace wrapper** (etcd-grove#100): the
client's `KV` a view under `nsPfx` (`kvCliNs`), the caller's update at the request the view sends (the
prefixed one: `OpFull.pfx nsPfx`), on the raw state `σ`; a get's and a transaction's checked by the ordering
wrapper at the floor `R` (`getUpdO`, `txnUpdO`; #101 item 8). Each is txnwork's spec (`callRange.spec`,
`callPut.spec`, `callDel.spec`) with the model's output at the view of the state the update fired at
(`gstOf (viewSt nsPfx σ)`), when every key of `σ` is under the namespace (`NsKeys σ`). The requests fit a
gRPC message once prefixed (`opSizeOk` of the prefixed operation); a put's key is not empty (the wrapper's
`ErrEmptyKey`, a premise of `kvViewPut`). `Call_ns.spec`'s callees (`CallNs.lean`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsCallDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsView
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.RangeRefine
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CallDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open EtcdGrove.etcd_dist client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- `callRange` through the wrapper (see the file header). -/
abbrev callRange_ns.spec : Prop :=
  ∀ (cl : Loc) (γ : KVNames) (R : Int → IProp GF) (key e : GoString) (o : ROpt) (Q : KVState → IProp GF),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  key ≠ [] → optOkG o → opSizeOk ((opGetModel key (rangeOptsM e o)).pfx nsPfx) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvCliNs cl γ R ∗
      sortNamesOk ∗ getUpdO γ R Q) }}
    (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.callRange))
      (Val #cl)) (Val #key)) (Val #e)) (Val #o))
  {{ (y : Output), RET #y; levelTok 0 ∗ (⌜y = errOutput⌝ ∨
      ∃ (σ : KVState) (ym : OutM), □ Q σ ∗ outOwn y ym ∗
        ⌜(ym.res = [] ∧ ym.prev = []) ∧ (NsKeys σ → GoodSt (gstOf (viewSt nsPfx σ)) →
          outEqualL (rangeInM key e o) [] ym
            (mrunL (rangeInM key e o) (gstOf (viewSt nsPfx σ))).2.1 = true)⌝) }}

/-- `callPut` through the wrapper (see the file header). -/
abbrev callPut_ns.spec : Prop :=
  ∀ (cl : Loc) (γ : KVNames) (R : Int → IProp GF) (key val : GoString) (ign : w64) (prev : Bool)
    (Q : KVState → IProp GF),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  key ≠ [] → 0 ≤ sint.Z ign ∧ sint.Z ign < 4 →
  opSizeOk ((opPutModel key val (putOptsM ign)).pfx nsPfx) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvCliNs cl γ R ∗
      AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ (kvOpStep (.put (putWireOf ((opPutModel key val (putOptsM ign)).pfx nsPfx))) σ) ∗
          ⌜kvRoom σ⌝, COMM Q σ }>) }}
    (App (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.callPut)) (Val #cl))
      (Val #key)) (Val #val)) (Val #ign)) (Val #prev))
  {{ (y : Output), RET #y; levelTok 0 ∗ (⌜y = errOutput⌝ ∨
      ∃ (σ : KVState) (ym : OutM), Q σ ∗ outOwn y ym ∗
        ⌜NsKeys σ → ym = (mrunL (putIn key val ign prev) (gstOf (viewSt nsPfx σ))).2.1⌝) }}

/-- `callDel` through the wrapper (see the file header). -/
abbrev callDel_ns.spec : Prop :=
  ∀ (cl : Loc) (γ : KVNames) (R : Int → IProp GF) (key e : GoString) (prev : Bool) (Q : KVState → IProp GF),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  key ≠ [] → opSizeOk ((opDeleteModel key (delOptsM e)).pfx nsPfx) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvCliNs cl γ R ∗
      AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ (kvOpStep (.deleteRange
            (deleteWireOf ((opDeleteModel key (delOptsM e)).pfx nsPfx))) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>) }}
    (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.callDel)) (Val #cl))
      (Val #key)) (Val #e)) (Val #prev))
  {{ (y : Output), RET #y; levelTok 0 ∗ (⌜y = errOutput⌝ ∨
      ∃ (σ : KVState) (ym : OutM), Q σ ∗ outOwn y ym ∗
        ⌜NsKeys σ → GoodSt (gstOf (viewSt nsPfx σ)) →
          ym = (mrunL (delIn key e prev) (gstOf (viewSt nsPfx σ))).2.1⌝) }}

/-- `callTxn` through the wrapper, for a generated transaction (see the file header): the caller's update at
the prefixed wire transaction the view's `Commit` sends; its outputs as `callTxn.spec`'s, the apply's refusal
and the reply read at the view of the state the update fired at (`txnRefusedAt`, `txnOkAtW` of `txW m` at
`viewSt nsPfx σ`, under `NsKeys σ`), the handler's refusals of the caller's transaction. -/
abbrev callTxn_ns.spec : Prop :=
  ∀ (cl : Loc) (γ : KVNames) (R : Int → IProp GF) (x : Input) (m : InM) (Q : KVState → IProp GF),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → GenIn m → m.kind = W64 3 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      (inOwn x m ∗ kvCliNs cl γ R ∗ txnUpdO γ R (txnWireOf ((txnOfIn m).pfx nsPfx)) Q) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.callTxn)) (Val #cl))
      (Val #x))
  {{ (y : Output), RET #y; levelTok 0 ∗ (⌜y = errOutput⌝ ∨
      (∃ σ : KVState, Q σ ∗ outOwn y (failOutM (W64 1)) ∗
        ⌜txn.txnReadonly (txW m) = false ∧ (NsKeys σ → txnRefusedAt (txW m) (viewSt nsPfx σ))⌝) ∨
      (outOwn y (failOutM (W64 2)) ∗ ⌜∃ e : v3rpc.CheckErr,
        txnRefusal (txW m) = some e ∧ e.desc = go_etcd_io.etcd.cache.v3.dupKeyDesc⌝) ∨
      (outOwn y (failOutM (W64 3)) ∗ ⌜∃ e : v3rpc.CheckErr,
        txnRefusal (txW m) = some e ∧ e.desc = go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝) ∨
      ∃ (σ : KVState) (ok : Bool) (ms : List OpRespM) (rv : w64),
        txnResAt (txnWireOf ((txnOfIn m).pfx nsPfx)) Q σ ∗
        outOwn y { zOut with rev := rv, ok := ok, res := txnResL m (topTxL m) ok ms } ∗
        ⌜NsKeys σ → txnOkAtW (txW m) (viewSt nsPfx σ) ok ms rv⌝) }}

/-- `call` through the wrapper (txnwork's `call.spec` with `kvCliNs`, `callUpdNs` and `callResNs`; the model's
facts at the view of the state the update fired at, under `NsKeys`): `Call_ns.spec`'s callee. -/
abbrev call_ns.spec : Prop :=
  ∀ (cl : Loc) (γ : KVNames) (R : Int → IProp GF) (x : Input) (m : InM) (Q : KVState → IProp GF),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → GenIn m →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      (inOwn x m ∗ kvCliNs cl γ R ∗ sortNamesOk ∗ callUpdNs γ R m Q) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.call)) (Val #cl))
      (Val #x))
  {{ (y : Output), RET #y; levelTok 0 ∗ (⌜y = errOutput⌝ ∨
      ∃ ym : OutM, outOwn y ym ∗
        (⌜staticRef m ∧ outShape m ym ∧ ∀ st, (mrunL m st).1 = st ∧ outOkAt m st ym⌝ ∨
          ∃ σ : KVState, callResNs m Q σ ∗
            ⌜NsKeys σ → ¬ staticRef m → GoodSt (gstOf (viewSt nsPfx σ)) → leaseZ σ.kvs →
              outOkAt m (gstOf (viewSt nsPfx σ)) ym ∧ outShape m ym⌝)) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
