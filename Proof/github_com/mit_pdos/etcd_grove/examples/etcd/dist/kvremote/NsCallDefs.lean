/- Lean-first (no Rocq counterpart).

# `txnwork.Call` through the namespace wrapper: its client and its update (etcd-grove#100, 2026-12-19)

- `kvCliNs cl γ`: the client `cl`'s `KV` field, read-only, holds a view of etcd's KV `γ` under `nsPfx`
  (`kvViewAt`, `client/v3/namespace/KVView.lean`), as `NodeNS` leaves it (`cli.KV = Namespaced(c, cli.KV)`).
- `callUpdNs γ m Q`: txnwork's `callUpdM` with each atomic update at the request the view sends, prefixed
  (`OpFull.pfx`, `TxnModel.pfx` at `nsPfx`): what the view's `Get`, `Put`, `Delete` and `Commit` take. The state
  `σ` is the raw store's; the caller (`NodeNS`, which owns the store at `kvSysNs`) puts `⌜NsKeys σ⌝` into `Q`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CallInDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnCallDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NsKeys
public import Proof.go_etcd_io.etcd.client.v3.namespace.KVView

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI client go_etcd_io.etcd.server.v3.etcdserver
open EtcdGrove.etcd_dist

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A KV client of `γ` through the namespace wrapper** (see the file header). -/
def kvCliNs (cl : Loc) (γ : KVNames) : IProp GF :=
  iprop(∃ v : GoInterfaceOk, clientF cl go!"KV" ↦□ GoInterface.ok v ∗ kvViewAt v nsPfx γ none false)

instance kvCliNs_persistent (cl : Loc) (γ : KVNames) : Persistent (kvCliNs (GF := GF) cl γ) := by
  unfold kvCliNs; infer_instance

/-- **The update a call of `m` takes through the wrapper** (see the file header). -/
def callUpdNs (γ : KVNames) (m : InM) (Q : KVState → IProp GF) : IProp GF :=
  if m.kind = W64 0 then
    iprop(□ (⌜Q = fun _ => iprop(True)⌝ ∨
      AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>))
  else if m.kind = W64 1 then
    iprop(AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
      <{ etcdKV γ (kvOpStep (.put (putWireOf ((opPutModel m.key m.val (putOptsM m.ign)).pfx nsPfx))) σ) ∗
        ⌜kvRoom σ⌝, COMM Q σ }>)
  else if m.kind = W64 2 then
    iprop(AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
      <{ etcdKV γ (kvOpStep (.deleteRange
          (deleteWireOf ((opDeleteModel m.key (delOptsM m.end_)).pfx nsPfx))) σ) ∗
        ⌜kvRoom σ⌝, COMM Q σ }>)
  else txnUpd γ (txnWireOf ((txnOfIn m).pfx nsPfx)) Q

/-- **The result a call of `m` through the wrapper gives** at the raw state `σ` its update fired at. -/
def callResNs (m : InM) (Q : KVState → IProp GF) (σ : KVState) : IProp GF :=
  if m.kind = W64 0 then iprop(□ Q σ)
  else if m.kind = W64 1 ∨ m.kind = W64 2 then Q σ
  else txnResAt (txnWireOf ((txnOfIn m).pfx nsPfx)) Q σ

end defs

end etcd_txnlin
end EtcdGrove
end Perennial
