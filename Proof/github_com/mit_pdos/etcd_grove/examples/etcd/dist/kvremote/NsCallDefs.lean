/- Lean-first (no Rocq counterpart).

# `txnwork.Call` through the namespace wrapper: its client and its update (etcd-grove#100, 2026-12-19)

- `kvCliNs cl γ R`: the client `cl`'s `KV` field, read-only, holds an ordering view of etcd's KV `γ` under `nsPfx`
  at the revision floor `R` whose violation function is never called (`kvOrdAt … R False`,
  `client/v3/ordering/Defs.lean`), as `NodeNS` leaves it (`cli.KV = Ordered(c, cli.KV)`: etcd's ordering wrapper
  of `Namespaced(c, cli.KV)`; #101 item 8, 2026-12-21; until then the namespace view `kvViewAt`, etcd-grove#100).
- `callUpdNs γ R m Q`: txnwork's `callUpdM` with each atomic update at the request the view sends, prefixed
  (`OpFull.pfx`, `TxnModel.pfx` at `nsPfx`): what the view's `Get`, `Put`, `Delete` and `Commit` take; a get's and a
  transaction's checked (`ordQ`: given the floor `prev` the wrapper read, the update gives `R` at the answer's
  revision and `prev ≤` it). The state `σ` is the raw store's; the caller (`NodeNS`, which owns the store at
  `kvSysNs`) puts `⌜NsKeys σ⌝` into `Q`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CallInDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnCallDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NsKeys
public import Proof.go_etcd_io.etcd.client.v3.namespace.KVView
public import Proof.go_etcd_io.etcd.client.v3.ordering.Defs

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
def kvCliNs (cl : Loc) (γ : KVNames) (R : Int → IProp GF) : IProp GF :=
  iprop(∃ v : GoInterfaceOk, clientF cl go!"KV" ↦□ GoInterface.ok v ∗
    kvOrdAt v nsPfx γ none false R iprop(False))

instance kvCliNs_persistent (cl : Loc) (γ : KVNames) (R : Int → IProp GF) :
    Persistent (kvCliNs (GF := GF) cl γ R) := by
  unfold kvCliNs; infer_instance

/-- **A get's checked update** (`kvOrdGet`'s): given the floor `prev` the wrapper read, a persistent linearizable
read whose commit gives `ordQ` at the state's revision. -/
def getUpdO (γ : KVNames) (R : Int → IProp GF) (Q : KVState → IProp GF) : IProp GF :=
  iprop(□ (∀ prev : Int, □ R prev -∗
    AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
      <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ ordQ R iprop(False) prev (fun σ => (σ.rev : Int)) Q σ }>))

instance getUpdO_persistent (γ : KVNames) (R : Int → IProp GF) (Q : KVState → IProp GF) :
    Persistent (getUpdO (GF := GF) γ R Q) := by
  unfold getUpdO; infer_instance

/-- **A transaction's checked update** (`Commit`'s, `txnOrdSpec`): given the floor `prev` the wrapper read,
`txnUpd` at `ordQ` of the answer's revision (`txnRevOf`). -/
def txnUpdO (γ : KVNames) (R : Int → IProp GF) (t : TxnModel) (Q : KVState → IProp GF) : IProp GF :=
  iprop(∀ prev : Int, □ R prev -∗ txnUpd γ t (ordQ R iprop(False) prev (txnRevOf t) Q))

/-- **The update a call of `m` takes through the wrapper** (see the file header). -/
def callUpdNs (γ : KVNames) (R : Int → IProp GF) (m : InM) (Q : KVState → IProp GF) : IProp GF :=
  if m.kind = W64 0 then getUpdO γ R Q
  else if m.kind = W64 1 then
    iprop(AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
      <{ etcdKV γ (kvOpStep (.put (putWireOf ((opPutModel m.key m.val (putOptsM m.ign)).pfx nsPfx))) σ) ∗
        ⌜kvRoom σ⌝, COMM Q σ }>)
  else if m.kind = W64 2 then
    iprop(AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
      <{ etcdKV γ (kvOpStep (.deleteRange
          (deleteWireOf ((opDeleteModel m.key (delOptsM m.end_)).pfx nsPfx))) σ) ∗
        ⌜kvRoom σ⌝, COMM Q σ }>)
  else txnUpdO γ R (txnWireOf ((txnOfIn m).pfx nsPfx)) Q

/-- **The result a call of `m` through the wrapper gives** at the raw state `σ` its update fired at. -/
def callResNs (m : InM) (Q : KVState → IProp GF) (σ : KVState) : IProp GF :=
  if m.kind = W64 0 then iprop(□ Q σ)
  else if m.kind = W64 1 ∨ m.kind = W64 2 then Q σ
  else txnResAt (txnWireOf ((txnOfIn m).pfx nsPfx)) Q σ

end defs

end etcd_txnlin
end EtcdGrove
end Perennial
