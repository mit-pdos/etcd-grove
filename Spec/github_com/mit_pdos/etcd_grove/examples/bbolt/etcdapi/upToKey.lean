/- Lean-first (no Rocq counterpart).

`upToKey(c, last)`: what etcd's `hashBucketUpToKey` reads over the cursor `c` of a bucket holding `m`
(at any position: `First` repositions it) (W3b). Stated at `last = op.Key'` (`runOp` passes `op.Key`): a
fresh `[]Pair` of the model's `upToA m op` (the entries up to `Key` included if `Key` is a key of `m`,
else all); the cursor left at some position.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Net
open bbolt (Data BktData BoltEnt bktEnts)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- See the file header. -/
abbrev upToKey.spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (tx c : Loc) (γ : bbolt.BoltName) (q : Qp)
    (T : bbolt.TxView) (m : BktData) (pos : Option Nat) (op : EOp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      bbolt.boltTx tx γ q T ∗ bbolt.boltCur tx γ c T (bktEnts m) pos }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.upToKey)) (Val #c)) (Val #op.Key'))
  {{ (sl : GoSlice), RET #sl; bbolt.boltTx tx γ q T ∗
      (∃ pos' : Option Nat, bbolt.boltCur tx γ c T (bktEnts m) pos') ∗
      pairsOwn (DFrac.own 1) sl (upToA m op) }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
