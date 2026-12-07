/- Lean-first (no Rocq counterpart).

`unsafeRange(c, op)`: etcd's `unsafeRange` over the cursor `c` of a bucket holding `m` (made at the
transaction's view `T`, at any position: `Seek` repositions it) (W3b). A fresh `[]Pair` of the model's
`rangeA m op` (with no `End`, the entry of `Key` alone if there is one; else the entries from `Key`
below `End`, the first `Limit` of them if `Limit` is not 0); the cursor left at some position.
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
abbrev unsafeRange.spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (tx c : Loc) (γ : bbolt.BoltName) (q : Qp)
    (T : bbolt.TxView) (m : BktData) (pos : Option Nat) (op : EOp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      bbolt.boltTx tx γ q T ∗ bbolt.boltCur tx γ c T (bktEnts m) pos }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.unsafeRange)) (Val #c)) (Val #op))
  {{ (sl : GoSlice), RET #sl; bbolt.boltTx tx γ q T ∗
      (∃ pos' : Option Nat, bbolt.boltCur tx γ c T (bktEnts m) pos') ∗
      pairsOwn (DFrac.own 1) sl (rangeA m op) }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
