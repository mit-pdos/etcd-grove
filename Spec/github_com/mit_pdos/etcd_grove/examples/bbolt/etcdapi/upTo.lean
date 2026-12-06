/- Lean-first (no Rocq counterpart).

`upTo(b, op)`: a fresh slice of `b`'s entries up to `op.Key`, included (`upToA`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI
open github_com.anishathalye.porcupine
open bbolt (Data BktData BoltEnt bktEnts)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- See the file header. -/
abbrev upTo.spec : Prop :=
  ∀ (l : Loc) (b : BktData) (dq : DFrac) (op : EOp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ l ↦${dq} b }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.upTo)) (Val #l)) (Val #op))
  {{ (sl : GoSlice), RET #sl; l ↦${dq} b ∗ pairsOwn (DFrac.own 1) sl (upToA b op) }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
