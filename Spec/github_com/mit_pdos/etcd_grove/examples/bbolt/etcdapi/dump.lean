/- Lean-first (no Rocq counterpart).

`dump(s)`: a fresh slice of every bucket of `s` in name order, each with its entries in key order
(`dumpA`).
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
abbrev dump.spec : Prop :=
  ∀ (l : Loc) (D : Data) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ stateOwn dq l D }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dump)) (Val #l))
  {{ (sl : GoSlice), RET #sl; stateOwn dq l D ∗ dumpOwn (DFrac.own 1) sl (dumpA D) }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
