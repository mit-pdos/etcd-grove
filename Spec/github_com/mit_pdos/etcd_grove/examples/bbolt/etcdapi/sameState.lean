/- Lean-first (no Rocq counterpart).

`sameState(a, b)`: whether the two states are equal (the model's `Equal`).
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
abbrev sameState.spec : Prop :=
  ∀ (a b : Loc) (D D' : Data) (dqa dqb : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ stateOwn dqa a D ∗ stateOwn dqb b D' }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.sameState)) (Val #a)) (Val #b))
  {{ (r : Bool), RET #r; stateOwn dqa a D ∗ stateOwn dqb b D' ∗ ⌜r = true ↔ D = D'⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
