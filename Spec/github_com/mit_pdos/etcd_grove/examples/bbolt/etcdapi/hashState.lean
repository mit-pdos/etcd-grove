/- Lean-first (no Rocq counterpart).

`hashState(s)`: some hash of `s` (nothing is claimed of it: porcupine's cache is sound for any
hash).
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
abbrev hashState.spec : Prop :=
  ∀ (l : Loc) (D : Data) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ stateOwn dq l D }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.hashState)) (Val #l))
  {{ (h : w64), RET #h; stateOwn dq l D }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
