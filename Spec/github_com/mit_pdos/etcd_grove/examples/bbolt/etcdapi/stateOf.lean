/- Lean-first (no Rocq counterpart).

`stateOf(bs)`: a fresh state map whose buckets are `bs`'s (`stateOfA`; a later bucket or entry of a
name wins); its bucket maps are read-only.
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
abbrev stateOf.spec : Prop :=
  ∀ (sl : GoSlice) (d : List (GoString × List BoltEnt)) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ dumpOwn dq sl d }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.stateOf)) (Val #sl))
  {{ (l : Loc), RET #l; dumpOwn dq sl d ∗ stateOwn (DFrac.own 1) l (stateOfA d) }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
