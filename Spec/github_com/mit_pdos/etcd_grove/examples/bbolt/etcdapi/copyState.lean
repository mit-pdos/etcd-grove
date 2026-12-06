/- Lean-first (no Rocq counterpart).

`copyState(s)`: a fresh state map with `s`'s buckets (the bucket maps shared): an owned copy of
the outer map.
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
abbrev copyState.spec : Prop :=
  ∀ (l : Loc) (M : GMap GoString GoMap) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ l ↦${dq} M }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.copyState)) (Val #l))
  {{ (c : Loc), RET #c; l ↦${dq} M ∗ c ↦$ M }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
