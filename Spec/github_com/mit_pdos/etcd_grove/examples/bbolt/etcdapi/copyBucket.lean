/- Lean-first (no Rocq counterpart).

`copyBucket(b)`: a fresh bucket map with `b`'s entries, owned.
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
abbrev copyBucket.spec : Prop :=
  ∀ (l : Loc) (b : BktData) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ l ↦${dq} b }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.copyBucket)) (Val #l))
  {{ (c : Loc), RET #c; l ↦${dq} b ∗ c ↦$ b }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
