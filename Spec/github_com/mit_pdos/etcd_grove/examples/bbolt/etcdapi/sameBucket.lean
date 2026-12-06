/- Lean-first (no Rocq counterpart).

`sameBucket(a, b)`: whether the two bucket maps are equal.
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
abbrev sameBucket.spec : Prop :=
  ∀ (a b : Loc) (ma mb : BktData) (dqa dqb : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ a ↦${dqa} ma ∗ b ↦${dqb} mb }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.sameBucket)) (Val #a)) (Val #b))
  {{ (r : Bool), RET #r; a ↦${dqa} ma ∗ b ↦${dqb} mb ∗ ⌜r = true ↔ ma = mb⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
