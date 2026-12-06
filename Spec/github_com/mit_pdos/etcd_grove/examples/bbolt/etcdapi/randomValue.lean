/- Lean-first (no Rocq counterpart).

`randomValue()`: a random value, 1 to `smallValue` (8) or, one time in two, 1 to `largeValue`
(16384) copies of one letter of "abcd" (`genVal`: never empty, at most 16384 bytes).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.GenDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI
open bbolt (Data BktData BoltEnt bktEnts)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- See the file header. -/
abbrev randomValue.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.randomValue)) (Val #()))
  {{ (v : GoString), RET #v; ⌜genVal v⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
