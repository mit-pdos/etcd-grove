/- Lean-first (no Rocq counterpart).

`sameDump(a, b)`: whether the two slices hold the same buckets.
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
abbrev sameDump.spec : Prop :=
  ∀ (a b : GoSlice) (d d' : List (GoString × List BoltEnt)) (dqa dqb : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ dumpOwn dqa a d ∗ dumpOwn dqb b d' }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.sameDump)) (Val #a)) (Val #b))
  {{ (r : Bool), RET #r; dumpOwn dqa a d ∗ dumpOwn dqb b d' ∗ ⌜r = decide (d = d')⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
