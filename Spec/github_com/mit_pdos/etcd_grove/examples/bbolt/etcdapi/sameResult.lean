/- Lean-first (no Rocq counterpart).

`sameResult(a, b)`: whether the two results are equal (`ResA` holds exactly the fields it compares).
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
abbrev sameResult.spec : Prop :=
  ∀ (a b : EResult) (ra rb : ResA) (dqa dqb : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ resOwn dqa a ra ∗ resOwn dqb b rb }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.sameResult)) (Val #a)) (Val #b))
  {{ (r : Bool), RET #r; resOwn dqa a ra ∗ resOwn dqb b rb ∗ ⌜r = decide (ra = rb)⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
