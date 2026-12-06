/- Lean-first (no Rocq counterpart).

`apply(s, writable, op)`: the state after `op` (a state value, read-only; `s` itself if `op`
changes nothing) and its result, fresh (`applyA`).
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
abbrev apply.spec : Prop :=
  ∀ (l : Loc) (D : Data) (w : Bool) (op : EOp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ stateRep l D }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.apply)) (Val #l)) (Val #w)) (Val #op))
  {{ (l' : Loc) (r : EResult), RET (PairV #l' #r);
      stateRep l' (applyA D w op).1 ∗ resOwn (DFrac.own 1) r (applyA D w op).2 }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
