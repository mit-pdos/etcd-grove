/- Lean-first (no Rocq counterpart).

`randomOp(w)`: a random operation (`genOp w`): in a writable transaction (`w`) any kind but
`opSnapshot`, in a read-only one a read (`opSnapshot` included); a random bucket (`bucket`) and key
(`key`); a value (`randomValue`) for a put only; for a range only, an end (absent or a key) and a
limit below 4; every other field empty.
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
abbrev randomOp.spec : Prop :=
  ∀ (w : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.randomOp)) (Val #w))
  {{ (o : EOp), RET #o; ⌜genOp w o⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
