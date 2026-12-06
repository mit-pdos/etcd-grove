/- Lean-first (no Rocq counterpart).

`e.str(s)`: appends `s`'s length, then its bytes (`encStr`).
The buffer `e.b` may move (an `append` that grows it).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireBuf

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
abbrev enc.str.spec : Prop :=
  ∀ (e : Loc) (bs : List w8) (s : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ encOwn e bs }}
    (App (Val (e @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc.ty @!! go!"str")) (Val #s))
  {{ RET #(); encOwn e (bs ++ encStr s) }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
