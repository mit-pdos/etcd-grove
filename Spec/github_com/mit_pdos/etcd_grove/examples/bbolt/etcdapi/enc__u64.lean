/- Lean-first (no Rocq counterpart).

`e.u64(x)`: appends `x`'s 8 little-endian bytes (`encU64`).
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
abbrev enc.u64.spec : Prop :=
  ∀ (e : Loc) (bs : List w8) (x : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ encOwn e bs }}
    (App (Val (e @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc.ty @!! go!"u64")) (Val #x))
  {{ RET #(); encOwn e (bs ++ encU64 x) }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
