/- Lean-first (no Rocq counterpart).

`e.result(r)`: appends the result `r` (its slices read-only here): the code, `Found`, `Val`, the
pairs, then the dump (`encResult`).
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
abbrev enc.result.spec : Prop :=
  ∀ (e : Loc) (bs : List w8) (r : EResult) (ra : ResA) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ encOwn e bs ∗ resOwn dq r ra }}
    (App (Val (e @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc.ty @!! go!"result")) (Val #r))
  {{ RET #(); encOwn e (bs ++ encResult ra) ∗ resOwn dq r ra }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
