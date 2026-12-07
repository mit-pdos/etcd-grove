/- Lean-first (no Rocq counterpart).

`d.op()`: reads an operation (`encOp`: the kind, then `Bucket`, `Key`, `Val`, `End`, `Limit`).
Whatever the bytes, the bytes left are a suffix of `bs` and the flag never turns true. If `bs` starts
with an encoding (`WireDefs.lean`), the result is the encoded value, the
rest is what follows it and the flag is unchanged. (No length premise: `bs` is in memory, so
shorter than `2^63`, and the encoded lengths do not wrap.)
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
abbrev dec.op.spec : Prop :=
  ∀ (d : Loc) (dq : DFrac) (bs : List w8) (ok : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ decOwn d dq bs ok }}
    (App (Val (d @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec.ty @!! go!"op")) (Val #()))
  {{ (x : EOp), RET #x; ∃ rest' ok', decOwn d dq rest' ok' ∗
      ⌜rest' <:+ bs ∧ (ok' = true → ok = true) ∧
        ∀ (y : EOp) (rest : List w8), bs = encOp y ++ rest → x = y ∧ rest' = rest ∧ ok' = ok⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
