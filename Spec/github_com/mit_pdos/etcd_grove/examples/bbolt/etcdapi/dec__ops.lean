/- Lean-first (no Rocq counterpart).

`d.ops()` (`server.go`): reads a count, then that many operations (`encOps`), into a fresh `[]Op`;
the loop stops early once `ok` is false.
Whatever the bytes, the bytes left are a suffix of `bs` and the flag never turns true. If `bs` starts
with an encoding (`WireDefs.lean`) and `ok` holds (a loop reads nothing once it is false), the result
is the encoded value, the rest is what follows it and the flag stays true. (No length premise: `bs`
is in memory, so shorter than `2^63`, and the encoded lengths do not wrap.)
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
abbrev dec.ops.spec : Prop :=
  ∀ (d : Loc) (dq : DFrac) (bs : List w8) (ok : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ decOwn d dq bs ok }}
    (App (Val (d @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec.ty @!! go!"ops")) (Val #()))
  {{ (sl : GoSlice), RET #sl; ∃ (rest' : List w8) (ok' : Bool) (ops : List EOp), decOwn d dq rest' ok' ∗ sl ↦* ops ∗
      ⌜rest' <:+ bs ∧ (ok' = true → ok = true) ∧
        ∀ (y : List EOp) (rest : List w8), ok = true → bs = encOps y ++ rest →
          ops = y ∧ rest' = rest ∧ ok' = true⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
