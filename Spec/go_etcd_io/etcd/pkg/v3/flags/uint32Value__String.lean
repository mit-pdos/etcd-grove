/-
`(*uint32Value).String()`: the number in decimal.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.flags.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev flags.uint32Value.String.spec : Prop :=
  ∀ (p : Loc) (v : w32),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ p ↦ v }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.uint32Value.ty @!! go!"String")) (Val #()))
  {{ RET #(_root_.Perennial.internal.strconv.fmtUint (W64 (uint.Z v)) (W64 10)); p ↦ v }}

end spec

end EtcdGrove
end Perennial
