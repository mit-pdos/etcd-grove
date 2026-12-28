/-
`(*StringsValue).String()`: the strings, separated by commas. The bound is `strings.Join`'s.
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
abbrev flags.StringsValue.String.spec : Prop :=
  ∀ (p : Loc) (ss : List GoString),
  (flags.joinComma ss).length < 2 ^ 61 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ flags.ownStrings p ss }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.StringsValue.ty @!! go!"String")) (Val #()))
  {{ RET #(flags.joinComma ss); flags.ownStrings p ss }}

end spec

end EtcdGrove
end Perennial
