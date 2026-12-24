/-
`(*UniqueStringsValue).String()`: the strings, sorted, separated by commas. The bounds are `sort.Strings`'s and
`strings.Join`'s.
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
abbrev flags.UniqueStringsValue.String.spec : Prop :=
  ∀ (p : Loc) (l : List GoString),
  l.length ≤ 2 ^ 62 → (flags.joinComma l).length < 2 ^ 61 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ flags.ownUniqueStrings p l }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue.ty @!! go!"String")) (Val #()))
  {{ RET #(flags.joinComma l); flags.ownUniqueStrings p l }}

end spec

end EtcdGrove
end Perennial
