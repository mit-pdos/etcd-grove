/-
`(*UniqueURLs).String()`: the texts it has, sorted, separated by commas. The bounds are `sort.Strings`'s and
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
abbrev flags.UniqueURLs.String.spec : Prop :=
  ∀ (p : Loc) (st : flags.URLsSt),
  st.texts.length ≤ 2 ^ 62 → (flags.joinComma st.texts).length < 2 ^ 61 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ flags.ownUniqueURLs p st }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty @!! go!"String")) (Val #()))
  {{ RET #(flags.joinComma st.texts); flags.ownUniqueURLs p st }}

end spec

end EtcdGrove
end Perennial
