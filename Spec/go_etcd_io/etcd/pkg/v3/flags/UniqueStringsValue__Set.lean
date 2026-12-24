/-
`(*UniqueStringsValue).Set(s)`: nil, and it holds the strings of `s` between commas, instead of what it had.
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
abbrev flags.UniqueStringsValue.Set.spec : Prop :=
  ∀ (p : Loc) (l0 : List GoString) (s : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ flags.ownUniqueStrings p l0 }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue.ty @!! go!"Set")) (Val #s))
  {{ (l : List GoString), RET #(GoInterface.nil);
      ⌜flags.sortedSet l (_root_.Perennial.strings.split s go!",")⌝ ∗ flags.ownUniqueStrings p l }}

end spec

end EtcdGrove
end Perennial
