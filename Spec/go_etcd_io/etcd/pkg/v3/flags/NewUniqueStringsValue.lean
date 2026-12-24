/-
`NewUniqueStringsValue(s)`: a new value with the strings of `s` between commas; none when `s` is empty.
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
abbrev flags.NewUniqueStringsValue.spec : Prop :=
  ∀ (s : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.NewUniqueStringsValue)) (Val #s))
  {{ (p : Loc) (l : List GoString), RET #p;
      ⌜flags.sortedSet l (if s = [] then [] else _root_.Perennial.strings.split s go!",")⌝ ∗ flags.ownUniqueStrings p l }}

end spec

end EtcdGrove
end Perennial
