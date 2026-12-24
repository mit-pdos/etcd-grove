/-
`(*SelectiveStringValue).Valids()`: a new slice of the strings it accepts, sorted. The bound is `sort.Strings`'s.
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
abbrev flags.SelectiveStringValue.Valids.spec : Prop :=
  ∀ (p : Loc) (valids l : List GoString) (v : GoString),
  flags.sortedSet l valids → l.length ≤ 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ flags.ownSelective p valids v }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue.ty @!! go!"Valids")) (Val #()))
  {{ (s : GoSlice), RET #s; s ↦* l ∗ flags.ownSelective p valids v }}

end spec

end EtcdGrove
end Perennial
