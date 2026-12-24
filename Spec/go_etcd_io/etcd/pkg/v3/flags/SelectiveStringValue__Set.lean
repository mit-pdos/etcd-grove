/-
`(*SelectiveStringValue).Set(s)` of one of the strings it accepts: nil, and it is `s`. (Of another, an error: not
covered.)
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
abbrev flags.SelectiveStringValue.Set.spec : Prop :=
  ∀ (p : Loc) (valids : List GoString) (v s : GoString),
  s ∈ valids →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ flags.ownSelective p valids v }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue.ty @!! go!"Set")) (Val #s))
  {{ RET #(GoInterface.nil); flags.ownSelective p valids s }}

end spec

end EtcdGrove
end Perennial
