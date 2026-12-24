/-
`(*Buffer).String` of zap's `buffer` (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.buffer.Defs
public import Proof.go_uber_org.zap.PkgInit

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_uber_org

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.buffer.Assumptions]

/-- `b.String()`: the contents, not said. -/
abbrev zap.buffer.Buffer.String.spec : Prop :=
  ∀ (b : Loc), {{ zap.ownBuffer (GF := GF) b }}
    (App (Val (b @!! go.GoType.PointerType zap.buffer.Buffer.ty @!! go!"String")) (Val #()))
    {{ (s : GoString), RET #s; zap.ownBuffer b }}

end spec

end EtcdGrove
end Perennial
