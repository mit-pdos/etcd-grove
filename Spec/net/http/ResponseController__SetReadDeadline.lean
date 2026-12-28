/-
`(*http.ResponseController).SetReadDeadline` (go1.27.3 `net/http/responsecontroller.go:85`). Lean-first.
-/
module

public import Proof.net.http.AxiomsCore

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`c.SetReadDeadline(deadline)`** of a controller of a server's response writer: it returns, with any error. -/
abbrev http.ResponseController.SetReadDeadline.spec : Prop :=
  ∀ (c : Loc) (w : GoInterface) (dl : _root_.Perennial.time.Time),
  {{ (c.[_root_.Perennial.net.http.ResponseController, go!"rw"] ↦□ w : IProp GF) ∗ http.readDeadlineOk w }}
    (App (Val (c @!! go.GoType.PointerType _root_.Perennial.net.http.ResponseController.ty @!! go!"SetReadDeadline"))
      (Val #dl))
  {{ (err : GoInterface), RET #err; True }}

end spec

end EtcdGrove
end Perennial
