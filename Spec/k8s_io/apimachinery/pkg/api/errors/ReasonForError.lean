/-
`apierrors.ReasonForError(err)` (`k8s.io/apimachinery/pkg/api/errors/errors.go:810-815`): the reason of
the status `err` holds (`err.(APIStatus)`, else `errors.As(err, &status)`, then `Status().Reason`),
else `""`. Of a `*StatusError` (view `.status st _`) its status's `Reason`; of a `.plain` error
(`nil` included), `""`. Stated as `reasonAndCodeForError.spec` (the reason only), a post every view of
the error answers, under `apiErrOk err` or `nil` (`IsResourceExpired.spec`'s precondition; `nil` is a
`.plain` error, `plainLeaf`). `IsResourceExpired`'s callee (K10-43, 2026-11-30). Lean-first.
-/
module

public import Proof.k8s_io.apimachinery.pkg.api.errors.View

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apierrors

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.apimachinery.pkg.api.errors.Assumptions]

/-- See the file header. -/
abbrev ReasonForError.spec : Prop :=
  ∀ (err : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apimachinery.pkg.api.errors ∗
      (⌜err = interface.nil⌝ ∨ apiErrOk err) }}
    (App (Val (@! k8s_io.apimachinery.pkg.api.errors.ReasonForError)) (Val #err))
  {{ (r : GoString), RET #r; □ ∀ w, apiErrAt err w -∗ ⌜r = match w with
      | .status st _ => st.Reason'
      | .plain => go!""⌝ }}

end spec

end apierrors
end EtcdGrove
end Perennial
