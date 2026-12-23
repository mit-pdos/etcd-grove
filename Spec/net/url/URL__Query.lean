/-
`u.Query()` (Go 1.27.3, `url.go`), of a URL with no query. Proved in `Proof/net/url/URL__Query.lean`.
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.net.url.Defs
public import GooseLang.Ext.Fs.Specs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace net.url

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : net.url.Assumptions]

/-- Of a URL whose `RawQuery` is empty (every request's in this model, `http.reqAt`): a fresh empty map. -/
abbrev URL.Query.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt] (u : Loc) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.url ∗ structFieldRef net.url.URL go!"RawQuery" u ↦{dq} go!"" }}
    (App (Val (u @!! go.GoType.PointerType net.url.URL.ty @!! go!"Query")) (Val #()))
  {{ (mp : Loc), RET #mp; structFieldRef net.url.URL go!"RawQuery" u ↦{dq} go!"" ∗
      mp ↦$ (∅ : GMap GoString GoSlice) }}

end spec

end net.url
end Perennial
