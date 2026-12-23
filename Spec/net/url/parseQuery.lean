/-
`url.parseQuery(m, query)` (Go 1.27.3, `url.go`), of the empty query. Proved in `Proof/net/url/parseQuery.lean`.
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

/-- Of the empty query, the only one a request has in this model (`http.reqAt`): the map is left as it was. The error is
nil unless `$GODEBUG` sets `urlmaxqueryparams` to 1 or below 0. -/
abbrev parseQuery.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt] (mp : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.url }}
    (App (App (Val (@! net.url.parseQuery)) (Val #mp)) (Val #(go!"")))
  {{ (err : GoInterface), RET #err; True }}

end spec

end net.url
end Perennial
