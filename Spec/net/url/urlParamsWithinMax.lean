/-
`url.urlParamsWithinMax(params)` (Go 1.27.3, `url.go`). Proved in `Proof/net/url/urlParamsWithinMax.lean`.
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

/-- Whether `params` is within the limit `$GODEBUG`'s `urlmaxqueryparams` sets (by default 10000): some boolean, as the
setting is the environment's. -/
abbrev urlParamsWithinMax.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt] (n : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.url }}
    (App (Val (@! net.url.urlParamsWithinMax)) (Val #n))
  {{ (b : Bool), RET #b; True }}

end spec

end net.url
end Perennial
