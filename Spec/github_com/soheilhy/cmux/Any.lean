/-
`cmux.Any()` (`matchers.go`): a matcher that takes every connection, reading nothing. No hypothesis on what clients send.
-/
module

public import Proof.github_com.soheilhy.cmux.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

/-- See the file header. -/
abbrev cmux.Any.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux }}
    (App (Val (@! cmux.Any)) (Val #()))
  {{ (f : cmux.Matcher), RET #f; ∀ V : List w8 → Prop, cmux.matcherOk f V (fun _ => True) }}

end spec

end EtcdGrove
end Perennial
