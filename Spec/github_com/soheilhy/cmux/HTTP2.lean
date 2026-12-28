/-
`cmux.HTTP2()` (`matchers.go`): the matcher of the connections that start with the HTTP/2 preface. No hypothesis on what
clients send (`V` is any): one that starts otherwise is not matched. Which connections are not: `hasHTTP2Preface`'s spec.
-/
module

public import Proof.github_com.soheilhy.cmux.PrefaceDefs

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
abbrev cmux.HTTP2.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux }}
    (App (Val (@! cmux.HTTP2)) (Val #()))
  {{ (f : cmux.Matcher), RET #f; ∀ V : List w8 → Prop, cmux.matcherOk f V (· = cmux.preface) }}

end spec

end EtcdGrove
end Perennial
