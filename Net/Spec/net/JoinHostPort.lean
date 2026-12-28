/-
`net.JoinHostPort(host, port)` (`net/ipsock.go:236`): `[host]:port` if `host` has a colon, else `host:port`.
Proved over the real code (`Net/Proof/net/JoinHostPort.lean`; `client/pkg/srv`, 2026-12-28). Lean-first.
-/
module

public import Net.Proof.net.HostPort

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

/-- See the file header. -/
abbrev JoinHostPort.spec : Prop :=
  ∀ (host port : GoString),
  {{ (True : IProp GF) }}
    (App (App (Val (@! net.JoinHostPort)) (Val #host)) (Val #port))
  {{ RET #(joinHostPortF host port); True }}

end spec

end net

end Perennial
