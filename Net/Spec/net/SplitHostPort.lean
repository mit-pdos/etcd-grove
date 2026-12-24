/-
`net.SplitHostPort(hostport)` (`ipsock.go:165`, go1.27.3; #102 item 12, 2026-12-23) of an address without brackets:
`host:port`, split at its one colon, with no error. Proved in `Net/Proof/net/SplitHostPort.lean`. (The other inputs, a
bracketed host, no colon, several, a stray bracket, return Go's `*AddrError` or the bracketed host: no caller here
needs them.) It reads no package variable, so it needs no initialized package.
-/
module

public import Net.GeneratedProof.net

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

/-- See the file header: neither part holds a `:` (58), a `[` (91) or a `]` (93). -/
abbrev SplitHostPort.spec : Prop :=
  ∀ (host port : GoString),
  (∀ c ∈ host ++ port, c ≠ W8 58 ∧ c ≠ W8 91 ∧ c ≠ W8 93) →
  {{ (True : IProp GF) }}
    (App (Val (@! net.SplitHostPort)) (Val #(host ++ W8 58 :: port)))
  {{ RET (PairV (PairV #host #port) #GoInterface.nil); True }}

end spec

end net
end Perennial
