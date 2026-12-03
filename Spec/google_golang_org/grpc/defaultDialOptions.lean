/-
`defaultDialOptions()` (the grpc model's `dialoptions.go:727-741`): the dial options `NewClient` starts
from. Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvDial

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`defaultDialOptions()`**: options whose fields `NewClient` reads are the defaults
(`dialOptsDefault`: no interceptor, credentials, resolver, ...; the default scheme `"dns"`). -/
abbrev grpc.defaultDialOptions.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.defaultDialOptions)) (Val #()))
  {{ (d : google_golang_org.grpc.dialOptions), RET #d; ⌜dialOptsDefault d⌝ }}

end spec

end EtcdGrove
end Perennial
