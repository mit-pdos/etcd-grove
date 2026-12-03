/-
The pure vocabulary of grpc's `internal/grpcutil` specs beyond the header helpers'
(`Proof/google_golang_org/grpc/HeaderFields.lean`): what `ContentSubtype` computes (grpc-s0,
2026-12-03, #81 group S stage 0). Lean-first.
-/
module

public import Perennial.Golang.Theory

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- **`grpcutil.ContentSubtype(ct)`** (`internal/grpcutil/method.go:61-78`): `("", true)` for
`application/grpc` itself; for a string with that prefix followed by `+` or `;`, the rest after that
byte and `true` (`application/grpc+` and `application/grpc;` give `("", true)`); otherwise `("",
false)`. -/
def grpcutil.contentSubtypeOf (ct : GoString) : GoString × Bool :=
  if ct = go!"application/grpc" then (go!"", true)
  else if go!"application/grpc" <+: ct then
    if ct[16]? = some (W8 43) ∨ ct[16]? = some (W8 59) then (ct.drop 17, true) else (go!"", false)
  else (go!"", false)

end EtcdGrove
end Perennial
