/-
`math.Min(x, y)`: some `float64`. Names only in Perennial (its `math.toml` translates `Pow`, `Ceil`,
`Sqrt`, ... but not `Min`, whose amd64 body is assembly, `archMin` in `dim_amd64.s`): the trust
boundary, `Proof/math/Min.lean`. Lean-first; for the client's exponential backoff (`expBackoff`,
etcd-io/etcd#20731, pr-nocrash/etcd-20731).
-/
module

public import Perennial.Proof.math

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `math.Min(x, y)`: some `float64` (floats are opaque bit patterns in the model); it returns, from
any thread, in any state. -/
abbrev math.Min.spec : Prop :=
  ∀ (x y : w64),
  {{ (True : IProp GF) }}
    (App (App (Val (@! _root_.Perennial.math.Min)) (Val #x)) (Val #y))
  {{ (r : w64), RET #r; True }}

end spec

end EtcdGrove
end Perennial
