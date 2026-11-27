/-
`expBackoff(generation, exponent, minDelay, maxDelay)` (`client/v3/utils.go`, etcd-io/etcd#20731):
the exponential backoff's delay (pr-nocrash/etcd-20731). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvRetry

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
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `expBackoff(g, e, lo, hi)` returns (some `Duration`: `math.Min(math.Pow(e, float64(g)) *
float64(lo), float64(hi))` converted back to an integer). Its premise is `math`'s `isPkgInit` alone
(`math.Pow`'s), as `jitterUp`'s is `math/rand`'s. -/
abbrev expBackoff.spec : Prop :=
  ∀ (g : w64) (e : w64) (lo hi : time.Duration),
  {{ isPkgInit (PROP := IProp GF) pkg_id.math }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.client.v3.expBackoff)) (Val #g)) (Val #e))
      (Val #lo)) (Val #hi))
  {{ (r : time.Duration), RET #r; True }}

end spec

end EtcdGrove
end Perennial
