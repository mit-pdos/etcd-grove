/- Lean-first (no Rocq counterpart).

`guaranteed(t0, ttl)` (`examples/etcd/dist/leasetiming`): the client-side deadline of a TTL of `ttl` seconds answered
to a request sent after `t0`, `t0 + ttl·(1 − margin)`, and whether it bounds anything: `ok` exactly when
`0 < ttl ≤ MaxLeaseTTL`; otherwise the result is `t0` itself. (#90, ledger 2026-12-09, "`guaranteed.spec` states the
deadline's monotonic reading") At `ok`, a `t0` carrying a monotonic reading gives a deadline carrying one, at
`d.ext = t0.ext + ttl·777777000` (`ttl·10⁹ − ttl·10⁹/10⁶·marginPpm`, `marginPpm = 222223`), when the wall clock stays
in Go's window and the reading does not wrap (`Time.Add`'s monotonic spec, `Spec/time/Time__AddMono.lean`): what the
cache's deadline argument needs (`deadlineOk`, `CacheDefs.lean`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

/-- See the file header. -/
abbrev guaranteed.spec : Prop :=
  ∀ (t0 : time.Time) (ttl : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.guaranteed)) (Val #t0))
      (Val #ttl))
  {{ (d : time.Time) (ok : Bool), RET (PairV #d #ok);
      ⌜(ok = true ↔ 0 < sint.Z ttl ∧ sint.Z ttl ≤ 946080000) ∧ (ok = false → d = t0) ∧
        (ok = true → t0.hasMono = true →
          uint.Z t0.wallSec + sint.Z ttl * 777777000 / 1000000000 + 1 ≤ 2 ^ 33 - 1 →
          sint.Z t0.ext' + sint.Z ttl * 777777000 < 2 ^ 63 →
          d.hasMono = true ∧ sint.Z d.ext' = sint.Z t0.ext' + sint.Z ttl * 777777000)⌝ }}

end spec

end leasetiming
end EtcdGrove
end Perennial
