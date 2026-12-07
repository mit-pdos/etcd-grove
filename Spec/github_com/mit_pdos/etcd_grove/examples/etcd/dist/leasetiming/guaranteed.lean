/- Lean-first (no Rocq counterpart).

`guaranteed(t0, ttl)` (`examples/etcd/dist/leasetiming`): the client-side deadline of a TTL of `ttl` seconds answered
to a request sent after `t0`, `t0 + ttl·(1 − margin)`, and whether it bounds anything: `ok` exactly when
`0 < ttl ≤ MaxLeaseTTL`; otherwise the result is `t0` itself. The deadline's value is "some time": Perennial's
`time.Time.Add.spec` says no more. Relating it to `t0`'s monotonic reading (`d.ext = t0.ext + ttl·10⁹ −
ttl·10⁹/10⁶·marginPpm`) needs `Time.Add`'s monotonic spec, stage B's item 2 (`notes/lease-timing-s5.md`), and is
what the cache's deadline argument needs (`notes/lease-timing-scw-proof.md`, "The node side").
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
      ⌜(ok = true ↔ 0 < sint.Z ttl ∧ sint.Z ttl ≤ 9000000000) ∧ (ok = false → d = t0)⌝ }}

end spec

end leasetiming
end EtcdGrove
end Perennial
