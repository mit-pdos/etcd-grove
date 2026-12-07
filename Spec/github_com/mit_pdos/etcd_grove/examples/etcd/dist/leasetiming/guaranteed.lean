/- Lean-first (no Rocq counterpart).

`guaranteed(t0, ttl)` (`examples/etcd/dist/leasetiming`): the client-side deadline of a TTL of `ttl` seconds answered
to a request sent after `t0`, `t0 + ttl·(1 − margin)`, and whether it bounds anything: `ok` exactly when
`0 < ttl ≤ MaxLeaseTTL`; otherwise the result is `t0` itself. When `ok` holds and the deadline carries a monotonic
reading, so does `t0`. The deadline's reading is then `t0`'s plus `ttl·10⁹ − ttl·10⁹/10⁶·marginPpm =
ttl·777777000` nanoseconds: the margin is 22.2223%, `marginPpm = 222223`. This comes from `Time.Add`'s monotonic
step, stage B's `time.Time.Add.monoSpec`; it is what the cache's deadline argument needs
(`notes/lease-timing-scw-proof.md`, "The node side").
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
      ⌜(ok = true ↔ 0 < sint.Z ttl ∧ sint.Z ttl ≤ 9000000000) ∧ (ok = false → d = t0) ∧
        (ok = true → d.hasMono = true → t0.hasMono = true ∧
          ∃ dur : w64, d.ext' = t0.ext' + dur ∧ sint.Z dur = sint.Z ttl * 777777000)⌝ }}

end spec

end leasetiming
end EtcdGrove
end Perennial
