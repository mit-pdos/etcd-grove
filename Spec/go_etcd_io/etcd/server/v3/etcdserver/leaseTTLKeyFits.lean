/-
`leaseTTLKeyFits(n, l)` (the fork's `lease_primary.go` at `lease-fix4`, etcd `5735cd0eb`; lease timing S5
stage B, #90, 2026-12-07, ledger 2026-12-07): the size guard of `leaseTimeToLiveAsPrimary`'s keys.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`leaseTTLKeyFits(n, l)`**, with the count so far `n` in `[0, 2 ^ 40]` and a length `l`
(`len` of a string: not negative): whether `n + l + 16 ≤ 2 ^ 40` (`leaseTTLKeysMaxBytes`). -/
abbrev leaseTTLKeyFits.spec : Prop :=
  ∀ (n l : w64), 0 ≤ sint.Z n → sint.Z n ≤ 2 ^ 40 → 0 ≤ sint.Z l →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver }}
    (App (App (Val (@! leaseTTLKeyFits)) (Val #n)) (Val #l))
  {{ (b : Bool), RET #b; ⌜b = true ↔ sint.Z n + sint.Z l + 16 ≤ 2 ^ 40⌝ }}

end spec

end EtcdGrove
end Perennial
