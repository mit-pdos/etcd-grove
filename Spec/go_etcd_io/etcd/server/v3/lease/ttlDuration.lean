/-
`ttlDuration` (`server/lease/lease.go`; lease-fix10, fork `f3380c9`, pinned in `lease-fix10-11` `90e3e07`,
2026-12-08, `notes/lease-fix10-int-delay.md`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor
public import Proof.go_etcd_io.etcd.server.v3.lease.SatArith

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.lease lease

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- `ttlDuration(r)`: `r` seconds as a `Duration`, `r * 10^9` clamped to the `int64` range
(`ttlDurationZ`). No panic. -/
abbrev lease.ttlDuration.spec : Prop :=
  ∀ (r : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease }}
    (App (Val (@! go_etcd_io.etcd.server.v3.lease.ttlDuration)) (Val #r))
  {{ (d : _root_.Perennial.time.Duration), RET #d; ⌜d = W64 (ttlDurationZ (sint.Z r))⌝ }}

end spec

end EtcdGrove
end Perennial
