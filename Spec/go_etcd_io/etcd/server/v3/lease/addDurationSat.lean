/-
`addDurationSat` (`server/lease/lease.go`; lease-fix10, fork `f3380c9`, pinned in `lease-fix10-11` `90e3e07`,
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

/-- `addDurationSat(a, b)`: `a + b` saturated at the `int64` bounds, `math.MaxInt64` absorbing
(`addDurationSatZ`). No panic. -/
abbrev lease.addDurationSat.spec : Prop :=
  ∀ (a b : _root_.Perennial.time.Duration),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.lease.addDurationSat)) (Val #a)) (Val #b))
  {{ (d : _root_.Perennial.time.Duration), RET #d; ⌜d = W64 (addDurationSatZ (sint.Z a) (sint.Z b))⌝ }}

end spec

end EtcdGrove
end Perennial
