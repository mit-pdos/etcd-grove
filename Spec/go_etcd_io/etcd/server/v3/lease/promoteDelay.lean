/-
`promoteDelay` (`server/lease/lessor.go`; lease-fix10, fork `f3380c9`, pinned in `lease-fix10-11` `90e3e07`,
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

/-- `promoteDelay(e, t, g)`: no panic (a divisor `t` below 1 is taken as 1); for `e ≥ 0` and
`1 ≤ t ≤ 9223372036` (the code's own assumptions, which `Promote` meets: `expires ≥ 0`, `target = 3·rate/4 = 750`)
the result is `promoteDelayZ`: `math.MaxInt64` when `e / t > math.MaxInt64 / 10^9`, else `10^9·e/t − g`
truncated toward zero, capped at `math.MaxInt64`. -/
abbrev lease.promoteDelay.spec : Prop :=
  ∀ (e t : w64) (g : _root_.Perennial.time.Duration),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.lease.promoteDelay)) (Val #e)) (Val #t)) (Val #g))
  {{ (d : _root_.Perennial.time.Duration), RET #d;
      ⌜0 ≤ sint.Z e → 1 ≤ sint.Z t ∧ sint.Z t ≤ 9223372036 →
        sint.Z d = promoteDelayZ (sint.Z e) (sint.Z t) (sint.Z g)⌝ }}

end spec

end EtcdGrove
end Perennial
