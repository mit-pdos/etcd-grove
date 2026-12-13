/-
`config.ServerConfig.LeaseLocalAckWindow` (the fork's `config.go` at etcd `102a12b5d8`): `δ =
⌊D·(10^6 − ppm)/(10^6 + ppm)⌋` by `bits.Mul64` and `bits.Div64` (lease timing S5 stage B, #90,
2026-12-06). Lean-first; vocabulary `Proof/go_etcd_io/etcd/server/v3/config/LeaseWindow.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServer
public import Proof.go_etcd_io.etcd.server.v3.config.LeaseWindow

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `c.LeaseLocalAckWindow()` at the field's value `x` (read-only): `δ = config.leaseDelta x`, i.e.
`⌊D·900000/1100000⌋` at `D = config.leaseD x`, so `0 ≤ δ ≤ D` and `δ·(1+ρ) ≤ D·(1−ρ)`
(`notes/lease-timing-s5.md` §10's `δ/(1−ρ) ≤ D/(1+ρ)`, at the clock extension's `ρ`). -/
abbrev config.ServerConfig.LeaseLocalAckWindow.spec : Prop :=
  ∀ (c : Loc) (x : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config ∗
      structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"LeasePromoteExtension" c ↦□ x }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.config.ServerConfig.ty
      @!! go!"LeaseLocalAckWindow")) (Val #()))
  {{ (δ : w64), RET #δ; ⌜δ = config.leaseDelta x ∧
      sint.Z δ = sint.Z (config.leaseD x) * 900000 / 1100000 ∧
      0 ≤ sint.Z δ ∧ sint.Z δ ≤ sint.Z (config.leaseD x) ∧
      ((sint.Z δ : Int) : Rat) * (1 + Clock.rho) ≤ ((sint.Z (config.leaseD x) : Int) : Rat) * (1 - Clock.rho)⌝ }}

end spec

end EtcdGrove
end Perennial
