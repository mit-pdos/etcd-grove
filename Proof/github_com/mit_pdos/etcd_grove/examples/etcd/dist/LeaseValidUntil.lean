/-
**Lease promises in real time** (#90 S5, 2026-12-07; coordinator-E #90 7468010031): `validUntil Γ L X`, lease
`L`'s keys stay until real time `X` unless a client revokes `L`: a lower bound of `L`'s mono-list of promised real
times at `Γ.lp L` holding `X`. Persistent. The authority (every promise of `L`, each below the lessor's real-time
expiry bound) is stage B's, in the cluster's invariant (`notes/lease-timing-s5.md`, "Stage B's plan").
`promiseUntil τ0 t`: the promise of a grant or renewal answering TTL `t` (seconds) to a request sent at real time
`τ0` or later, `τ0 + t·10⁹/(1+ρ)` (nanoseconds). `revokeTok Γ L`: lease `L`'s revoke right, an exclusive token at
`Γ.rt L`. Defs tier; Lean-first.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DistViewDef
public import Perennial.GooseLang.Ext.Clock.Specs
public import GooseLang.Ext.Clock.RealTime
public import Perennial.Ghost.Token

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Clock

/-- A grant's or renewal's promise: a request sent at `τ0` or later, answered with TTL `t` seconds. -/
def promiseUntil (τ0 : Rat) (t : w64) : Rat := τ0 + (sint.Z t : Rat) * 1000000000 / (1 + rho)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [hX : HasExt clockExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF]

/-- **Lease `L`'s keys stay until real time `X`** (see the file header). -/
def validUntil (Γ : DistView) (L : w64) (X : Rat) : IProp GF :=
  letI := (gooseClockGlobalGS (G := G)).allG
  iprop(∃ ts : List Rat, monoListLbOwn (Γ.lp L) ts ∗ ⌜X ∈ ts⌝)

instance validUntil_persistent (Γ : DistView) (L : w64) (X : Rat) :
    Persistent (validUntil (G := G) Γ L X) := by
  letI := (gooseClockGlobalGS (G := G)).allG
  unfold validUntil; infer_instance

end defs

section tok
variable {GF : BundledGFunctors} [AllG GF] [GooseExts]

/-- **Lease `L`'s revoke right** (coordinator-E #90 7469419173): exclusive (`revokeTok_exclusive`), minted by
`Grant`'s success, consumed by `Revoke`'s spec; while a client holds it, no client has revoked `L`, so `L`'s keys
go only by expiry: `KeepAliveOnce`'s not-found arm and the `own/k` law hold under `revokeTok Γ L -∗ …`. -/
def revokeTok (Γ : DistView) (L : w64) : IProp GF := token (Γ.rt L)

theorem revokeTok_exclusive (Γ : DistView) (L : w64) :
    ⊢ revokeTok (GF := GF) Γ L -∗ revokeTok Γ L -∗ False :=
  token_exclusive (Γ.rt L)

end tok

end etcd_dist
end EtcdGrove
end Perennial
