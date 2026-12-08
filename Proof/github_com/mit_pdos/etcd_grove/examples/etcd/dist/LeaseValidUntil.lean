/-
**Lease promises in real time** (#90 S5, 2026-12-07; coordinator-E #90 7468010031): `validUntil Γ L g X`, the
keys of lease `L`'s grant `g` stay until real time `X` unless a client revokes it: a lower bound of the grant's
mono-list of promised real times at `Γ.lp L g` holding `X`. A grant `g` of `L` is the `g`-th grant of the id `L` in
the cluster's applied history (from 0): etcd grants an id again once its lease is gone, so promises and the revoke
right belong to a grant, not to an id (phase-2 decision 1, 2026-12-07). Persistent. The authority (every promise of `L`, each below the lessor's real-time
expiry bound) is stage B's, in the cluster's invariant (`notes/lease-timing-s5.md`, "Stage B's plan").
`promiseUntil τ0 t`: the promise of a grant or renewal answering TTL `t` (seconds) to a request sent at real time
`τ0` or later, `τ0 + t·10⁹/(1+ρ)` (nanoseconds). `revokeTok Γ L g`: the revoke right of `L`'s grant `g`, an
exclusive token at `Γ.rt L g`. Defs tier; Lean-first.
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

/-- `Rat` is countable (through its numerator and denominator), for the mono-list of promised real times.
Local: lean's Perennial has no such instance (`notes/perennial-changes.md`). -/
noncomputable instance countableRat : Pos.Countable Rat :=
  .ofInjective (fun r => Pos.Countable.encode (r.num, r.den)) (fun a b h => by
    have h' := Pos.encode_inj h
    exact Rat.ext (congrArg Prod.fst h') (congrArg Prod.snd h'))

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics clockExt] [ClockSemOk] [hX : HasExt clockExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF]

/-- **The keys of lease `L`'s grant `g` stay until real time `X`** (see the file header). -/
def validUntil (Γ : DistView) (L : w64) (g : Nat) (X : Rat) : IProp GF :=
  letI := (gooseClockGlobalGS (G := G)).allG
  iprop(∃ ts : List Rat, monoListLbOwn (Γ.lp L g) ts ∗ ⌜X ∈ ts⌝)

instance validUntil_persistent (Γ : DistView) (L : w64) (g : Nat) (X : Rat) :
    Persistent (validUntil (G := G) Γ L g X) := by
  letI := (gooseClockGlobalGS (G := G)).allG
  unfold validUntil; infer_instance

end defs

section tok
variable {GF : BundledGFunctors} [AllG GF] [GooseExts]

/-- **The revoke right of lease `L`'s grant `g`** (coordinator-E #90 7469419173; per grant, phase-2 decision 1):
exclusive (`revokeTok_exclusive`), minted by that grant's success, consumed by `Revoke`'s spec; while a client holds
it, no client has revoked grant `g`, so its keys go only by expiry: `KeepAliveOnce`'s not-found arm and the `own/k`
law hold under `revokeTok Γ L g -∗ …`. -/
def revokeTok (Γ : DistView) (L : w64) (g : Nat) : IProp GF := token (Γ.rt L g)

theorem revokeTok_exclusive (Γ : DistView) (L : w64) (g : Nat) :
    ⊢ revokeTok (GF := GF) Γ L g -∗ revokeTok Γ L g -∗ False :=
  token_exclusive (Γ.rt L g)

end tok

end etcd_dist
end EtcdGrove
end Perennial
