/-
Proof of `Spec/go_etcd_io/etcd/server/v3/config/ServerConfig__LeaseLocalAckWindow.lean` (lease timing S5
stage B, #90, 2026-12-06): `bits.Mul64(D, 900000)` is the 128-bit product, whose high word is below
`1100000` (as `D < 2^63`), so `bits.Div64(hi, lo, 1100000)` does not panic and its quotient is
`⌊D·900000/1100000⌋`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__LeaseLocalAckWindow
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__LeasePromoteExtensionOrDefault
public import Perennial.Spec.math.bits.Mul64
public import Spec.math.bits.Div64

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The arithmetic: `D·900000`'s 128-bit split, divided by `1100000`. -/
theorem config.leaseDelta_div64 (x : w64) :
    let D := config.leaseD x
    let hi : w64 := W64 (uint.Z D * uint.Z (W64 900000) / 2 ^ 64)
    let lo : w64 := D * W64 900000
    uint.Z hi < uint.Z (W64 1100000) ∧
      W64 ((uint.Z hi * 2 ^ 64 + uint.Z lo) / uint.Z (W64 1100000)) = config.leaseDelta x := by
  intro D hi lo
  have h1 : 0 < sint.Z D := config.leaseD_pos x
  have h2 : sint.Z D < 2 ^ 63 := config.leaseD_lt x
  have hu' : ∀ d : w64, 0 < sint.Z d → sint.Z d < 2 ^ 63 → uint.Z d = sint.Z d := by
    intro d a b; word
  have hu : uint.Z D = sint.Z D := hu' D h1 h2
  have h9 : uint.Z (W64 900000) = 900000 := by word
  have h11 : uint.Z (W64 1100000) = 1100000 := by word
  have hD0 : 0 ≤ uint.Z D := by word
  have hD1 : uint.Z D < 2 ^ 63 := by omega
  have hhi : uint.Z hi = uint.Z D * 900000 / 2 ^ 64 := by
    simp only [hi, h9]
    have ha : 0 ≤ uint.Z D * 900000 / 2 ^ 64 := by omega
    have hb : uint.Z D * 900000 / 2 ^ 64 < 2 ^ 64 := by omega
    generalize uint.Z D * 900000 / 2 ^ 64 = n at ha hb ⊢
    word
  have hlo : uint.Z lo = (uint.Z D * 900000) % 2 ^ 64 := by
    simp only [lo]
    generalize D = d at hD0 hD1 ⊢
    word
  refine ⟨by rw [hhi, h11]; omega, ?_⟩
  rw [hhi, hlo, h11]
  have hsplit : uint.Z D * 900000 / 2 ^ 64 * 2 ^ 64 + uint.Z D * 900000 % 2 ^ 64 = uint.Z D * 900000 := by
    omega
  rw [hsplit, hu]
  unfold config.leaseDelta
  rfl

theorem config.ServerConfig.LeaseLocalAckWindow.wp_proof
    (hD : config.ServerConfig.LeasePromoteExtensionOrDefault.spec (GF := GF) (hG := hG))
    (hM : math.bits.Mul64.spec (GF := GF) (hG := hG))
    (hV : math.bits.Div64.spec (GF := GF) (hG := hG)) :
    config.ServerConfig.LeaseLocalAckWindow.spec (GF := GF) (hG := hG) := by
  intro c x
  wp_start as #Hx
  ihave #Hb : isPkgInit (PROP := IProp GF) pkg_id.math.bits $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply (hD c x)
  · iframe #
  (try wp_auto)
  wp_apply (hM (config.leaseD x) (W64 900000))
  (try wp_auto)
  obtain ⟨hlt, heq⟩ := config.leaseDelta_div64 x
  wp_apply (hV _ _ (W64 1100000))
  · iframe #; ipureintro; exact hlt
  (try wp_auto)
  iapply HΦ
  ipureintro
  have hb := config.leaseDelta_bounds x
  have hz := config.leaseDelta_Z x
  rw [heq]
  exact ⟨rfl, hz, hb.1, hb.2.1, hb.2.2⟩

end proof

end EtcdGrove
end Perennial
