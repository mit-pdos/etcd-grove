/-
Proof of `Spec/github_com/jonboulle/clockwork/realClock__Sleep.lean` (clockwork v0.5.0). Lean-first.
-/
module

public import Spec.github_com.jonboulle.clockwork.realClock__Sleep
public import Perennial.Spec.time.Sleep

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.jonboulle.clockwork.Assumptions]

theorem clockwork.realClock.Sleep.wp_proof (wp_Sleep : time.Sleep.spec (GF := GF) (hG := hG)) :
    clockwork.realClock.Sleep.spec (GF := GF) (hG := hG) := by
  intro rc d
  wp_start
  try wp_auto
  wp_apply wp_Sleep
  wp_end

end proof

end EtcdGrove
end Perennial
