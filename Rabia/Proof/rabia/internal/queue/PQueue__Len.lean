/-
(Ported from dsverify-lab `examples/rabia/proof/Proof/rabia/internal/queue/PQueue__Len.lean`, run `rabia-r1wake-1`.)

The proof of `rabia/internal/queue.(*PQueue).Len`.
-/
module

public import Rabia.Proof.rabia.internal.queue.Spec

@[expose] public section

variable [Perennial.rabia.model.RabiaNs]

noncomputable section

namespace Perennial.rabia.internal.queue

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode model rabia.internal.message

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : rabia.internal.queue.Assumptions]

theorem PQueue.Len.wp_proof : PQueue.Len.spec (GF := GF) (hG := hG) := fun sl => by
  wp_start
  wp_auto
  wp_end

end proof

end Perennial.rabia.internal.queue
