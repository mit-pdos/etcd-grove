/- The proof of `QuePaxa/Spec/raxos/proto/client/ClientBatch__PbModelIsInit.lean`. -/
module

public import QuePaxa.Spec.raxos.proto.client.ClientBatch__PbModelIsInit

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Perennial.raxos.msg Perennial.EtcdGrove

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.proto.client.Assumptions]

set_option goose.wp.extras true

theorem raxos.proto.client.ClientBatch.PbModelIsInit.wp_proof : raxos.proto.client.ClientBatch.PbModelIsInit.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start
  wp_auto
  iapply HΦ
  itrivial

end proof

end Perennial
