/-
The spec of the driver's store into `swift.MaxDescRoutines` (`setMaxDesc.spec`), which the replica's
linked results prove (`swift/Results.lean`, `setMaxDesc.wp_proof`). Split out of `ServersSpecs.lean`
(2026-12-01, notes/swiftpaxos-plain-plan.md: the rest of that module, the old driver's internal specs,
is set aside until the driver's proofs are redone over the deployment), name and statement unchanged.
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.Base
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.swift.Base

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

section maxDesc
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [SwiftNetPkgState GF] [SwCounts]

/-- `serve`'s store of a valid configuration's `Desc` into `swift.MaxDescRoutines` (run.go's
`swift.MaxDescRoutines = 100`) before `swift.New`, with the global's exclusive points-to, which
the boot thread of a replica node owns (change log C14: a Go store is not atomic in Perennial). -/
abbrev setMaxDesc.spec : Prop :=
  ∀ (d d0 : w64), (uint.Z d = 0 ∨ uint.Z d = 2 ∨ uint.Z d = 100) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos.swift ∗
      globalAddr swift.MaxDescRoutines ↦ d0 }}
    (App (Val (GoInstruction (GoStore go.int)))
      (Val (PairV #(globalAddr swift.MaxDescRoutines) #d)))
  {{ RET #(); globalAddr swift.MaxDescRoutines ↦ d }}

end maxDesc

end Perennial.github_com.imdea_software.swiftpaxos
