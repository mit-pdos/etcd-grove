/-
**Trust boundary** (etcd-grove#94 N10, 2026-12-15: an `opaque` body pinned by the `Assumptions`, the axiom `NewEncoder.implOk` over it, `ImplOk.lean`; until then this file's axiom over the table entry; dsv-fix4, mit-pdos/etcd-grove#49 fix 4; `encoding/gob` is translated names
only in the part): `NewEncoder(w)` returns a fresh `*Encoder` writing to `w` (`encoderTok`). Go's `encoder.go`: `NewEncoder` allocates the encoder and its maps and sets its writer list to `[w]`; no panic for any `w`. Over the fixed vocabulary of `Vocab.lean` (`swiftLibsOf π`, for every
net protocol names `π`), the spec `encoding.gob.NewEncoder.spec` (`Dsverify/Spec/encoding/gob/NewEncoder.lean`): until
dsv-fix4 the field of swiftpaxos's statement premise `SwiftHyps` over the quantified libraries `l`.
Review: `notes/axiom-review/dsv-fix4/encoding-gob.md`.
-/
module

public import SwiftPaxos.Proof.encoding.gob.Vocab
public import SwiftPaxos.Spec.encoding.gob.NewEncoder
public import SwiftPaxos.Proof.encoding.gob.ImplOkWitness

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp netShaExts_hasClock

section ax
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [github_com.imdea_software.swiftpaxos.examples.swiftnet.Assumptions]

/-- `encoding.gob.NewEncoder.spec` from its trust-boundary axiom `encoding.gob.NewEncoder.implOk` (`ImplOk.lean`) on the
body the `Assumptions` pin the entry to (etcd-grove#94 N10, 2026-12-15; until then this was the axiom). -/
theorem encoding.gob.NewEncoder.wp_proof (π : Net.NetProtoGS) :
  letI := encoding.gob.swiftLibsOf (GF := GF) π
  encoding.gob.NewEncoder.spec (GF := GF) := by
  unfold encoding.gob.NewEncoder.spec
  simp only [func_unfold]
  exact encoding.gob.NewEncoder.implOk π

end ax

end Perennial
