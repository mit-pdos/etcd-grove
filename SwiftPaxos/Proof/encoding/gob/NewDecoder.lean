/-
**Trust boundary** (etcd-grove#94 N10, 2026-12-15: an `opaque` body pinned by the `Assumptions`, the axiom `NewDecoder.implOk` over it, `ImplOk.lean`; until then this file's axiom over the table entry; dsv-fix4, mit-pdos/etcd-grove#49 fix 4; `encoding/gob` is translated names
only in the part): `NewDecoder(r)` on a `*bufio.Reader` returns a fresh `*Decoder` reading `r` directly (`decoderTok`): a `*bufio.Reader` is an `io.ByteReader`, so Go's `NewDecoder` (`decoder.go`) keeps it instead of wrapping it in a `bufio.Reader` of its own; it allocates the decoder's maps; no panic. Over the fixed vocabulary of `Vocab.lean` (`swiftLibsOf π`, for every
net protocol names `π`), the spec `encoding.gob.NewDecoder.spec` (`Dsverify/Spec/encoding/gob/NewDecoder.lean`): until
dsv-fix4 the field of swiftpaxos's statement premise `SwiftHyps` over the quantified libraries `l`.
Review: `notes/axiom-review/dsv-fix4/encoding-gob.md`.
-/
module

public import SwiftPaxos.Proof.encoding.gob.Vocab
public import SwiftPaxos.Spec.encoding.gob.NewDecoder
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

/-- `encoding.gob.NewDecoder.spec` from its trust-boundary axiom `encoding.gob.NewDecoder.implOk` (`ImplOk.lean`) on the
body the `Assumptions` pin the entry to (etcd-grove#94 N10, 2026-12-15; until then this was the axiom). -/
theorem encoding.gob.NewDecoder.wp_proof (π : Net.NetProtoGS) :
  letI := encoding.gob.swiftLibsOf (GF := GF) π
  encoding.gob.NewDecoder.spec (GF := GF) := by
  unfold encoding.gob.NewDecoder.spec
  simp only [func_unfold]
  exact encoding.gob.NewDecoder.implOk π

end ax

end Perennial
