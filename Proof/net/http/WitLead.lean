/-
**Witnesses of net/http's axioms on a response's body, consistency-only** (etcd-grove#94 pinH H1v, 2026-12-16;
`Interp.lean`): `ReadAll_resp_okP`. Under the shared interpretations no response body exists (`respReaderOpq.interp`
is `False`: `RoundTrip` returns its dial's error, go1.27.3 `net/http/transport.go:611`), so the triple holds of
`io.ReadAll` (translated) vacuously. Untrusted; imported by nothing but the gate's runs.
-/
module

public import Proof.net.http.AxiomsCore
public import Proof.net.http.InterpAll

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI Iris.ProofMode

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `ReadAll_resp_okP`'s witness: vacuous, no response body exists (`respReaderOpq.interp`). -/
theorem ReadAll_resp_okP_witness [_root_.Perennial.io.Assumptions] (H : HttpNet GF) :
    ReadAll_resp_specP (httpPredsInterp : HttpPreds GF) H := by
  intro rd R γk st
  iintro %Φ !> Hpre _
  iunfold respReaderP at Hpre
  icases Hpre with ⟨Hf, -⟩
  iunfold respReaderChoice at Hf
  ihave Hraw := (and_elim_l (PROP := IProp GF)) $$ Hf
  iunfold respReaderOpq.interp at Hraw
  icases Hraw with %hf
  exact hf.elim

end witnesses

end http
end EtcdGrove
end Perennial
