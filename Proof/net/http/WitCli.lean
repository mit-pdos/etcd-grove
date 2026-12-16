/-
**Witnesses of net/http's client-side axioms that produce no error, consistency-only** (etcd-grove#94 pinH H1v,
2026-12-16). Each `<axiom>_witness` is the axiom's statement (`Axioms.lean`) with the literal record of the sealed
predicates `httpPredsLit` read as `httpPredsInterp` (`InterpAll.lean`) and each trusted body `X.impl` replaced by a
closed model body below (the pin gate's rule G-6, `etc/PinCheck.lean`, "Witnesses"). Untrusted: nothing here enters
the trust base; never run.

Under the shared reading (`Interp.lean`: no dial ever succeeds, so `RoundTrip` never returns a response) a client
response's body predicates `respReaderOpq`, `respCloserRaw` and `respReadAnyRaw` read `False`, so the consumers of a
response body (`respRead`, `RespClose`, `RespCloseAny`, `respReadAny_of`, `ReadAll_any`) hold vacuously, whatever the
bodies do; the models are still go1.27.3 behaviours of the methods they stand for (each docstring). `reqURL_okP` holds
by the reading of `reqRestRaw` (a persistent parsed `URL` field).

Not here (the report of the helper, `/shared/tmp/ps2/pinH/cli/`): `NewRequest_implOk` and `WithContext_implOk` (no
witness can allocate an `*http.Request` or own one of its fields: `Request` is an axiomatized type of the net/http
translation, `Code/net/http.lean` `opaque Request.underlying`, its points-to a `sorry`), and
`CloseIdleConnections_implOk` (false: it proves `False`).
-/
module

public import Proof.net.http.Axioms
public import Proof.net.http.InterpAll

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI Iris.ProofMode

section models
variable [GooseExts] [GoGlobalContext]

/-- The model of a client response body's `Read` (each of `noBody`, `*body`, `*bodyEOFSignal`, `*gzipReader`,
`*cancelTimerBody`): `return 0, io.EOF`. A go1.27.3 behaviour of each: `noBody.Read` always (`http.go:194`); `*body`'s
on a nil body (`transfer.go:847-849`) and once its source is at EOF; `*bodyEOFSignal`'s once a read returned `io.EOF`
(its sticky `rerr`, `transport.go:3257-3258`); `*gzipReader`'s and `*cancelTimerBody`'s pass on their source's
(`transport.go:3401-3408`, `client.go:997-1003`), at its end. -/
def readEOFModel : val :=
  LamV "b" (Lam "p"
    (Pair (Val #(W64 0))
      (App (Val (GoInstruction (GoLoad go.error)))
        (App (Val (GoInstruction (GlobalVarAddr _root_.Perennial.io.EOF))) (Val #())))))

/-- The model of a client response body's `Close` (`*body`, `*bodyEOFSignal`, `*gzipReader`, `*cancelTimerBody`;
`noBody.Close` is translated, kept): `return nil`. A go1.27.3 behaviour of each: `*body`'s on a nil or closed body
(`transfer.go:1003-1011`), `*bodyEOFSignal`'s once closed (`transport.go:3273-3278`), `*gzipReader`'s and
`*cancelTimerBody`'s return their wrapped body's `Close` (`transport.go:3411-3414`, `client.go:1011-1014`), `nil` on a
closed one. -/
def closeNilModel : val :=
  LamV "b" (Lam BAnon (Val #GoInterface.nil))

end models

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! The response-side predicates under the reading: never inhabited. -/

theorem respReaderP_interp_false (H : HttpNet GF) (rd : GoInterface) (R : HReq) (γk : GName) (st : w64)
    (r : List w8) : respReaderP (httpPredsInterp : HttpPreds GF) H rd R γk st r ⊢ False := by
  show iprop(respReaderOpq.interp H rd R γk st r ∗ ⌜cliBodyTy rd⌝) ⊢ False
  unfold respReaderOpq.interp
  iintro ⟨Hf, -⟩
  iexact Hf

theorem respCloserP_interp_false (rd : GoInterface) :
    respCloserP (httpPredsInterp : HttpPreds GF) rd ⊢ False := by
  show iprop(□ respCloserRaw.interp rd ∗ ⌜cliBodyTy rd⌝) ⊢ False
  unfold respCloserRaw.interp
  iintro ⟨#Hf, -⟩
  iexact Hf

theorem respReadAnyP_interp_false (rd : GoInterface) :
    respReadAnyP (httpPredsInterp : HttpPreds GF) rd ⊢ False := by
  show iprop(□ respReadAnyRaw.interp rd) ⊢ False
  unfold respReadAnyRaw.interp
  iintro #Hf
  iexact Hf

/-- `respRead_implOk`'s witness: vacuous (`respReaderP_interp_false`); every body's `Read` is `readEOFModel`. -/
theorem respRead_implOk_witness [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    respRead_implSpecP readEOFModel readEOFModel readEOFModel readEOFModel readEOFModel
      (httpPredsInterp : HttpPreds GF) H := by
  unfold respRead_implSpecP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro rd ri R γk st r p xs eof _ _
    wp_start as ⟨Hr, -, -⟩
    iexfalso
    iapply respReaderP_interp_false
    iexact Hr

/-- `respReadAny_of_okP`'s witness: vacuous (`respReaderP_interp_false`). -/
theorem respReadAny_of_okP_witness (H : HttpNet GF) :
    respReadAny_of_specP (httpPredsInterp : HttpPreds GF) H := by
  intro rd R γk st r
  iintro Hr
  iexfalso
  iapply respReaderP_interp_false
  iexact Hr

/-- `ReadAll_any_okP`'s witness: vacuous (`respReadAnyP_interp_false`). -/
theorem ReadAll_any_okP_witness [_root_.Perennial.io.Assumptions] :
    ReadAll_any_specP (httpPredsInterp : HttpPreds GF) := by
  intro rd
  wp_start as Hr
  iexfalso
  iapply respReadAnyP_interp_false
  iexact Hr

/-- `RespClose_implOk`'s witness: vacuous (`respReaderP_interp_false`); `noBody.Close` is the translated body, the
others `closeNilModel`. -/
theorem RespClose_implOk_witness [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    RespClose_implSpecP _root_.Perennial.net.http.noBody.Close.impl closeNilModel closeNilModel closeNilModel
      closeNilModel (httpPredsInterp : HttpPreds GF) H := by
  unfold RespClose_implSpecP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro rd ri R γk st r _ _
    wp_start as Hr
    iexfalso
    iapply respReaderP_interp_false
    iexact Hr

/-- `RespCloseAny_implOk`'s witness: vacuous (`respCloserP_interp_false`); `noBody.Close` is the translated body, the
others `closeNilModel`. -/
theorem RespCloseAny_implOk_witness [_root_.Perennial.net.http.Assumptions] :
    RespCloseAny_implSpecP _root_.Perennial.net.http.noBody.Close.impl closeNilModel closeNilModel closeNilModel
      closeNilModel (httpPredsInterp : HttpPreds GF) := by
  unfold RespCloseAny_implSpecP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro rd ri _ _
    wp_start as Hr
    iexfalso
    iapply respCloserP_interp_false
    iexact Hr

/-- `reqURL_okP`'s witness: `reqRestRaw.interp` is the persistent `URL` field and its `*url.URL` (`Interp.lean`), which
it gives again. -/
theorem reqURL_okP_witness : reqURL_specP (httpPredsInterp : HttpPreds GF) := by
  intro r R
  show reqRestRaw.interp r R.meth R.host R.path R.body ⊢ reqRestRaw.interp r R.meth R.host R.path R.body ∗
    ∃ (up : Loc) (u : _root_.Perennial.net.url.URL), reqF go!"URL" r ↦□ up ∗ up ↦□ u
  unfold reqRestRaw.interp
  iintro ⟨%up, %u, #H1, #H2⟩
  isplitr
  · iexists up, u
    isplitr
    · iexact H1
    · iexact H2
  · iexists up, u
    isplitr
    · iexact H1
    · iexact H2

end witnesses

end http
end EtcdGrove
end Perennial
