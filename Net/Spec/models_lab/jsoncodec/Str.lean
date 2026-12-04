/-
`jsoncodec.Str(b, i)` at any `i` in `b` (the opening quote of a string, where the decoders call
it): the string's decoded contents, `unqFrom bs (i+1)` (real encoding/json's decoding: escapes,
surrogate pairs, U+FFFD for an unpaired surrogate and for each byte of invalid UTF-8; the claim is
the Go code's, `Unquote.lean`), and the index after its closing quote, `unqEnd bs (i+1) + 1`: for
every input, no stuck point. A plain string's contents are its bytes (`unq_okB`). Proved in
`Net/Proof/models_lab/jsoncodec/Str.lean`; until 2026-12-04 a spec of plain strings only (the
decoder was stuck on an escape or a non-ASCII byte), ported from dsverify-lab's `wp_Str`
(`examples/vr/proof/VsrProof/Proof/jsoncodec/GoDec.lean`, lab master 915f964).
-/
module

public import Net.Proof.models_lab.jsoncodec.Base
public import Net.Proof.models_lab.jsoncodec.Unquote

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace models_lab.jsoncodec

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

/-- See the file header. -/
abbrev Str.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64), uint.nat i < bs.length →
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (Val (@! models_lab.jsoncodec.Str)) (Val #b)) (Val #i))
  {{ RET (PairV #(unqFrom bs (uint.nat i + 1))
        #(W64 ((unqEnd bs (uint.nat i + 1) + 1 : Nat) : Int))); b ↦*{dq} bs }}

end spec

end models_lab.jsoncodec
end Perennial
