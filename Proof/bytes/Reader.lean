/-
Lean-first (no Rocq counterpart).

# `bytes.Reader`: a reader holding bytes (T5(b), 2026-12-05; ledger "`bytes.NewReader`'s one canonical spec")

`readerAt l bs`: the `*bytes.Reader` at `l` reads `bs` next, defined from the fields of Perennial's
translated `bytes.Reader` (`s`, `i`, `prevRune`; go1.27.3 `bytes/reader.go`: "reads from a byte slice",
the unread bytes `s[i:]`). `bytes.NewReader`'s spec (`Spec/bytes/NewReader.lean`) produces it, and
`http.readerHas` admits it as a fixed request body.
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.GeneratedProof.bytes

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The `*bytes.Reader` at `l` reads `bs` next** (exclusive): its struct, and a share `dq` of its slice
`s` holding `all`, its read offset `i` within it, `bs = all[i:]`. A share, not the whole slice: Go's
`Reader` aliases the slice it was made from and never writes it (`NewReader`'s caller may keep a
read-only share). -/
def bytes.readerAt (l : Loc) (bs : List w8) : IProp GF :=
  iprop(∃ (r : _root_.Perennial.bytes.Reader) (all : List w8) (dq : DFrac), l ↦ r ∗ r.s' ↦*{dq} all ∗
    ⌜0 ≤ sint.Z r.i' ∧ sint.nat r.i' ≤ all.length ∧ bs = all.drop (sint.nat r.i')⌝)

end defs

end EtcdGrove
end Perennial
