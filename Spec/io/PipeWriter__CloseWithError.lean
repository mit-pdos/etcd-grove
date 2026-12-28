/-
`pw.CloseWithError(err)` (`io.PipeWriter`'s; names only in Perennial; D22 S-h, 2026-10-20): the
pipe's writer end closed, the reader's later reads returning `err` (`io.EOF` for a nil `err`). The
trust boundary (an axiom in `Proof/io/PipeWriter__CloseWithError.lean`); see `Spec/io/Pipe.lean`.
-/
module

public import Proof.io.Defs
public import Proof.errors.ErrStr
public import Perennial.Code.io

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `pw.CloseWithError(err)` of the writer end promised to `Φ`, its reader's errors to `E`, with the
hand-over `T`, at the bytes
`bs` written: given `Φ bs` if `err` is nil (the reader's complete stream is then `bs`), the writer
closed (its predicate consumed: nothing is written after), and `T` handed over if a `Write` has
returned (`c`: the reader had it, see `Proof/io/Defs.lean`); it returns nil (`closeWrite` always
does). (F2b-2's chain, 2026-12-05; #94 pinE, 2026-12-16) A non-nil `err` satisfies the pipe's error
predicate `E` (persistently): the reader's `Read`s return it (`io/pipe.go:98-105, 108-114`), and
`backend.readerStreams … Φ E` says its errors are `E`; a nil `err` makes the reader return `io.EOF`'s
value, of which `io.Pipe`'s caller gave `E`. (Until then `http.errStrOk err` for every `err`.)
(2026-12-23, #91) `io` is initialized: for a nil `err` the body stores `io.EOF`'s value. -/
abbrev io.PipeWriter.CloseWithError.spec : Prop :=
  ∀ (pw : Loc) (Φ : List w8 → Prop) (E : GoInterface → IProp GF) (T : IProp GF) (c : Bool)
    (bs : List w8) (err : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ io.pipeW (GF := GF) pw Φ E T c bs ∗
      ⌜err = GoInterface.nil → Φ bs⌝ ∗ (⌜err = GoInterface.nil⌝ ∨ □ E err) }}
    (App (Val (pw @!! go.GoType.PointerType _root_.Perennial.io.PipeWriter.ty @!!
      go!"CloseWithError")) (Val #err))
  {{ RET #GoInterface.nil; if c then T else True }}

end spec

end EtcdGrove
end Perennial
