/-
Draining a reader into io.Discard. Unlike Copy_Discard.spec, this does not
require knowledge of a finite byte stream or bound the total bytes read.
-/
module

public import Perennial.Proof.io

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A reader that can be drained. Each call may overwrite all of the pool buffer.
The only test on the error compares it to io.EOF, a pointer error. -/
def io.drainRead (read : Expr) : IProp GF :=
  iprop(□ ∀ (p : GoSlice) (xs : List w8),
    {{ isPkgInit pkg_id.io ∗ ⌜xs.length = 8192⌝ ∗ p ↦* xs }}
      (App read (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ∃ ys : List w8, ⌜ys.length = 8192 ∧ io.ptrTyped err⌝ ∗ p ↦* ys }})

/-- The reader's Read method, as invoked by io.discard.ReadFrom. -/
def io.drainReader (ri : GoInterfaceOk) : IProp GF :=
  io.drainRead (Val #(methods ri.ty go!"Read" ri.v))

instance io.drainReader_persistent (ri : GoInterfaceOk) :
    Persistent (io.drainReader (GF := GF) ri) := by
  unfold io.drainReader io.drainRead; infer_instance

end spec
end Perennial
