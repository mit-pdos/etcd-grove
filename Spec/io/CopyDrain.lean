/-
Draining a reader into io.Discard. Unlike Copy_Discard.spec, this does not
require knowledge of a finite byte stream or bound the total bytes read.
-/
module

public import Proof.io.DrainReader

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The discard fast path for a source without WriteTo. The count can wrap,
and the caller ignores both results. -/
abbrev io.Copy.specDrain : Prop :=
  ∀ (ri : GoInterfaceOk), go.typeSetContains ri.ty io.WriterTo.ty = false →
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ io.drainReader ri }}
      (App (App (Val (@! io.Copy)) (Val #(interface.mkOk io.discard.ty #io.discard.mk)))
        (Val #(GoInterface.ok ri)))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); True }}

end spec
end Perennial
