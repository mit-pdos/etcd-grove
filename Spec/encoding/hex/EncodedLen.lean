module

public import Proof.encoding.hex.PkgInit

@[expose] public section

noncomputable section

namespace Perennial.encoding.hex

open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

abbrev EncodedLen.spec : Prop :=
  ∀ (n : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.hex }}
    (App (Val (@! EncodedLen)) (Val #n))
  {{ RET #(n * W64 2); True }}

end Perennial.encoding.hex
