/-
**How a message's holder holds it: owned or frozen** (#81 K-a1, 2026-12-04; design
`grpc/ka1/DESIGN.md` §1). grpc's `codecV2.Marshal` sizes and marshals a message its caller holds either
owned (`PbOwned.ownC`: a request built as a struct literal, which one thread owns) or frozen for good
(`PbModelC.roC`: a reply that is also its persistent receive-side model). `pbHeld I O h l c` is one of
the two, as `h` says; the codec's spec takes it and gives it back. Generic: no instance here.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbOwned

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- How a message's holder holds it: owned (`PbOwned.ownC`) or frozen for good (`PbModelC.roC`). -/
inductive PbHold where
  | own
  | frozen
  deriving DecidableEq

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`l` holds the content `c`, as `h` says**: owned (`O.ownC l c`) or frozen (`I.data.roC l c`). -/
def pbHeld (I : PbTypeC GF) (O : PbOwned I) : PbHold → Loc → I.data.C → IProp GF
  | .own, l, c => O.ownC l c
  | .frozen, l, c => I.data.roC l c

/-- A held message's unknown fields are valid (`PbOwnedOk`'s `ownC` law, or `roC_ufValid`). -/
theorem pbHeld_ufValid (I : PbTypeC GF) (O : PbOwned I) (hO : PbOwnedOk I O) (h : PbHold) (l : Loc)
    (c : I.data.C) : pbHeld I O h l c ⊢ ⌜I.data.ufValid c⌝ := by
  cases h with
  | own => exact hO.2.2.2.2.1 l c
  | frozen => exact I.data.roC_ufValid l c

/-- A held message keeps its unknown fields' validity as a pure fact. -/
theorem pbHeld_ufValid_keep (I : PbTypeC GF) (O : PbOwned I) (hO : PbOwnedOk I O) (h : PbHold)
    (l : Loc) (c : I.data.C) : pbHeld I O h l c ⊢ pbHeld I O h l c ∗ ⌜I.data.ufValid c⌝ :=
  persistent_entails_left (pbHeld_ufValid I O hO h l c)

/-- **A held message's encoding has its size as length**, when it marshals and its size fits an `int`
(the instance's `enc_ok`, its unknown fields being valid). -/
theorem pbEncC_length_of_ufValid (I : PbTypeC GF) (c : I.data.C) (hm : I.data.marshals (I.data.modelOf c))
    (hu : I.data.ufValid c) (hs : I.data.size c < 2 ^ 63) : (pbEncC I c).length = I.data.size c :=
  (I.encd.enc_ok c hm hu hs).2

end defs

end EtcdGrove
end Perennial
