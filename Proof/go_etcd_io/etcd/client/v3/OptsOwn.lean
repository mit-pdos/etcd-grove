/- Build a client option slice by successive appends, then give it to the client read-only.
Shared by txnwork and the gRPC proxy request converters. -/
module

public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas

@[expose] public section
set_option linter.iris.style.nameCheck false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **An owned `[]OpOption` slice being built** (by `append`): its closures with the transformers
`gs`, its capacity owned. -/
def optsOwn (sl : GoSlice) (gs : List (OpFull → OpFull)) : IProp GF :=
  iprop(∃ fs : List GoFunc, sl ↦* fs ∗ ownSliceCap GoFunc sl (DFrac.own 1) ∗
    [∗list] f;g ∈ fs;gs, optSpec f g)

/-- An empty slice literal. -/
theorem optsOwn_nil (sl : GoSlice) :
    (sl ↦* ([] : List GoFunc) ∗ ownSliceCap GoFunc sl (DFrac.own 1) : IProp GF) ⊢ optsOwn sl [] := by
  iintro ⟨Hs, Hc⟩
  iunfold optsOwn
  iexists []
  iframe Hs Hc
  iapply BigSepL2.bigSepL2_nil.2; iempintro

/-- `append` of one closure (what `wp_slice_append` returns). -/
theorem optsOwn_snoc (sl : GoSlice) (fs : List GoFunc) (gs : List (OpFull → OpFull)) (f : GoFunc)
    (g : OpFull → OpFull) :
    (sl ↦* (fs ++ [f]) ∗ ownSliceCap GoFunc sl (DFrac.own 1) ∗ ([∗list] f;g ∈ fs;gs, optSpec f g) ∗
      optSpec f g : IProp GF) ⊢ optsOwn sl (gs ++ [g]) := by
  iintro ⟨Hs, Hc, Hl, #Hf⟩
  iunfold optsOwn
  iexists fs ++ [f]
  iframe Hs Hc
  iapply BigSepL2.bigSepL2_snoc.2
  iframe Hl
  iexact Hf

/-- A one-closure slice literal, owned. -/
theorem optsOwn_one (sl : GoSlice) (f : GoFunc) (g : OpFull → OpFull) :
    (sl ↦* [f] ∗ ownSliceCap GoFunc sl (DFrac.own 1) ∗ optSpec f g : IProp GF) ⊢ optsOwn sl [g] := by
  iintro ⟨Hs, Hc, #Hf⟩
  iunfold optsOwn
  iexists [f]
  iframe Hs Hc
  iapply BigSepL2.bigSepL2_cons.2
  iframe Hf
  iapply BigSepL2.bigSepL2_nil.2; iempintro

/-- **A built slice, read-only**: `optsAt`. -/
theorem optsAt_of_own (sl : GoSlice) (fs : List GoFunc) (gs : List (OpFull → OpFull)) :
    (sl ↦*□ fs ∗ [∗list] f;g ∈ fs;gs, optSpec f g : IProp GF) ⊢ optsAt sl gs := by
  iintro ⟨#Hs, Hl⟩
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hl
  ihave #Hl : □ ([∗list] f;g ∈ fs;gs, optSpec (GF := GF) f g) $$ [Hl]
  · iintuitionistic Hl
    iexact Hl
  iunfold optsAt
  iexists fs
  iframe Hs
  isplitr
  · ipureintro; exact Hlen
  imodintro
  iintro %i %f %g %Hf %Hg
  iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ f g => optSpec (GF := GF) f g) Hf Hg) $$ Hl

/-- **An owned slice, frozen** (the caller hands it to the client read-only). -/
theorem optsOwn_persist (sl : GoSlice) (gs : List (OpFull → OpFull)) :
    optsOwn (GF := GF) sl gs ⊢ |==> optsAt sl gs := by
  iintro Ho
  iunfold optsOwn at Ho
  icases Ho with ⟨%fs, Hs, -, Hl⟩
  ipersist Hs
  imodintro
  iapply optsAt_of_own $$ [$Hs $Hl]

end Perennial.EtcdGrove
end
