/- Build an option slice whose closures share a resource across calls. -/
module

public import Proof.go_etcd_io.etcd.client.v3.OptsOwn

@[expose] public section
set_option linter.iris.style.nameCheck false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- An owned option slice whose closures each take and return `R`. -/
def optsOwnRes (sl : GoSlice) (gs : List (OpFull → OpFull)) (R : IProp GF) : IProp GF :=
  iprop(∃ fs : List GoFunc, sl ↦* fs ∗ ownSliceCap GoFunc sl (DFrac.own 1) ∗
    [∗list] f;g ∈ fs;gs, optSpecRes f g R)

/-- Frame `R` through each existing option. -/
theorem optsOwn_to_res (sl : GoSlice) (gs : List (OpFull → OpFull)) (R : IProp GF) :
    optsOwn sl gs ⊢ optsOwnRes sl gs R := by
  unfold optsOwn optsOwnRes
  iintro ⟨%fs, Hs, Hc, Hl⟩
  iexists fs
  iframe Hs Hc
  iapply BigSepL2.bigSepL2_mono_of_forall (fun {_ f g} => optSpec_res f g R) $$ Hl

/-- Append one closure to the owned slice. -/
theorem optsOwnRes_snoc (sl : GoSlice) (fs : List GoFunc) (gs : List (OpFull → OpFull))
    (f : GoFunc) (g : OpFull → OpFull) (R : IProp GF) :
    (sl ↦* (fs ++ [f]) ∗ ownSliceCap GoFunc sl (DFrac.own 1) ∗
      ([∗list] f;g ∈ fs;gs, optSpecRes f g R) ∗ optSpecRes f g R : IProp GF) ⊢
      optsOwnRes sl (gs ++ [g]) R := by
  unfold optsOwnRes
  iintro ⟨Hs, Hc, Hl⟩
  iexists fs ++ [f]
  iframe Hs Hc
  iapply BigSepL2.bigSepL2_snoc.2 $$ Hl

/-- Freeze the completed slice for the client. -/
theorem optsOwnRes_persist (sl : GoSlice) (gs : List (OpFull → OpFull)) (R : IProp GF) :
    optsOwnRes sl gs R ⊢ |==> optsAtRes sl gs R := by
  unfold optsOwnRes optsAtRes
  haveI (f : GoFunc) (g : OpFull → OpFull) : Persistent (optSpecRes f g R) := by
    unfold optSpecRes; infer_instance
  iintro ⟨%fs, Hs, -, #Hl⟩
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hl
  ipersist Hs
  imodintro
  iexists fs
  iframe Hs
  isplitr
  · ipureintro; exact Hlen
  imodintro
  iintro %i %f %g %Hf %Hg
  iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ f g => optSpecRes f g R) Hf Hg) $$ Hl

end Perennial.EtcdGrove
end
