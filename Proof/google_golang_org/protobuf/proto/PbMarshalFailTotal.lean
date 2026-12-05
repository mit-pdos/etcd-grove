/-
**`PbMarshalFailOk` at a type every content of which marshals** (#37, 2026-12-04): when an instance's
`marshals` holds of every content (`marshals _ := True`: no UTF-8-checked string, no other condition),
the generated marshal never refuses, and `PbMarshalFailOk` follows from the instance's `PbCodecOk` and
`PbOwnedOk`: `appendOk` is `True`, the witness is `PbCodecOk`'s, its size clauses are `PbCodecOk`'s, the
appends are `PbCodecOk`'s (frozen) and `PbOwnedOk`'s (owned) success clauses at the content, which
marshals, and `PbModelIsInit` returns `true` by their init clauses. Nothing new is assumed: a theorem over
the two contracts each instance proves. A defs module (no `wp_proof`); each instance applies it in its
linking module (`X_marshalFailOk_linked`).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalFailOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A type whose every content marshals meets `PbMarshalFailOk`** (see the file header), from its
`PbCodecOk` and `PbOwnedOk`. -/
theorem pbMarshalFailOk_of_total (I : PbTypeC GF) (O : PbOwned I) (hI : PbCodecOk I)
    (hO : PbOwnedOk I O) (htot : ∀ c : I.data.C, I.data.marshals (I.data.modelOf c)) :
    PbMarshalFailOk I O := by
  obtain ⟨-, -, fresh, ⟨hpers, wp_Size1, wp_Append⟩, wp_Size0, wp_IsInit, -, -, -⟩ := hI
  obtain ⟨-, -, -, -, -, -, -, wp_AppendO, wp_IsInitO, -, -, -⟩ := hO
  refine ⟨fun _ => True, fresh, fun c _ => htot c, hpers, wp_Size0, wp_Size1, ?_, ?_, ?_, ?_⟩
  -- PbModelAppend(b, true), frozen and fresh: `PbCodecOk`'s append, the content marshalling
  · intro l c b bs hs
    wp_start_folded as ⟨Hro, Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Append l c b bs (htot c) hs) $$ [$Hat $Hro $Hfr $Hb $Hcap] as %b' ⟨Hb, Hcap, Hkp⟩
    iapply HΦ
    isplitl [Hb Hcap]
    · iexists _; iframe
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; intro _; trivial
  -- the same, owned: `PbOwnedOk`'s
  · intro l c b bs hs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_AppendO l c b bs (htot c) hs) $$ [$Hat $Hown $Hb $Hcap] as %b' ⟨Hown, Hb, Hcap, Hkp⟩
    iapply HΦ
    iframe Hown
    isplitl [Hb Hcap]
    · iexists _; iframe
    isplitl [Hkp]
    · iexact Hkp
    ipureintro; intro _; trivial
  -- PbModelIsInit(), frozen: `true`, the content marshalling
  · intro l c
    wp_start_folded as Hro
    wp_apply (wp_IsInit l c) $$ [$Hro] as %r %Hr
    obtain rfl := Hr (htot c)
    iapply HΦ
    itrivial
  -- PbModelIsInit(), owned
  · intro l c
    wp_start_folded as Hown
    wp_apply (wp_IsInitO l c) $$ [$Hown] as %r ⟨Hown, %Hr⟩
    obtain rfl := Hr (htot c)
    iapply HΦ
    iexact Hown

end proof

end EtcdGrove
end Perennial
