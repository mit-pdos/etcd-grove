/-
`json.Marshal` of a `*storage.continueToken` (`Spec/encoding/json/Marshal.lean`): the encoding/json
model's `Marshal` dispatches it to its `JSONModelMarshalPtr` (`marshalVia`), whose proof gives the
bytes `storage.tokenJson`, `tokJson` at the API version `EncodeContinue` passes.
-/
module

public import Spec.encoding.json.Marshal
public import Spec.encoding.json.Codec.Marshal
public import Spec.k8s_io.apiserver.pkg.storage.continueToken__JSONModelMarshalPtr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [storage_sem : k8s_io.apiserver.pkg.storage.Assumptions]
variable [json_sem : _root_.Perennial.encoding.json.Assumptions]

open k8s_io.apiserver.pkg in
/-- The codec contract of one `json.Marshal(tok)` call: the token, given back with the bytes
`tokenJson t`. -/
def storage.tokenPtrEncJ (l : Loc) (q : DFrac) (t : storage.continueToken) :
    models_lab.jsoncodec.JsonCodec GF :=
  { enc := fun _ Ψ => iprop(l ↦{q} t ∗ (l ↦{q} t -∗ Ψ (some (storage.tokenJson t))))
    dec := fun _ _ _ => iprop(False) }

open k8s_io.apiserver.pkg in
theorem encoding.json.Marshal.wp_proof
    (wp_Marshal : _root_.Perennial.encoding.json.Marshal.spec (GF := GF) (hG := hG))
    (wp_method : storage.continueToken.JSONModelMarshalPtr.spec (GF := GF) (hG := hG)) :
    encoding.json.Marshal.spec (GF := GF) (hG := hG) := by
  intro l q t ht
  rw [← storage.tokenJson_tokJson t ht]
  wp_start_folded as Hl
  have h1 : go.typeSetContains (go.GoType.PointerType storage.continueToken.ty)
      _root_.Perennial.encoding.json.modelMarshalerPtr.ty = true := by go_type_set
  wp_apply (wp_Marshal (storage.tokenPtrEncJ l q t) (fun _ _ => (W64 0, W64 0)) _
    (fun r => iprop(⌜r = some (storage.tokenJson t)⌝ ∗ l ↦{q} t)))
    $$ [Hl] as %s %err Hret
  · iframe
    isplitr
    · simp only [_root_.Perennial.encoding.json.marshalVia, h1, ↓reduceIte,
        _root_.Perennial.encoding.json.marshalAt]
      unfold storage.tokenPtrEncJ; dsimp only
      iintro %Ψ' %Φ' ⟨Hl, Hk⟩ Hpost
      wp_apply (wp_method l l q t) $$ [$Hl] as %s' ⟨Hs, Hcap, Hl⟩
      icases Hpost with ⟨Hok, -⟩
      iapply Hok $$ Hs Hcap
      iapply Hk $$ Hl
    · unfold storage.tokenPtrEncJ; dsimp only
      iframe
      iintro Hl
      iframe
      ipureintro; rfl
  unfold _root_.Perennial.encoding.json.marshalRet
  icases Hret with (⟨%Herr, %bs, Hs, Hcap, %Hbs, Hl⟩ | ⟨%Herr, %Hbs, -⟩)
  · subst Herr
    cases Hbs
    iapply HΦ
    iframe
  · cases Hbs

end proof

end EtcdGrove
end Perennial
