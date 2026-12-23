/-
`json.Marshal` of a `*internal.Update` (`Spec/encoding/json/MarshalUpdatePtr.lean`; #102 item 7): the
encoding/json model's `Marshal` dispatches a `*Update` to its `JSONModelMarshalPtr` (`marshalVia`: `*Update`
has that method), whose proof gives the bytes `internal.updateJson`.
-/
module

public import Spec.encoding.json.MarshalUpdatePtr
public import Spec.encoding.json.Codec.Marshal
public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.internal.Update__JSONModelMarshalPtr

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
variable [json_sem : encoding.json.Assumptions]
variable [nam_sem : go_etcd_io.etcd.client.v3.naming.endpoints.internal.Assumptions]

open go_etcd_io.etcd.client.v3.naming.endpoints in
/-- The codec contract of one `json.Marshal` of `*l`: the record, given back with its bytes. -/
def internal.updatePtrEncJ (l : Loc) (dq : DFrac) (u : internal.Update) :
    models_lab.jsoncodec.JsonCodec GF :=
  { enc := fun _ Ψ => iprop(l ↦{dq} u ∗ (l ↦{dq} u -∗ Ψ (some (internal.updateJson u.Op' u.Addr'))))
    dec := fun _ _ _ => iprop(False) }

open go_etcd_io.etcd.client.v3.naming.endpoints in
theorem encoding.json.MarshalUpdatePtr.wp_proof
    (wp_Marshal : _root_.Perennial.encoding.json.Marshal.spec (GF := GF) (hG := hG))
    (wp_method : internal.Update.JSONModelMarshalPtr.spec (GF := GF) (hG := hG)) :
    encoding.json.MarshalUpdatePtr.spec (GF := GF) (hG := hG) := by
  intro l dq u hmd
  wp_start_folded as Hl
  have h1 : go.typeSetContains (go.GoType.PointerType internal.Update.ty)
      _root_.Perennial.encoding.json.modelMarshalerPtr.ty = true := by go_type_set
  wp_apply (wp_Marshal (internal.updatePtrEncJ l dq u) (fun _ _ => (W64 0, W64 0)) _
    (fun r => iprop(⌜r = some (internal.updateJson u.Op' u.Addr')⌝ ∗ l ↦{dq} u)))
    $$ [Hl] as %s %err Hret
  · iframe
    isplitr
    · simp only [_root_.Perennial.encoding.json.marshalVia, h1, ↓reduceIte,
        _root_.Perennial.encoding.json.marshalAt]
      unfold internal.updatePtrEncJ; dsimp only
      iintro %Ψ' %Φ' ⟨Hl, Hk⟩ Hpost
      wp_apply (wp_method l l dq u hmd) $$ [$Hl] as %s' ⟨Hs, Hcap, Hl⟩
      icases Hpost with ⟨Hok, -⟩
      iapply Hok $$ Hs Hcap
      iapply Hk $$ Hl
    · unfold internal.updatePtrEncJ; dsimp only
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
