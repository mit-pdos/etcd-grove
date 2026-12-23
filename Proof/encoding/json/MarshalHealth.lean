/-
`json.Marshal` of an etcdhttp `Health` (`Spec/encoding/json/MarshalHealth.lean`), proved (#102 item 9, 2026-12-22): the
encoding/json model's `Marshal` dispatches a `Health` to its `JSONModelMarshal` (`marshalVia`), whose proof gives the
bytes `etcdhttp.healthJson`.
-/
module

public import Spec.encoding.json.MarshalHealth
public import Spec.encoding.json.Codec.Marshal
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health__JSONModelMarshal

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
variable [eh_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- The codec contract of one `json.Marshal(h)` call: the bytes `healthJson h`. -/
def etcdhttp.healthEncJ (h : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health) : models_lab.jsoncodec.JsonCodec GF :=
  { enc := fun _ Ψ => iprop(Ψ (some (etcdhttp.healthJson h)))
    dec := fun _ _ _ => iprop(False) }

theorem encoding.json.MarshalHealth.wp_proof
    (wp_Marshal : _root_.Perennial.encoding.json.Marshal.spec (GF := GF) (hG := hG))
    (wp_method : etcdhttp.Health.JSONModelMarshal.spec (GF := GF) (hG := hG)) :
    encoding.json.MarshalHealth.spec (GF := GF) (hG := hG) := by
  intro h
  wp_start_folded
  have h1 : go.typeSetContains go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health.ty
      _root_.Perennial.encoding.json.modelMarshalerPtr.ty = false := by go_type_set
  have h2 : go.typeSetContains go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health.ty
      _root_.Perennial.encoding.json.modelMarshaler.ty = true := by go_type_set
  wp_apply (wp_Marshal (etcdhttp.healthEncJ h) (fun _ _ => (W64 0, W64 0)) _
    (fun r => iprop(⌜r = some (etcdhttp.healthJson h)⌝))) $$ [] as %s %err Hret
  · iframe #
    isplitr
    · simp only [_root_.Perennial.encoding.json.marshalVia, h1, h2, Bool.false_eq_true,
        ↓reduceIte, _root_.Perennial.encoding.json.marshalAt]
      unfold etcdhttp.healthEncJ; dsimp only
      iintro %Ψ' %Φ' Hk Hpost
      wp_apply (wp_method h h) as %s' ⟨Hs, Hcap⟩
      icases Hpost with ⟨Hok, -⟩
      iapply Hok $$ Hs Hcap Hk
    · unfold etcdhttp.healthEncJ; dsimp only
      ipureintro; rfl
  unfold _root_.Perennial.encoding.json.marshalRet
  icases Hret with (⟨%Herr, %bs, Hs, Hcap, %Hbs⟩ | ⟨%Herr, %Hbs⟩)
  · subst Herr
    cases Hbs
    iapply HΦ
    iexact Hs
  · cases Hbs

end proof

end EtcdGrove
end Perennial
