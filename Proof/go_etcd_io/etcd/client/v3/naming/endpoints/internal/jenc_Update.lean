/-
Proof of `Spec/go_etcd_io/etcd/client/v3/naming/endpoints/internal/jenc_Update.lean` (jsongen's generated code), over
`models.lab/jsoncodec`'s `AppendRaw`, `AppendUint` and `AppendString` and `jencAny` at nil.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.internal.jenc_Update
public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.internal.jencAny
public import Net.Spec.models_lab.jsoncodec.AppendString
public import Net.Spec.models_lab.jsoncodec.AppendRaw
public import Net.Spec.models_lab.jsoncodec.AppendUint
public import Net.Proof.models_lab.jsoncodec.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.endpoints.internal.Assumptions]

set_option goose.wp.extras true

open go_etcd_io.etcd.client.v3.naming.endpoints in
theorem internal.jenc_Update.wp_proof
    (wp_AppendString : models_lab.jsoncodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_AppendRaw : models_lab.jsoncodec.AppendRaw.spec (GF := GF) (hG := hG))
    (wp_AppendUint : models_lab.jsoncodec.AppendUint.spec (GF := GF) (hG := hG))
    (wp_jencAny : internal.jencAny.spec (GF := GF) (hG := hG)) :
    internal.jenc_Update.spec (GF := GF) (hG := hG) := by
  intro b bs v d hm hd
  obtain ⟨op, addr, md⟩ := v
  simp only at hm
  subst hm
  wp_start as ⟨Hb, Hcap⟩
  wp_auto
  wp_if_destruct
  · exfalso
    have : uint.Z (W64 10000) = 10000 := rfl
    omega
  all_goals repeat' (first
    | wp_auto
    | wp_apply wp_AppendRaw $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
    | wp_apply wp_AppendString $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
    | wp_apply wp_AppendUint $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
    | wp_apply wp_jencAny $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
    | (wp_apply wp_slice_literal (V := w8)
       isplitr
       · ipureintro; rfl
       iintro %lsl ⟨Hlsl, -⟩
       wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hcap $Hlsl] as %b' ⟨Hb, Hcap, -⟩))
  iapply HΦ
  iframe
  iapply (models_lab.jsoncodec.slice_pts_eq _ _ _ ?_) $$ Hb
  unfold internal.updateJson
  simp

end proof

end EtcdGrove
end Perennial
