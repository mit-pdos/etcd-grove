/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/jencA_HashKVResponse.lean` (jsongen's generated
code): the response split field by field, its header by `jenc_P_ResponseHeader`, each other exported
field appended, the response reassembled.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.jencA_HashKVResponse
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.jenc_P_ResponseHeader
public import Net.Spec.models_lab.jsoncodec.AppendRaw
public import Net.Spec.models_lab.jsoncodec.AppendUint
public import Net.Spec.models_lab.jsoncodec.AppendInt

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 4000000 in
theorem etcdserverpb.jencA_HashKVResponse.wp_proof
    (wp_P : etcdserverpb.jenc_P_ResponseHeader.spec (GF := GF) (hG := hG))
    (wp_AppendRaw : models_lab.jsoncodec.AppendRaw.spec (GF := GF) (hG := hG))
    (wp_AppendUint : models_lab.jsoncodec.AppendUint.spec (GF := GF) (hG := hG))
    (wp_AppendInt : models_lab.jsoncodec.AppendInt.spec (GF := GF) (hG := hG)) :
    etcdserverpb.jencA_HashKVResponse.spec (GF := GF) (hG := hG) := by
  intro b bs p dq v qh h d hd
  wp_start as ⟨Hb, Hcap, Hp, Hh⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hp
  ihave %Hhnn := typedPointsto_not_null _ _ _ $$ Hh
  iStructNamed Hp
  wp_auto
  wp_if_destruct
  · exfalso
    have : uint.Z (W64 10000) = 10000 := rfl
    omega
  have hd1 : uint.Z (d + W64 1) < 999 := by word
  all_goals repeat' (first
    | (wp_if_destruct <;> (try (exfalso; simp_all; done)))
    | wp_auto
    | wp_apply wp_AppendRaw $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
    | wp_apply wp_AppendUint $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
    | wp_apply wp_AppendInt $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
    | wp_apply (wp_P _ _ _ qh h _ hd1) $$ [$Hb $Hcap $Hh] as %b' ⟨Hb, Hcap, Hh⟩
    | (wp_apply wp_slice_literal (V := w8)
       isplitr
       · ipureintro; rfl
       iintro %lsl ⟨Hlsl, -⟩
       wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hcap $Hlsl] as %b' ⟨Hb, Hcap, -⟩))
  all_goals
    iapply HΦ
    iframe Hcap Hh
    isplitl [Hb]
    · iExactEq Hb
      congr 1
      simp_all [hkvRespJsonV, hkvJObj_fields, hkvJFields, hkvJMember, hkvOptU32, hkvOptI, decU64_setWidth]
    iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe

end proof

end EtcdGrove
end Perennial
