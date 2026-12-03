/-
Proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfState__JSONModelMarshalPtr.lean` (jsongen's generated
code, raftpb's `json_model_gen.go`): the type assertion holds; `null` for nil, else
`jencA_ConfState(make([]byte, 0), x, 0)`, at the conf state's address.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__JSONModelMarshalPtr
public import Net.Spec.models_lab.jsoncodec.AppendRaw

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.raftpb.Assumptions]

set_option goose.wp.extras true

theorem raftpb.ConfState.JSONModelMarshalPtr.wp_proof
    (wp_enc : raftpb.jencA_ConfState.spec (GF := GF) (hG := hG))
    (wp_AppendRaw : models_lab.jsoncodec.AppendRaw.spec (GF := GF) (hG := hG)) :
    raftpb.ConfState.JSONModelMarshalPtr.spec (GF := GF) (hG := hG) := by
  intro jr l c
  wp_start as Hpre
  wp_auto
  wp_if_destruct
  · wp_apply wp_slice_make2 (V := w8) (W64 0) as %sl ⟨Hsl, Hcap⟩
    · ipureintro; word
    try wp_auto
    wp_apply wp_AppendRaw $$ [$Hsl $Hcap] as %b' ⟨Hb, Hcap⟩
    try wp_auto
    iapply HΦ
    iexists _
    iframe
    ipureintro
    simp <;> omega
  · icases Hpre with (%Hn | Hc)
    · exfalso; simp_all
    wp_apply wp_slice_make2 (V := w8) (W64 0) as %sl ⟨Hsl, Hcap⟩
    · ipureintro; word
    try wp_auto
    wp_apply (wp_enc _ _ l DFrac.discard c (W64 0) (by word)) $$ [$Hsl $Hcap $Hc]
      as %b' ⟨%s, Hb, Hcap, -, %Hs⟩
    try wp_auto
    iapply HΦ
    iexists _
    iframe
    ipureintro
    simp only [List.length_nil, Nat.zero_add] at Hs
    exact Hs

end proof

end EtcdGrove
end Perennial
