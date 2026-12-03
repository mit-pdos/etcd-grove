/-
Proof of `Spec/go_etcd_io/raft/v3/raftpb/jenc_P_bool.lean` (jsongen's generated code, raftpb's
`json_model_gen.go`): `null` for nil, else the pointee (read-only) by `AppendBool`.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.jenc_P_bool
public import Net.Spec.models_lab.jsoncodec.AppendBool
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

theorem raftpb.jenc_P_bool.wp_proof
    (wp_AppendBool : models_lab.jsoncodec.AppendBool.spec (GF := GF) (hG := hG))
    (wp_AppendRaw : models_lab.jsoncodec.AppendRaw.spec (GF := GF) (hG := hG)) :
    raftpb.jenc_P_bool.spec (GF := GF) (hG := hG) := by
  intro b bs p x d hd
  wp_start as ⟨Hb, Hcap, #Hc⟩
  wp_auto
  wp_if_destruct
  · wp_apply wp_AppendRaw $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
    try wp_auto
    iapply HΦ
    iexists _
    iframe
    ipureintro
    simp <;> omega
  · wp_if_destruct
    · exfalso
      have : uint.Z (W64 1000) = 1000 := rfl
      omega
    · iunfold cellRO at Hc
      icases Hc with (%Hn | #Hp)
      · exfalso; simp_all
      wp_auto
      wp_apply wp_AppendBool $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
      try wp_auto
      iapply HΦ
      iexists _
      iframe
      ipureintro
      cases x <;> simp <;> omega

end proof

end EtcdGrove
end Perennial
