/-
Proof of `Spec/go_etcd_io/raft/v3/raftpb/jencA_ConfState.lean` (jsongen's generated code, raftpb's
`json_model_gen.go`): `{`, then each non-empty list (`jenc_S_uint64`) and a set `auto_leave`
(`jenc_P_bool`) after its key and a comma but the first, `}`. The exported fields are loaded through
`p` from `ownCSM`'s cells; `pbMsg`'s invariant (the protobuf internals) is never opened.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.jencA_ConfState
public import Net.Spec.models_lab.jsoncodec.AppendRaw

@[expose] public section

-- Build speed: the unused-variables linter cost 0.5s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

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

set_option maxHeartbeats 1000000 in
theorem raftpb.jencA_ConfState.wp_proof
    (wp_S : raftpb.jenc_S_uint64.spec (GF := GF) (hG := hG))
    (wp_P : raftpb.jenc_P_bool.spec (GF := GF) (hG := hG))
    (wp_AppendRaw : models_lab.jsoncodec.AppendRaw.spec (GF := GF) (hG := hG)) :
    raftpb.jencA_ConfState.spec (GF := GF) (hG := hG) := by
  intro b bs p dq c d hd
  wp_start as ⟨Hb, Hcap, Hcs⟩
  iunfold ownCSM at Hcs
  iunfold csPts at Hcs
  icases Hcs with ⟨%sv, %sl, %so, %sn, %pa, Hcs⟩
  iNamed Hcs
  wp_auto
  wp_if_destruct
  · exfalso
    have : uint.Z (W64 10000) = 10000 := rfl
    omega
  have hd1 : uint.Z (d + W64 1) < 1000 := by word
  all_goals repeat' (first
    | wp_if_destruct
    | wp_auto
    | wp_apply wp_AppendRaw $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
    | wp_apply (wp_S _ _ _ _ _ _ hd1) $$ [$Hb $Hcap $Hv] as %b' ⟨%s, Hb, Hcap, Hv, %Hs⟩
    | wp_apply (wp_S _ _ _ _ _ _ hd1) $$ [$Hb $Hcap $Hl] as %b' ⟨%s, Hb, Hcap, Hl, %Hs⟩
    | wp_apply (wp_S _ _ _ _ _ _ hd1) $$ [$Hb $Hcap $Ho] as %b' ⟨%s, Hb, Hcap, Ho, %Hs⟩
    | wp_apply (wp_S _ _ _ _ _ _ hd1) $$ [$Hb $Hcap $Hn] as %b' ⟨%s, Hb, Hcap, Hn, %Hs⟩
    | wp_apply (wp_P _ _ _ _ _ hd1) $$ [$Hb $Hcap $cA] as %b' ⟨%s, Hb, Hcap, %Hs⟩
    | (wp_apply wp_slice_literal (V := w8)
       isplitr
       · ipureintro; rfl
       iintro %lsl ⟨Hlsl, -⟩
       wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hcap $Hlsl] as %b' ⟨Hb, Hcap, -⟩))
  all_goals
    ihave Hcs : ownCSM (GF := GF) p dq c $$ [HV Hv HL Hl HO Ho HN Hn HA]
    · iunfold ownCSM; iunfold csPts
      iexists _, _, _, _, _
      iframe
      iframe #
      all_goals (ipureintro; simp_all)
    iapply HΦ
    iexists _
    iframe
    ipureintro
    unfold raftpb.csIds
    simp only [List.length_append, List.length_cons, List.length_nil] at *
    omega

end proof

end EtcdGrove
end Perennial
