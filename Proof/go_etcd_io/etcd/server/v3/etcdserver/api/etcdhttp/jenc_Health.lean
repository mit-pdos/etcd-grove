/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/jenc_Health.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.jenc_Health
public import Net.Spec.models_lab.jsoncodec.AppendRaw
public import Net.Spec.models_lab.jsoncodec.AppendString

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

set_option goose.wp.extras true

open models_lab.jsoncodec in
theorem etcdhttp.jenc_Health.wp_proof
    (wp_AppendString : models_lab.jsoncodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_AppendRaw : models_lab.jsoncodec.AppendRaw.spec (GF := GF) (hG := hG)) :
    etcdhttp.jenc_Health.spec (GF := GF) (hG := hG) := by
  intro b bs v d hd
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
    | (wp_apply wp_slice_literal (V := w8)
       isplitr
       · ipureintro; rfl
       iintro %lsl ⟨Hlsl, -⟩
       wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hcap $Hlsl] as %b' ⟨Hb, Hcap, -⟩))
  iapply HΦ
  iframe
  iapply (models_lab.jsoncodec.slice_pts_eq _ _ _ ?_) $$ Hb
  unfold etcdhttp.healthJson
  simp

end proof

end EtcdGrove
end Perennial
