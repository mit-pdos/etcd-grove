/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/Health__JSONModelMarshal.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health__JSONModelMarshal
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.jenc_Health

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
theorem etcdhttp.Health.JSONModelMarshal.wp_proof
    (wp_enc : etcdhttp.jenc_Health.spec (GF := GF) (hG := hG)) :
    etcdhttp.Health.JSONModelMarshal.spec (GF := GF) (hG := hG) := by
  intro jr v
  wp_start
  wp_auto
  wp_apply wp_slice_make2 (V := w8) (W64 0) as %sl ⟨Hsl, Hcap⟩
  · ipureintro; word
  try wp_auto
  wp_apply (wp_enc _ _ v (W64 0) (by word)) $$ [$Hsl $Hcap] as %b' ⟨Hb, Hcap⟩
  try wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
