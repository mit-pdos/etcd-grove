/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/version/DowngradeInfo__JSONModelMarshalPtr.lean` (jsongen's
generated code): the type assertion holds, the pointer is not nil, `jenc_DowngradeInfo(make([]byte, 0),
*x, 0)`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo__JSONModelMarshalPtr
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.jenc_DowngradeInfo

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.version.Assumptions]

set_option goose.wp.extras true

open go_etcd_io.etcd.server.v3.etcdserver in
theorem version.DowngradeInfo.JSONModelMarshalPtr.wp_proof
    (wp_enc : version.jenc_DowngradeInfo.spec (GF := GF) (hG := hG)) :
    version.DowngradeInfo.JSONModelMarshalPtr.spec (GF := GF) (hG := hG) := by
  intro jr l q v
  wp_start as Hl
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; simp_all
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
