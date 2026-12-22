/-
Proof of `Spec/go_etcd_io/etcd/client/v3/naming/endpoints/internal/Update__JSONModelUnmarshal.lean` (jsongen's
generated code): `jsoncodec.Valid` accepts `updateJson` (`scanL_updateJson`), then `jdec_Update` on its
three members.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.internal.Update__JSONModelUnmarshal
public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.internal.jdec_Update
public import Net.Spec.models_lab.jsoncodec.Valid
public import Net.Proof.models_lab.jsoncodec.DecPlain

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
theorem internal.Update.JSONModelUnmarshal.wp_proof
    (wp_Valid : models_lab.jsoncodec.Valid.spec (GF := GF) (hG := hG))
    (wp_jdec : internal.jdec_Update.spec (GF := GF) (hG := hG)) :
    internal.Update.JSONModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro jr data dq op addr p u haddr hmd
  wp_start as ⟨Hd, Hp⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hp
  wp_auto
  wp_apply (models_lab.jsoncodec.Valid.spec_ok wp_Valid data dq _ (internal.scanL_updateJson op addr))
    $$ Hd as Hd
  try wp_auto
  wp_if_destruct
  · first | exact absurd rfl Hnn | exact absurd Hif Hnn
  try wp_auto
  wp_apply (wp_jdec data dq _ (W64 0) p err_ptr u [.op op, .addr addr, .metadata] [] hmd
      (by intro m hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · trivial
          · exact haddr
          · trivial)
      (by rw [← internal.updateJson_eq]; simp)) $$ [$Hd $Hp] as ⟨Hd, Hp⟩
  try wp_auto
  rw [internal.updFold_all, hmd]
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
