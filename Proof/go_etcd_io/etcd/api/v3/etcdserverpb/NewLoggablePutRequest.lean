/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/NewLoggablePutRequest.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.NewLoggablePutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

theorem NewLoggablePutRequest.wp_proof : NewLoggablePutRequest.spec (GF := GF) (hG := hG) := by
  intro r c
  wp_start as #Hr
  iunfold EtcdPb.putReqRoC at Hr
  icases Hr with ⟨%Hnn, #Hcells, -, -⟩
  iunfold EtcdPb.putReqCells at Hcells
  icases Hcells with ⟨%ks, %vs, #HF, #Hk, #Hv⟩
  iunfold EtcdPb.putReqFields at HF
  icases HF with ⟨#H1, #H2, #H3, #H4, #H5, #H6⟩
  ihave %Hvl := ownSlice_len _ _ _ $$ Hv
  wp_auto
  wp_alloc p as Hp
  ipersist Hp
  wp_auto
  iapply HΦ
  iframe Hp Hk
  ipureintro
  have := Hvl.1
  word

end proof

end EtcdGrove
end Perennial
