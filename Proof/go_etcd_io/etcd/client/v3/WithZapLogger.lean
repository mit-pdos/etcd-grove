/-
Proof of `Spec/go_etcd_io/etcd/client/v3/WithZapLogger.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.WithZapLogger

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem WithZapLogger.wp_proof : WithZapLogger.spec (GF := GF) (hG := hG) := by
  intro lg
  wp_start as #Hlg
  iapply wp_fupd
  wp_auto
  ipersist lg
  imodintro
  iapply HΦ
  unfold clientOptOk
  iintro !> %c %lg0 %Ψ Hp HΨ
  wp_auto
  wp_bind (App (Val #(methods _ _ _)) (Val #lg))
  iapply (sync.atomic.Pointer.wp_Store (T' := go_uber_org.zap.Logger) go_uber_org.zap.Logger.ty
    (clientLgAddr c) lg)
  · iPkgInit
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists lg0
  iframe Hp
  iintro Hp
  imod Hmask with -
  imodintro
  wp_auto
  iapply HΨ
  iexists lg
  iframe Hp Hlg

end proof

end EtcdGrove
end Perennial
