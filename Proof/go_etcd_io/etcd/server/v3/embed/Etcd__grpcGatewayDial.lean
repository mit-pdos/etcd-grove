/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Etcd__grpcGatewayDial.lean`. (real start-up P11, 2026-12-25) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Etcd__grpcGatewayDial

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.Etcd.grpcGatewayDial.wp_proof : embed.Etcd.grpcGatewayDial.spec (GF := GF) (hG := hG) := by
  intro e c γ split hgw
  wp_start as #Hsh
  iunfold embed.etcdShared at Hsh
  icases Hsh with ⟨#Hcfg, -⟩
  simp only [named]
  have hgwf : AccessStrict (PROP := IProp GF) _ _ _ _ :=
    go_etcd_io.etcd.server.v3.embed.Config.Config_access_load_EnableGRPCGateway
      (structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"cfg" e) c DFrac.discard
  icases hgwf.access_strict $$ Hcfg with ⟨#Hgw, -⟩
  clear hgwf
  rw [hgw]
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
