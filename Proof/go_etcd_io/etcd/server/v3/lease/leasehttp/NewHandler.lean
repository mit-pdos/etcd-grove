/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/leasehttp/NewHandler.lean`: `&leaseHandler{waitch, renew,
timeToLive}`, read-only from then on. Lean-first; #85 (2026-12-04); lease timing S5 (2026-12-06).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.NewHandler

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease.leasehttp

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasehttp.Assumptions]

theorem leasehttp.NewHandler.wp_proof : leasehttp.NewHandler.spec (GF := GF) (hG := hG) := by
  intro X rp nf gw wc rf tf
  wp_start as ⟨#Hwc, #Hrf, #Htf⟩
  wp_auto
  wp_alloc hp as Hh
  ipersist Hh
  wp_auto
  iapply HΦ
  iunfold leasehttp.leaseHandlerOk
  iexists _
  iframe #

end proof

end EtcdGrove
end Perennial
