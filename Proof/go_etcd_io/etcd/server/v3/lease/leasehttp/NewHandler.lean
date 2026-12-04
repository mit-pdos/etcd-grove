/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/leasehttp/NewHandler.lean`: `&leaseHandler{l, waitch}`,
read-only from then on. Lean-first; #85 (2026-12-04).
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
  intro lp γl wc
  wp_start as ⟨#Hinv, #Hpool, #Hwc, %Hb⟩
  wp_auto
  wp_alloc hp as Hh
  ipersist Hh
  wp_auto
  iapply HΦ
  iunfold leasehttp.leaseHandlerOk
  iexists _, lp
  iframe #
  ipureintro
  exact ⟨rfl, Hb⟩

end proof

end EtcdGrove
end Perennial
