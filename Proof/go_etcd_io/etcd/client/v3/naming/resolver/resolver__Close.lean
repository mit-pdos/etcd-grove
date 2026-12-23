/-
Proof of `Spec/go_etcd_io/etcd/client/v3/naming/resolver/resolver__Close.lean` (#102 item 7, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.naming.resolver.resolver__Close
public import Perennial.Proof.sync.Results

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3
  go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.resolver.Assumptions]

theorem resolver.Close.wp_proof : resolver.Close.spec (GF := GF) (hG := hG) := by
  intro r R
  wp_start as H
  iunfold isResolver at H
  icases H with ⟨%cancel, %γc, #Hcf, #Hc, Hwg⟩
  iunfold context.cancelSpec at Hc
  wp_auto
  wp_apply Hc $$ [] as -
  · itrivial
  (try wp_auto)
  wp_apply (sync.join.WaitGroup.wp_Wait _ _ _) $$ [Hwg] as ⟨HR, -⟩
  · iframe Hwg
  (try wp_auto)
  iapply HΦ
  iexact HR

end proof

end naming
end EtcdGrove
end Perennial
