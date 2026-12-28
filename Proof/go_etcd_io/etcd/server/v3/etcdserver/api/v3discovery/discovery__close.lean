/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/discovery__close.lean` over `close` (`discovery.go`).
Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__close
public import Spec.go_etcd_io.etcd.client.v3.Client__Close

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery
  go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Assumptions]

theorem discovery.close.wp_proof (wp_Close : EtcdGrove.Client.Close.spec (GF := GF) (hG := hG)) :
    discovery.close.spec (GF := GF) (hG := hG) := by
  intro d dc dq t tok id γ dup
  wp_start as Hd
  iunfold ownDisc at Hd
  icases Hd with ⟨%lg, %cl, %clk, %n0, Hd⟩
  iNamed Hd
  ihave #Hcli' := Hcli
  iunfold discCli at Hcli'
  icases Hcli' with ⟨-, -, #Hcl⟩
  ihave %Hnn : ⌜cl ≠ null⌝ $$ []
  · iunfold clientCloseAt at Hcl
    icases Hcl with ⟨%h, -⟩; ipureintro; exact h
  wp_auto
  rw [show decide (cl = null) = false from _root_.decide_eq_false Hnn]
  simp only [Bool.not_false, ↓reduceIte]
  try wp_auto
  wp_apply wp_Close cl $$ [] as %err -
  · iframe #
  try wp_auto
  iapply HΦ
  iunfold ownDisc
  iexists lg, cl, clk, n0
  iframe
  iframe #

end proof

end v3discovery
end EtcdGrove
end Perennial
