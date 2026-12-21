/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/kvremote/Ordered.lean`: `Namespaced.spec`, then
`ordering.NewKV.spec` with `OrderViolation` (`OrderViolation.spec`: `ordVfOk` at `False`). Lean-first (no Rocq
counterpart); #101 item 8.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Ordered
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.OrderViolation
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Namespaced
public import Spec.go_etcd_io.etcd.client.v3.ordering.NewKV

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [ord_sem : go_etcd_io.etcd.client.v3.ordering.Assumptions]

theorem Ordered.wp_proof (wp_Namespaced : Namespaced.spec (GF := GF) (hG := hG))
    (wp_NewKV : ordering.NewKV.spec (GF := GF) (hG := hG))
    (wp_OrderViolation : OrderViolation.spec (GF := GF) (hG := hG)) :
    Ordered.spec (GF := GF) (hG := hG) := by
  intro _ c v γ wl dup R
  wp_start as ⟨#Hv, #HR⟩
  ihave #Pord : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.ordering $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Hvf : ordVfOk (GF := GF)
      (functions github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.OrderViolation []) iprop(False) $$ []
  · iunfold ordVfOk
    imodintro
    iintro %op %rr %prev
    iapply (wp_OrderViolation op rr prev)
  wp_auto
  wp_apply (wp_Namespaced c v γ wl dup) as %r1 #Hr1
  · iframe #
  (try wp_auto)
  wp_apply (wp_NewKV r1 go!"ns/" γ wl dup
      (functions github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.OrderViolation []) R iprop(False))
    as %r #Hr
  · iframe #
  iapply HΦ
  iexact Hr

end proof

end etcd_dist
end EtcdGrove
end Perennial
