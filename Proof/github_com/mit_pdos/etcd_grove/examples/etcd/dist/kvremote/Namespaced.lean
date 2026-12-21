/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/kvremote/Namespaced.lean`: `NewKV.spec` once
(`[] ++ "ns/"`) or twice (`([] ++ "ns") ++ "/"`), each prefix meeting `nsPfxOk` (by `decide`).
Lean-first (no Rocq counterpart); etcd-grove#100.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Namespaced
public import Spec.go_etcd_io.etcd.client.v3.namespace.NewKV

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
variable [ns_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

theorem kvViewAt_cast {v : GoInterfaceOk} {p q : GoString} (h : p = q) (γ : KVNames) (wl : Option KVWl)
    (dup : Bool) : kvViewAt (GF := GF) v p γ wl dup ⊢ kvViewAt (GF := GF) v q γ wl dup := by
  subst h; exact .rfl

theorem Namespaced.wp_proof (wp_NewKV : «namespace».NewKV.spec (GF := GF) (hG := hG)) :
    Namespaced.spec (GF := GF) (hG := hG) := by
  intro c v γ wl dup
  wp_start as #Hv
  ihave #Pns : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  wp_auto
  wp_if_destruct
  · wp_apply (wp_NewKV v [] go!"ns/" γ wl dup) as %r #Hr
    · iframe #
      ipureintro; decide
    iapply HΦ
    iapply (kvViewAt_cast (by rfl) γ wl dup) $$ Hr
  · wp_apply (wp_NewKV v [] go!"ns" γ wl dup) as %r1 #Hr1
    · iframe #
      ipureintro; decide
    wp_apply (wp_NewKV r1 ([] ++ go!"ns") go!"/" γ wl dup) as %r2 #Hr2
    · iframe #
      ipureintro; decide
    iapply HΦ
    iapply (kvViewAt_cast (by decide) γ wl dup) $$ Hr2

end proof

end etcd_dist
end EtcdGrove
end Perennial
