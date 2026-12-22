/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/serverVersionAdapter__UpdateClusterVersion.lean`, over `GoAttach` and `updateClusterVersionV3`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__UpdateClusterVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__GoAttach
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__updateClusterVersionV3

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem serverVersionAdapter.UpdateClusterVersion.wp_proof
    (hGA : EtcdServer.GoAttach.spec (GF := GF) (hG := hG))
    (hU : EtcdServer.updateClusterVersionV3.spec (GF := GF) (hG := hG)) :
    serverVersionAdapter.UpdateClusterVersion.spec (GF := GF) (hG := hG) := by
  intro on va s ver E ρ γr γg
  wp_start as ⟨%Hon, %Hver, #Hva, #Hperm, #Hrd, #Hrvk, #HNR, Hwg, G1⟩
  ihave ⟨G1, %HT1⟩ : levelTok (GF := GF) 1 ∗ ⌜1 < threadBound GF⌝ $$ [G1]
  · ihave %h := levelToks_lt (GF := GF) 1 1 $$ G1
    iframe G1; ipureintro; exact h
  wp_auto
  ipersist s
  ipersist version
  wp_method_call
  wp_call
  (try wp_auto)
  wp_apply hGA s γg _ iprop(True) $$ [Hwg G1] as ⟨Hwg, G1⟩
  · iframe Hwg G1
    isplitr
    · itrivial
    iintro !> %Φ' ⟨-, Hrun, HT⟩ HΦ'
    (try wp_auto)
    wp_method_call
    wp_call
    (try wp_auto)
    iapply fupd_wp
    imod HNR with Hid
    imodintro
    wp_apply hU on s ver E ρ γr $$ [HT Hid] as HT
    · iframe #; iframe HT Hid
      ipureintro; exact ⟨Hon, Hver, HT1⟩
    (try wp_auto)
    iapply HΦ'
    iframe
  (try wp_auto)
  iapply HΦ
  iframe


end proof

end EtcdGrove
end Perennial
