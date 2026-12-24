/- Lean-first (no Rocq counterpart); #102 item 15, 2026-12-24. The proof of `kubeValue`: `Atoi` reads back the decimal form. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeValue
public import Perennial.Spec.strconv.Atoi
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open mvcc (findKey)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

set_option maxHeartbeats 1600000 in
theorem kubeValue.wp_proof (wp_Atoi : strconv.Atoi.spec (GF := GF) (hG := hG)) :
    kubeValue.spec (GF := GF) (hG := hG) := by
  intro l o hc
  wp_start as #Hkv
  ihave #Pstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  cases o with
  | none =>
    iunfold kubernetes.kvOut at Hkv
    icases Hkv with %Hl
    subst Hl
    wp_auto
    rw [show (W64 (kubeN none : Int) : w64) = W64 0 from rfl]
    iapply HΦ
    itrivial
  | some v =>
    obtain ⟨m, h1, h2, h3⟩ := hc v rfl
    iunfold kubernetes.kvOut at Hkv
    icases Hkv with ⟨%Hl, #Hkv⟩
    iunfold txn.kvIs at Hkv
    icases Hkv with ⟨%ks, %vs, -, -, -, -, -, #Hv, #Hvs, -⟩
    wp_auto
    rw [decide_eq_false Hl]
    wp_auto
    wp_apply wp_bytes_to_string vs v.value DFrac.discard $$ [Hvs] as -
    · iframe #
    (try wp_auto)
    wp_apply wp_Atoi as %x %err Hx
    rw [h3, kubeStr, _root_.Perennial.internal.strconv.parseInt_fmtInt10_0]
    simp only
    icases Hx with %Hx
    obtain ⟨rfl, rfl⟩ := Hx
    have hx : (W64 (sint.Z (W64 (m : Int))) : w64) = W64 (m : Int) := by word
    rw [hx]
    have hpos : ¬ (sint.Z (W64 (m : Int)) ≤ sint.Z (W64 0)) := by word
    wp_auto
    simp only [hpos, _root_.decide_false]
    wp_auto
    rw [kubeN_some h2 h3]
    iapply HΦ
    itrivial

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
