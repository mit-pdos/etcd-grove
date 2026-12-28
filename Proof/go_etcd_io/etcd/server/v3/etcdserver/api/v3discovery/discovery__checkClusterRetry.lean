/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/discovery__checkClusterRetry.lean` over `checkClusterRetry` (`discovery.go`).
Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__checkClusterRetry
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__checkCluster
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__logAndBackoffForRetry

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

theorem discovery.checkClusterRetry.wp_proof
    (wp_check : discovery.checkCluster.spec (GF := GF) (hG := hG))
    (wp_backoff : discovery.logAndBackoffForRetry.spec (GF := GF) (hG := hG)) :
    discovery.checkClusterRetry.spec (GF := GF) (hG := hG) := by
  intro d dc dq t tok id γ dup size σ₀ htok
  unfold discTextOk at htok
  wp_start as ⟨Hlt, Hd, #Hlaw, #Hreads, #Hp0⟩
  ihave #Hinit := discInit_of_isPkgInit $$ Hpkg
  ihave #Hnr : globalAddr nRetries ↦□ W64 4294967295 $$ []
  · iunfold discInit at Hinit
    icases Hinit with ⟨-, #H, -⟩; iexact H
  ihave ⟨%xtm, #Hxtm, #Hxtmok⟩ := discErr_ok (X := ErrTooManyRetries) (m := go!"discovery: too many retries")
    (by simp [discErrMsgs]) $$ Hinit
  iunfold ownDisc at Hd
  icases Hd with ⟨%lg, %cl, %clk, %n1, Hd⟩
  iNamed Hd
  try wp_auto
  wp_if_destruct
  · try wp_auto
    wp_apply wp_backoff d dc dq t tok id γ dup _ $$ [Hret Htmo] as Hd
    · iunfold ownDisc
      iexists lg, cl, clk, _
      iframe
      iframe #
    try wp_auto
    wp_apply (wp_check d dc dq t tok id γ dup size σ₀ htok) $$ [Hlt Hd] as %cls1 %n1' %rev1 %err1 ⟨Hlt, Hd, Hpost⟩
    · iframe Hlt Hd
      iframe #
    try wp_auto
    iapply HΦ
    iframe Hlt Hd
    iexact Hpost
  · try wp_auto
    iapply HΦ
    iframe Hlt
    isplitl [Hret Htmo]
    · iunfold ownDisc
      iexists lg, cl, clk, _
      iframe
      iframe #
    iright
    iunfold checkErr
    iright
    iapply (discErr_notFull (X := ErrTooManyRetries) (m := go!"discovery: too many retries") (by simp [discErrMsgs])
      (by decide) _) $$ Hinit Hxtm

end proof

end v3discovery
end EtcdGrove
end Perennial
