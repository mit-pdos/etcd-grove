/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/discovery__registerSelfRetry.lean` over `registerSelfRetry` (`discovery.go`).
Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__registerSelfRetry
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__registerSelf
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

theorem discovery.registerSelfRetry.wp_proof
    (wp_reg : discovery.registerSelf.spec (GF := GF) (hG := hG))
    (wp_backoff : discovery.logAndBackoffForRetry.spec (GF := GF) (hG := hG)) :
    discovery.registerSelfRetry.spec (GF := GF) (hG := hG) := by
  intro d dc dq t tok id γ dup contents htok hcon
  unfold discTextOk at htok hcon
  wp_start as ⟨Hlt, Hd, #Hputs⟩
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
    wp_apply (wp_reg d dc dq t tok id γ dup contents htok hcon) $$ [Hlt Hd] as %err1 ⟨Hlt, Hd, Hpost⟩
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
    iapply discErr_readable (X := ErrTooManyRetries) (m := go!"discovery: too many retries") (by simp [discErrMsgs]) _ $$ Hinit Hxtm

end proof

end v3discovery
end EtcdGrove
end Perennial
