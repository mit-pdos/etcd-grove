/-
Proof of `Spec/.../schema/membershipBackend__MustReadMembersFromBackend.lean` (mrm-noax, 2026-12-05):
`readMembersFromBackend` returns no error, so the `lg.Panic` branch is unreachable. Until 2026-12-05 a
trust-boundary axiom (names-only; D43 M5b′, 2026-10-26, the user's decision).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustReadMembersFromBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__readMembersFromBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
variable [mem_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

theorem schema.membershipBackend.MustReadMembersFromBackend.wp_proof
    (hR : schema.membershipBackend.readMembersFromBackend.spec (GF := GF) (hG := hG)) :
    schema.membershipBackend.MustReadMembersFromBackend.spec (GF := GF) (hG := hG) := by
  intro mb lg d W Pk bk hdec hm hmr
  wp_start as ⟨#Hbe, #Hlgf, %Hlg, #HB, Hpool, Htt, #Hnc, HRB⟩
  wp_auto
  wp_apply (hR mb lg d W Pk (fun _ => iprop(True)) bk hdec hm hmr) $$ [Hpool Htt HRB]
    as %mp %rp %err ⟨%Herr, Hpool, Htt, HRB, Hmr, Hrm⟩
  · iframe Hpool Htt HRB; iframe #
  subst Herr
  wp_auto
  iapply HΦ
  iframe Hpool Htt HRB Hmr
  simp only [membership.membersOfBk, membership.membersOf] at *
  iexact Hrm

end proof

end EtcdGrove
end Perennial
