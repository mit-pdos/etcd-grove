/-
Lean-first (no Rocq counterpart). Proof of
`Spec/.../schema/membershipBackend__MustReadMembersFromBackendTok.lean` (d4 M1 recF, 2026-12-11):
`membershipBackend__MustReadMembersFromBackend.lean`'s proof on the caller's reader slot
(`readMembersFromBackend.specTok`): no error, so the `lg.Panic` branch is unreachable.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustReadMembersFromBackendTok
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__readMembersFromBackendTok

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

theorem schema.membershipBackend.MustReadMembersFromBackend.wp_proofTok
    (hR : schema.membershipBackend.readMembersFromBackend.specTok (GF := GF) (hG := hG)) :
    schema.membershipBackend.MustReadMembersFromBackend.specTok (GF := GF) (hG := hG) := by
  intro mb lg d W Pk Pr bk qo hdec hm hmr
  wp_start as ⟨#Hbe, #Hlgf, %Hlg, #HB, Hrd, Ho, #Hnc, HRB⟩
  wp_auto
  wp_apply (hR mb lg d W Pk Pr bk qo hdec hm hmr) $$ [Hrd Ho HRB]
    as %mp %rp %err ⟨%Herr, Hrd, Ho, HRB, Hmr, Hrm⟩
  · iframe Hrd Ho HRB; iframe #
  subst Herr
  wp_auto
  iapply HΦ
  iframe Hrd Ho HRB Hmr
  simp only [membership.membersOfBk, membership.membersOf] at *
  iexact Hrm

end proof

end EtcdGrove
end Perennial
