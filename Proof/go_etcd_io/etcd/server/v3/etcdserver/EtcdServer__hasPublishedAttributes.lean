/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__hasPublishedAttributes.lean` (`server.go`,
added by etcd-io/etcd#22525; pr-nocrash/etcd-22525), over its body: `s.MemberID()`, the cluster's
`Member` (a fresh clone or `nil`), and, for a member, the name compared and the client URLs compared by
`slices.Equal` (the trust boundary, `Spec/slices/Equal.lean`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__hasPublishedAttributes
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Member
public import Spec.slices.Equal

@[expose] public section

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

theorem EtcdServer.hasPublishedAttributes.wp_proof
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hMem : membership.RaftCluster.Member.spec (GF := GF) (hG := hG))
    (hEq : slices.Equal.spec (GF := GF) (hG := hG)) :
    EtcdServer.hasPublishedAttributes.spec (GF := GF) (hG := hG) := by
  intro s lid cl
  wp_start as ⟨#Hmid, #Hclf, #Hcl, #Hattr⟩
  iunfold srvAttrsRO at Hattr
  icases Hattr with ⟨%name, %sl, %urls, #Hname, #Hcu, #Hsl, -⟩
  ihave #Hmemp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  wp_auto
  wp_apply hMID s lid
  · iframe #
  (try wp_auto)
  wp_apply (membership.RaftCluster.Member.spec_static hMem cl lid) $$ [] as %m Hm
  · iframe #
  (try wp_auto)
  icases Hm with (%Hnil | ⟨%mv, %pus, %cus, Hm, -, Hcus⟩)
  · subst Hnil
    (try wp_auto)
    iapply HΦ
    itrivial
  ihave ⟨Hm, %Hmnn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hm
  iStructNamed Hm
  iStructNamedSuffix Attributes "A"
  rw [decide_eq_false Hmnn]
  (try wp_auto)
  wp_if_destruct
  · (try (wp_apply hEq _ _ _ _ _ _ $$ [Hcus] as %b -
          · iframe Hcus Hsl))
    (try wp_auto)
    iapply HΦ
    itrivial
  · (try (wp_apply hEq _ _ _ _ _ _ $$ [Hcus] as %b -
          · iframe Hcus Hsl))
    (try wp_auto)
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
