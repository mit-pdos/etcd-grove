/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/newSnapshotDigestReader.lean`
(pr-nocrash/etcd-22953). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.newSnapshotDigestReader
public import Spec.crypto.sha256.New

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

theorem rafthttp.newSnapshotDigestReader.wp_proof
    (hNew : sha256.New.spec (GF := GF) (hG := hG)) :
    rafthttp.newSnapshotDigestReader.spec (GF := GF) (hG := hG) := by
  intro rd f Src F Pre Φ e r0 Hr0
  wp_start as ⟨#Hrd, #Hfin, HS⟩
  ihave #Hsh : isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256 $$ []
  · iPkgInit
  try wp_auto
  wp_apply hNew as %h ⟨%hi, %Hh, Hho, #Hhk⟩
  try wp_auto
  iapply HΦ
  iunfold digestOwn
  iexists _, hi
  iframe «$r0» Hho HS
  iframe #
  ipureintro
  exact ⟨Hh, Hr0, fun h => absurd rfl h⟩

end proof

end EtcdGrove
end Perennial
