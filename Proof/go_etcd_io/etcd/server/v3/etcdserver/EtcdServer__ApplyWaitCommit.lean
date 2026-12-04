/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__ApplyWaitCommit.lean`: the committed
index (`getCommittedIndex`, over the read side's `srvCommittedInv`), then the registry's `Wait` of it
(the read side's `isWaitTime v.aw (appliedAtLeast γr)`). As the first steps of
`EtcdServer__waitAppliedIndex.lean`. Lean-first; #85 (2026-12-04).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ApplyWaitCommit
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__getCommittedIndex

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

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

theorem EtcdServer.ApplyWaitCommit.wp_proof
    (hGCI : EtcdServer.getCommittedIndex.spec (GF := GF) (hG := hG)) :
    EtcdServer.ApplyWaitCommit.spec (GF := GF) (hG := hG) := by
  intro s on E γr
  wp_start as #Hrd
  iunfold isServerReadM at Hrd
  icases Hrd with ⟨%v, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HCI, #Haw, #HisW, -, -, -, -, -⟩
  wp_auto
  iunfold isWaitTime at HisW
  icases HisW with ⟨%wi, %Hwi, #HW, -⟩
  wp_apply hGCI s γr none $$ [] as %ci ⟨#Hci, -, -⟩
  · iframe #
    simp only [srvCommittedOwnOpt]
    itrivial
  rw [Hwi]
  (try wp_auto)
  wp_apply HW $$ %ci as %awc ⟨%Qaw, #Hawc, #HQ⟩
  (try wp_auto)
  iapply HΦ
  iexists ci, Qaw
  iframe #

end proof

end EtcdGrove
end Perennial
