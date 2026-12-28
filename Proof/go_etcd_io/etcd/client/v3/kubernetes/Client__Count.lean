/-
Lean-first (no Rocq counterpart).

The in-process `kubernetes.Client.Count` (`Client.Count.spec`): the instance of `Client.Count.specV`
(`Client__CountV.lean`) at the view of `New`'s client of the members, as `Client.List`'s.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__Count
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__CountV

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kubernetes

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open go_etcd_io.etcd.server.v3.etcdserver etcd_txnlin

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.kubernetes.Assumptions]

theorem Client.Count.wp_proof (wp_CountV : Client.Count.specV (GF := GF) (hG := hG))
    (h_range_any : client.client_range_any.law (GF := GF) (hG := hG)) :
    Client.Count.spec (GF := GF) (hG := hG) := by
  intro _ kc ms V ci cd pfx opts Q hpl
  have h := wp_CountV kc (inProcView ms V (fun _ => iprop(emp))) ci cd pfx opts Q
    (inProc_kvField ms V _) (inProc_rangeLaw h_range_any ms V _) hpl
  simp only [inProcView, BigAndL.bigAndL_map] at h
  iintro %Φ ⟨#Pi, #Pi2, Hlt, Hcl, #Hregs, #Hctx, #Hce, #Hau⟩ HΦ
  iapply h $$ [Hlt Hcl] HΦ
  iframe Pi Pi2 Hlt Hcl Hau Hctx Hce Hregs

end proof

end kubernetes
end EtcdGrove
end Perennial
