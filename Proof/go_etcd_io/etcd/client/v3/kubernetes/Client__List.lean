/-
Lean-first (no Rocq counterpart).

The in-process `kubernetes.Client.List` (`Client.List.spec`): the instance of the one spec
`Client.List.specV` (`Client__ListV.lean`, k8s-dist K8-61) at the view of `New`'s client of the members
(`inProcView`, `View.lean`), whose laws are `inProc_kvField` and `inProc_rangeLaw` (from
`client_range_any`).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__List
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__ListV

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

theorem Client.List.wp_proof (wp_ListV : Client.List.specV (GF := GF) (hG := hG))
    (h_range_any : client.client_range_any.law (GF := GF) (hG := hG)) :
    Client.List.spec (GF := GF) (hG := hG) := by
  intro _ kc ms V ci cd pfx opts Q hpl hcl hrev hlim hcont
  have h := wp_ListV kc (inProcView ms V (fun _ => iprop(emp))) ci cd pfx opts Q
    (inProc_kvField ms V _) (inProc_rangeLaw h_range_any ms V _) hpl hcl hrev hlim hcont
  simp only [inProcView, BigAndL.bigAndL_map] at h
  iintro %Φ ⟨#Pi, #Pi2, Hlt, Hcl, #Hregs, #Hctx, #Hce, Hau⟩ HΦ
  iapply h $$ [Hlt Hcl Hau] HΦ
  iframe Pi Pi2 Hlt Hcl Hau Hctx Hce Hregs

end proof

end kubernetes
end EtcdGrove
end Perennial
