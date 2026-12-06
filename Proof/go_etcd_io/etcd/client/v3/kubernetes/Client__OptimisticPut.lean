/-
Lean-first (no Rocq counterpart).

The in-process `kubernetes.Client.OptimisticPut` (`Client.OptimisticPut.spec`): the instance of the one spec
`Client.OptimisticPut.specV` (`Client__OptimisticPutV.lean`, k8s-dist K8-61) at the view of `New`'s client of the
members sending a write at most once (`inProcView` with `clientWriteOnce`, `View.lean`), whose laws are
`inProc_kvField` and `inProc_txnLaws` (from the builder's specs and linkvtxn's `txn_Commit_st`); since FIT (A) step 2
(#81, S-6) at the members' registrations within the workload `wl` (`inProcViewW`, `inProc_txnLawsW`, `txn_Commit_stW`).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__OptimisticPut
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__OptimisticPutV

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

theorem Client.OptimisticPut.wp_proof (wp_PutV : Client.OptimisticPut.specV (GF := GF) (hG := hG))
    (wp_Txn : EtcdGrove.kv.Txn.spec (GF := GF) (hG := hG))
    (wp_If : EtcdGrove.txn.If.spec (GF := GF) (hG := hG))
    (wp_Then : EtcdGrove.txn.Then.spec (GF := GF) (hG := hG))
    (wp_Else : EtcdGrove.txn.Else.spec (GF := GF) (hG := hG))
    (h_txn_Commit_stW : etcd_txnlin.txn_Commit_stW.law (GF := GF) (hG := hG)) :
    Client.OptimisticPut.spec (GF := GF) (hG := hG) := by
  intro _ kc ms wl V ci cd key vsl val rev opts Q hw hlease hk hv
  have h := wp_PutV kc (inProcViewW ms V (fun cl => client.clientWriteOnce cl (ms.map client.SrvAt.addr)) wl)
    wl ci cd key vsl val rev opts Q (inProc_kvFieldW ms V _ wl)
    (inProc_txnLawsW wp_Txn wp_If wp_Then wp_Else h_txn_Commit_stW ms V wl) hlease hw hk hv
  simp only [inProcViewW, BigAndL.bigAndL_map] at h
  iintro %Φ ⟨#Pi, #Pi2, Hlt, #Hcl, #Hone, #Hregs, #Hctx, #Hce, #Hv, Hau⟩ HΦ
  iapply h $$ [Hlt Hau] HΦ
  iframe Pi Pi2 Hlt Hau Hctx Hce Hv
  imodintro
  iframe Hcl Hone Hregs

end proof

end kubernetes
end EtcdGrove
end Perennial
