/-
Lean-first (no Rocq counterpart).

The in-process `kubernetes.Client.OptimisticDelete` (`Client.OptimisticDelete.spec`): the instance of the one spec
`Client.OptimisticDelete.specV` (`Client__OptimisticDeleteV.lean`, k8s-dist K8-61) at the view of `New`'s client of the
members sending a write at most once (`inProcView` with `clientWriteOnce`, `View.lean`), whose laws are
`inProc_kvField` and `inProc_txnLaws` (from the builder's specs and linkvtxn's `txn_Commit_st`).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__OptimisticDelete
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__OptimisticDeleteV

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

theorem Client.OptimisticDelete.wp_proof (wp_DeleteV : Client.OptimisticDelete.specV (GF := GF) (hG := hG))
    (wp_Txn : EtcdGrove.kv.Txn.spec (GF := GF) (hG := hG))
    (wp_If : EtcdGrove.txn.If.spec (GF := GF) (hG := hG))
    (wp_Then : EtcdGrove.txn.Then.spec (GF := GF) (hG := hG))
    (wp_Else : EtcdGrove.txn.Else.spec (GF := GF) (hG := hG))
    (h_txn_Commit_st : etcd_txnlin.txn_Commit_st.law (GF := GF) (hG := hG)) :
    Client.OptimisticDelete.spec (GF := GF) (hG := hG) := by
  intro _ kc ms V ci cd key rev opts Q hk
  have h := wp_DeleteV kc (inProcView ms V (fun cl => client.clientWriteOnce cl (ms.map client.SrvAt.addr)))
    ci cd key rev opts Q (inProc_kvField ms V _)
    (inProc_txnLaws wp_Txn wp_If wp_Then wp_Else h_txn_Commit_st ms V) hk
  simp only [inProcView, BigAndL.bigAndL_map] at h
  iintro %Φ ⟨#Pi, #Pi2, Hlt, #Hcl, #Hone, #Hregs, #Hctx, #Hce, Hau⟩ HΦ
  iapply h $$ [Hlt Hau] HΦ
  iframe Pi Pi2 Hlt Hau Hctx Hce
  imodintro
  iframe Hcl Hone Hregs

end proof

end kubernetes
end EtcdGrove
end Perennial
