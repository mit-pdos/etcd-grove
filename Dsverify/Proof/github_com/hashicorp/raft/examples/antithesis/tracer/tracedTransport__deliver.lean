/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.tracedTransport.deliver`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__deliver
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__deliverOne
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__await
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__Consumer
public import Perennial.Golang.Theory.Chan.Idioms.Bag

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (StableOp LogOp StableAbs LogAbs isStableStore isLogStore storeN logPtr getLogPost isNotFoundErr Log)
open github_com.hashicorp.raft.proto (RLog)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

set_option goose.wp.extras true

theorem tracedTransport.deliver.wp_proof (wp_await : Tracer.await.spec (GF := GF))
    (wp_Consumer : github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport.Consumer.spec (GF := GF))
    (wp_deliverOne : tracedTransport.deliverOne.spec (GF := GF)) :
    tracedTransport.deliver.spec (GF := GF) := by
  intro tt t tc γa inner snapP wa W C ch
  wp_start as ⟨#Htt, #Hsync, #Hrx, Hdl⟩
  ihave #Htt' := Htt
  iunfold isTT at Htt'
  icases Htt' with ⟨#Hin, #Ht, #Hcons, #Htr, #Htrans, #Hch⟩
  ihave #Htrans' := Htrans
  iunfold github_com.hashicorp.raft.examples.hraftnet.rpctransport.isTrans at Htrans'
  icases Htrans' with ⟨%d, %chi, %pm, %P, -, -, #Hconsi, #Hrpci, -⟩
  iunfold github_com.hashicorp.raft.isRpcChan at Hrpci
  icases Hrpci with ⟨%γi, #Hbi⟩
  ihave #Hpkr : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rpctransport $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_await t tc γa $$ [$Htr] as ⟨-, #Hatt⟩
  try wp_auto
  wp_apply wp_Consumer inner tc.γ snapP wa tc.i W C chi $$ [$Htrans $Hconsi]
  try wp_auto
  irename «in» => Hinp
  wp_for
  wp_apply (wp_bag_receive γi chi (github_com.hashicorp.raft.rpcP tc.γ (wa tc.i) snapP tc.i)) $$ [$Hbi] as %rpc Hrpc
  try wp_auto
  wp_apply wp_deliverOne tt t tc γa inner snapP wa W C ch rpc $$ [$Htt $Hsync $Hrx $Hrpc $Hdl $Hatt] as Hdl
  try wp_auto
  wp_for_post
  iframe

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
