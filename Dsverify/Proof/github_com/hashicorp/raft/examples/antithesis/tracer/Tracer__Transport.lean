/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.Tracer.Transport`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__Transport
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__deliver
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

theorem Tracer.Transport.wp_proof (wp_deliver : tracedTransport.deliver.spec (GF := GF)) :
    Tracer.Transport.spec (GF := GF) := by
  intro t tc γa inner snapP wa W C
  wp_start as ⟨#Htr, #Htrans, #Hsync, #Hrx, Hdl⟩
  wp_auto
  wp_apply (chan.wp_make1 (V := github_com.hashicorp.raft.RPC)) as %ch %γc ⟨#Hchan, %Hcap, Hown⟩
  imod start_bag (github_com.hashicorp.raft.rpcP tc.γ (github_com.hashicorp.raft.raftAnn tc.rc.hk tc.i) snapP tc.i)
    _ ch γc (by simp) $$ Hchan Hown with #Hbag
  try wp_auto
  iStructNamed «$r0»
  ipersist inner
  ipersist t
  ipersist consumer
  ihave #HTT : isTT «$r0_ptr» t tc γa inner snapP wa W C ch $$ []
  · iunfold isTT
    iframe #
    iunfold github_com.hashicorp.raft.isRpcChan
    iexists γc
    iexact Hbag
  try wp_auto
  wp_bind (Fork _)
  iapply (wp_fork_rtok _ _) $$ [Hdl]
  · inext
    iintro %tid Htok
    iapply (wp_deliver «$r0_ptr» t tc γa inner snapP wa W C ch) $$ [Hdl]
    · iframe # Hdl
    inext
    iintro HF
    iexfalso
    iexact HF
  · inext
    try wp_auto
    iapply HΦ
    iexact HTT

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
