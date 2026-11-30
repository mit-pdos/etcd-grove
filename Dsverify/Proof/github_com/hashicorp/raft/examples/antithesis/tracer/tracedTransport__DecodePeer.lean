/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.tracedTransport.DecodePeer`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__DecodePeer
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__DecodePeer

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (aeReq aeResp rvReq rvResp pvReq pvResp tnReq respAnn ChanAnn isHb errNotIn unexpCmd)
open github_com.hashicorp.raft.examples.hraftnet.rpctransport (errStr)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions] [hRB : ReceiptBoundLe GF (2 ^ 62)]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

set_option goose.wp.extras true

theorem tracedTransport.DecodePeer.wp_proof
    (wp_DecodePeer : github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport.DecodePeer.spec (GF := GF) (hG := hG)) :
    tracedTransport.DecodePeer.spec (GF := GF) := by
  intro tt t tc γa inner snapP wa W C ch buf dq b
  wp_start as ⟨#Htt, Hb⟩
  iunfold isTT at Htt
  icases Htt with ⟨#Hin, #Ht, #Hc, #Htr, #Htrans, #Hrpc⟩
  ihave #Hrpk : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rpctransport $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_DecodePeer inner buf dq b $$ [$Hrpk $Hb] as Hb
  try wp_auto
  iapply HΦ
  iexact Hb

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
