/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.tracedTransport.EncodePeer`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__EncodePeer
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__EncodePeer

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

theorem tracedTransport.EncodePeer.wp_proof
    (wp_EncodePeer : github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport.EncodePeer.spec (GF := GF) (hG := hG)) :
    tracedTransport.EncodePeer.spec (GF := GF) := by
  intro tt t tc γa inner snapP wa W C ch id a
  wp_start as #Htt
  iunfold isTT at Htt
  icases Htt with ⟨#Hin, #Ht, #Hc, #Htr, #Htrans, #Hrpc⟩
  ihave #Hrpk : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rpctransport $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_EncodePeer inner id a $$ [$Hrpk] as %s Hs
  try wp_auto
  iapply HΦ
  iexact Hs

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
