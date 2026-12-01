/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.Tracer.Attach`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__Attach
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__observe
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__syncRole
public import Dsverify.Spec.github_com.hashicorp.raft.NewObserver
public import Dsverify.Spec.github_com.hashicorp.raft.Raft__RegisterObserver

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (aeReq aeResp rvReq rvResp pvReq pvResp tnReq respAnn ChanAnn isHb errNotIn unexpCmd)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions] [hRB : ReceiptBoundLe GF (2 ^ 62)]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

set_option goose.wp.extras true

theorem Tracer.Attach.wp_proof (wp_observe : Tracer.observe.spec (GF := GF))
    (wp_NewObserver : github_com.hashicorp.raft.NewObserver.spec (GF := GF) (hG := hG))
    (wp_RegisterObserver : github_com.hashicorp.raft.Raft.RegisterObserver.spec (GF := GF) (hG := hG))
    (wp_syncRole : Tracer.syncRole.spec (GF := GF)) :
    Tracer.Attach.spec (GF := GF) := by
  intro t tc γa r nm
  wp_start as ⟨#Ht, Htok, %Hrnn, #Hraft, #Hobs, #Hsync⟩
  ihave #Hpr : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft $$ []
  · iPkgInit
  iunfold attachTok at Htok
  icases Htok with ⟨%ch, #Hch, Hb, Hr⟩
  wp_auto
  ipersist t
  wp_apply wp_NewObserver tc.γ { tc.rc with names := nm } tc.i r _ $$ [] as %o #Ho
  · isplitl []
    rotate_left
    · ipureintro; simp [func.nil]
    iunfold github_com.hashicorp.raft.filterOk
    imodintro
    iintro %ob %s %st0 %d %Φ' - Harg Hrole Hob HΦ'
    ihave Hrole := (obsRole_names tc.rc nm tc.i st0 false d s.term).1 $$ Hrole
    wp_auto
    wp_apply wp_observe t tc γa ob r d s st0 $$ [$Ht $Hobs $Hob $Harg $Hrole] as ⟨Hob, Harg, Hrole⟩
    try wp_auto
    ihave Hrole := (obsRole_names tc.rc nm tc.i st0 true d s.term).2 $$ Hrole
    iapply HΦ' $$ %false Harg Hrole Hob
  wp_apply wp_RegisterObserver r tc.γ { tc.rc with names := nm } tc.i o $$ [$Hraft $Ho] as #Hreg
  try wp_auto
  ipersist Hr
  ihave #Hatt : attP t tc $$ []
  · iunfold attP
    iexists r, nm
    iframe Hr Hraft
    isplitr
    · ipureintro; exact Hrnn
    iapply obsRegW_names tc.rc nm
    iexact Hreg
  wp_apply (wp_broadcast_chan_close ch γa (attP t tc)) $$ [$Hb $Hatt] as -
  try wp_auto
  ihave Hstep := syncLaw_open tc $$ Hsync
  wp_apply wp_syncRole t tc γa false iprop(True) $$ [$Ht Hstep]
  · isplitr
    · iapply attDone_false
    iapply syncArg_false
    isplit
    · itrivial
    · iexact Hstep
  try wp_auto
  iapply HΦ
  itrivial

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
