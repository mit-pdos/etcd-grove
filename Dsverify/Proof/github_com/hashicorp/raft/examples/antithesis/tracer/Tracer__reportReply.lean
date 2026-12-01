/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.Tracer.reportReply`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__reportReply
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__commitIndex
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.appendReq
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.appendResp
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.voteReq
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.preVoteReq
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.voteResp
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evReply
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evReplyTN
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evRecv
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Sink__Emit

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

theorem Tracer.reportReply.wp_proof (wp_commitIndex : Tracer.commitIndex.spec (GF := GF))
    (wp_Name : Name.spec (GF := GF)) (wp_appendReq : appendReq.spec (GF := GF))
    (wp_appendResp : appendResp.spec (GF := GF)) (wp_voteReq : voteReq.spec (GF := GF))
    (wp_preVoteReq : preVoteReq.spec (GF := GF)) (wp_voteResp : voteResp.spec (GF := GF))
    (wp_evReply : evReply.spec (GF := GF)) (wp_evReplyTN : evReplyTN.spec (GF := GF))
    (wp_evRecv : evRecv.spec (GF := GF))
    (wp_Emit : Sink.Emit.spec (GF := GF)) :
    Tracer.reportReply.spec (GF := GF) := by
  intro t tc γa rpc resp Q
  wp_start as ⟨#Ht, Hs⟩
  ihave #Ht' := Ht
  iunfold isTracer at Ht'
  icases Ht' with ⟨%sk, %ch', %rm, %fm, #Hsk, #Hsink, -, -, -, -, -, -⟩
  iunfold replyStep at Hs
  icases Hs with (⟨%He, HQ⟩ | ⟨%He, Hc⟩)
  · obtain ⟨x, hx⟩ : ∃ x, resp.Error' = GoInterface.ok x := by
      cases h : resp.Error' with
      | nil => exact absurd h He
      | ok x => exact ⟨x, rfl⟩
    wp_auto
    simp only [hx]
    wp_auto
    iapply HΦ
    iexact HQ
  · wp_auto
    simp only [He]
    wp_auto
    -- (#68 H2b, helper hh: FC2) the read under the caller's bound, at the names its `Attach` fact is of
    icases Hc with ⟨%kb, Hkb, Hc⟩
    ihave Hx : (∃ γb : ChanNames, isTracer t tc γb ∗
        (⌜kb = 0⌝ ∨ attDone t tc γb ∗ github_com.hashicorp.raft.cidxLb tc.rc kb)) $$ [Hkb]
    · icases Hkb with (%hk0 | ⟨#Has, #Hlb⟩)
      · iexists γa
        iframe Ht
        ileft; ipureintro; exact hk0
      · iunfold attS at Has
        icases Has with ⟨%γa', #Hd⟩
        iexists γa'
        isplitr
        · iapply isTracer_att t tc γa γa'
          iframe Ht Hd
        iright
        iframe Hd Hlb
    icases Hx with ⟨%γb, #Htb, Hkb⟩
    wp_apply wp_commitIndex t tc γb kb $$ [$Htb $Hkb] as %c ⟨#Hcp, %hkc⟩
    try wp_auto
    ihave Hc := Hc $$ %c Hcp %hkc
    icases Hc with (⟨%p, %q, %rq, %rp, %snd, %k0, %ents, %Hcr, #Hp, #Hh, #Hl, Hq, Hk⟩ |
      ⟨%p, %q, %rq, %rp, %snd, %Hcr, #Hp, #Hh, Hq, Hk⟩ |
      ⟨%p, %q, %rq, %rp, %snd, %Hcr, #Hp, #Hh, Hq, Hk⟩ |
      ⟨%p, %q, %rq, %snd, %Hcr, #Hp, #Hh, Hk⟩)
    · obtain ⟨hc, hr⟩ := Hcr
      simp only [hc]
      wp_auto
      simp only [hr]
      wp_auto
      ihave #Hp' := Hp
      iStructNamed Hp'
      iStructNamed RPCHeader
      ihave #Hh' := Hh
      iunfold github_com.hashicorp.raft.hdrOk at Hh'
      icases Hh' with ⟨-, #Hid, -⟩
      wp_auto
      wp_apply wp_bytes_to_string $$ Hid as -
      wp_apply wp_Name (snd : GoString)
      try wp_auto
      wp_apply wp_appendReq p DFrac.discard rq k0 ents $$ [$Hp $Hl] as %g ⟨-, #Hg⟩
      try wp_auto
      wp_apply wp_appendResp q (DFrac.own 1) rp $$ [$Hq] as %gr ⟨Hq, %Hgr⟩
      try wp_auto
      wp_apply wp_evReply go!"append" (nameV snd) g gr c (aeReqV rq ents) (aeRespV rp) $$ [$Hg] as %pe Hpe
      · ipureintro; exact Hgr
      wp_apply wp_Emit sk tc.sc pe (evReplyV go!"append" (nameV snd) (aeReqV rq ents) (aeRespV rp) c) Q $$ [Hpe Hq Hk] as ⟨-, HQ⟩
      · iframe Hsink Hpe
        iapply Hk $$ Hq
      try wp_auto
      iapply HΦ
      iexact HQ
    · obtain ⟨hc, hr⟩ := Hcr
      simp only [hc]
      wp_auto
      repeat (simp only [hr]; wp_auto)
      ihave #Hp' := Hp
      iStructNamed Hp'
      iStructNamed RPCHeader
      ihave #Hh' := Hh
      iunfold github_com.hashicorp.raft.hdrOk at Hh'
      icases Hh' with ⟨-, #Hid, -⟩
      ihave %Hqn := typedPointsto_not_null _ _ _ $$ Hq
      iStructNamed Hq
      wp_auto
      wp_apply wp_bytes_to_string $$ Hid as -
      wp_apply wp_Name (snd : GoString)
      try wp_auto
      wp_apply wp_voteReq p DFrac.discard rq $$ [$Hp] as %g ⟨-, #Hg⟩
      try wp_auto
      wp_apply wp_voteResp rp.Term' rp.Granted' as %gr %Hgr
      try wp_auto
      wp_apply wp_evReply go!"vote" (nameV snd) g gr c (rvReqV rq) (voteRespV rp.Term' rp.Granted') $$ [$Hg] as %pe Hpe
      · ipureintro; exact Hgr
      ihave Hq : q ↦ rp $$ [RPCHeader Term Peers Granted]
      · iapply typedPointsto_combine _ _ _ Hqn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      wp_apply wp_Emit sk tc.sc pe (evReplyV go!"vote" (nameV snd) (rvReqV rq) (voteRespV rp.Term' rp.Granted') c) Q $$ [Hpe Hq Hk] as ⟨-, HQ⟩
      · iframe Hsink Hpe
        iapply Hk $$ Hq
      try wp_auto
      iapply HΦ
      iexact HQ
    · obtain ⟨hc, hr⟩ := Hcr
      simp only [hc]
      wp_auto
      repeat (simp only [hr]; wp_auto)
      ihave #Hp' := Hp
      iStructNamed Hp'
      iStructNamed RPCHeader
      ihave #Hh' := Hh
      iunfold github_com.hashicorp.raft.hdrOk at Hh'
      icases Hh' with ⟨-, #Hid, -⟩
      ihave %Hqn := typedPointsto_not_null _ _ _ $$ Hq
      iStructNamed Hq
      wp_auto
      wp_apply wp_bytes_to_string $$ Hid as -
      wp_apply wp_Name (snd : GoString)
      try wp_auto
      wp_apply wp_preVoteReq p DFrac.discard rq $$ [$Hp] as %g ⟨-, #Hg⟩
      try wp_auto
      wp_apply wp_voteResp rp.Term' rp.Granted' as %gr %Hgr
      try wp_auto
      wp_apply wp_evReply go!"prevote" (nameV snd) g gr c (pvReqV rq) (voteRespV rp.Term' rp.Granted') $$ [$Hg] as %pe Hpe
      · ipureintro; exact Hgr
      ihave Hq : q ↦ rp $$ [RPCHeader Term Granted]
      · iapply typedPointsto_combine _ _ _ Hqn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      wp_apply wp_Emit sk tc.sc pe (evReplyV go!"prevote" (nameV snd) (pvReqV rq) (voteRespV rp.Term' rp.Granted') c) Q $$ [Hpe Hq Hk] as ⟨-, HQ⟩
      · iframe Hsink Hpe
        iapply Hk $$ Hq
      try wp_auto
      iapply HΦ
      iexact HQ
    · obtain ⟨hc, hr⟩ := Hcr
      simp only [hc]
      wp_auto
      repeat (simp only [hr]; wp_auto)
      ihave #Hp' := Hp
      iStructNamed Hp'
      iStructNamed RPCHeader
      ihave #Hh' := Hh
      iunfold github_com.hashicorp.raft.hdrOk at Hh'
      icases Hh' with ⟨-, #Hid, -⟩
      wp_auto
      wp_apply wp_bytes_to_string $$ Hid as -
      wp_apply wp_Name (snd : GoString)
      try wp_auto
      -- (#68 H2b, helper hy: §12.8.b, race S2 (b2)) the receive, then the reply
      ihave #Hz := reqRO_zero (GF := GF)
      wp_apply wp_evRecv go!"timeoutnow" (nameV snd) (Perennial.zero_val G.Req) ({} : Req) $$ [$Hz] as %pe0 Hpe0
      wp_apply wp_Emit sk tc.sc pe0 (evRecvV go!"timeoutnow" (nameV snd) {})
          iprop(∀ r2 : Nat, emitStep tc.sc (evReplyTNV (nameV snd)) r2 (fun r'' => iprop(tc.sc.R r'' ∗ Q)))
          $$ [Hpe0 Hk] as ⟨-, Hk⟩
      · iframe Hsink Hpe0
        iexact Hk
      try wp_auto
      wp_apply wp_evReplyTN (nameV snd) as %pe Hpe
      wp_apply wp_Emit sk tc.sc pe (evReplyTNV (nameV snd)) Q $$ [Hpe Hk] as ⟨-, HQ⟩
      · iframe Hsink Hpe
        iexact Hk
      try wp_auto
      iapply HΦ
      iexact HQ

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
