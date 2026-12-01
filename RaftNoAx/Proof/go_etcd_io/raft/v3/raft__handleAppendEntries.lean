-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/raft__handleAppendEntries.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of election_proof/proof_raft__handleAppendEntries.v.

raft v3.7 (stage R4): the message (`msgIn`, taken) lends its `Entries` slice to
`logSliceFromMsgApp`; the elements are read-only, so the message is put back at once without its
capacity, which goes to `maybeAppend`. The scalars are read by the getters; each reply
`&pb.Message{To: m.From, Type: MsgAppResp.Enum(), Index: new(...), ...}` shares the request's
`From` cell and is built owned (`msgOwn_lit0`).
-/
module

public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__handleAppendEntries
public import RaftNoAx.Spec.go_etcd_io.raft.v3.logSliceFromMsgApp
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__maybeAppend
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__term
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__zeroTermOnOutOfBounds
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__lastIndex
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__findConflictByTerm
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__send
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetCommit
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetIndex
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetLogTerm
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetFrom
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.MessageType__Enum
public import RaftNoAx.Proof.go_etcd_io.raft.v3.LemmasSendRB
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedSend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- `r.send(&pb.Message{To: dst, Type: pb.MsgAppResp.Enum(), Index: ..., ...})`, the reply
built: `SendOk`'s `MsgAppResp` clause (d) with no entries; (Q8 stage 1, slice 7) the caller's gate
(`∀ s1 mm`, for the replies whose send ends in `P`) instantiated at the reply. -/
private theorem wp_send_appResp (wp_raft_send : raft.send.spec (GF := GF) (hG := hG))
    (c : CfgM) (r : Loc) (id : w64) (s : NState) (ml : Loc) (dst idx hintterm hint : w64)
    (rej : Bool) (Hdst : dst ≠ id) (Htz : s.term ≠ W64 0) (tr : Option GName) (Htr : s.gh.tr = tr)
    (P : NState → Prop) (G : IProp GF) (G' : List Msg → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ ownRaftPhysCV c c.voters r id s ∗
        msgOwnZ s.gh.sn.sz ml (DFrac.own 1) ⟨⟨W32 4, dst, 0, 0, hintterm, idx, 0, 0, rej, hint⟩, [], none, [], []⟩ ∗
        ⌜P (sendMsgs s [appResp id s dst rej idx hintterm hint])⌝ ∗ G ∗
        (∀ (s1 : NState) (mm : Msg), ⌜P (sendMsgs s1 [mm])⌝ -∗
          G -∗ HookGateOpt tr r (sendOutGate id s1 c MsgAppResp [mm]) (G' (sendMsgs s1 [mm]).outbox)) }}
      (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"send")) (Val #ml))
    {{ RET #(); ownRaftPhysCV c c.voters r id (sendMsgs s [appResp id s dst rej idx hintterm hint]) ∗
        G' (sendMsgs s [appResp id s dst rej idx hintterm hint]).outbox }} := by
  iintro %Φ ⟨#Hpkg, Hphys, Hm, %HP, HG, Hgate⟩ HΦ
  ihave Hg := Hgate $$ %s %(appResp id s dst rej idx hintterm hint) %HP HG
  have Hns : s.gh.tr ≠ none → ∃ ty, mtypeOf (W32 4) = some ty ∧ ty ≠ MsgType.snap := fun _ => mtypeOf_send_eq rfl
  wp_apply wp_raft_send c r id s ml _ [] none [] [] [appResp id s dst rej idx hintterm hint]
      (G' (sendMsgs s [appResp id s dst rej idx hintterm hint]).outbox)
      (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Htz, fun h => absurd h Hdst, rfl⟩))))
      (fun h => absurd h (by simp [MsgSnap]))
      (fun h => absurd h (by simp [MsgApp])) rfl Hns $$ [$Hphys $Hm Hg] as ⟨Hphys, HG'⟩
  · isplitr
    · iapply tsSrc_ne; exact (fun h => absurd h (by simp [MsgSnap]))
    iapply hookGateOpt_congr tr _ r (sendOutGate id s c MsgAppResp [appResp id s dst rej idx hintterm hint])
      _ _ Htr.symm (by rfl)
    iexact Hg
  iapply HΦ
  iframe Hphys
  iidx HG'

set_option hygiene false in
/-- The reply's prefix: `To: m.From` (the request's cell, shared), `Type: MsgAppResp.Enum()`. -/
local macro "reply_head" : tactic => `(tactic| (
  icases msgPtsC_From_acc _ _ _ _ _ $$ Hm with ⟨%pfr, HFr, #cFr, HmB⟩
  wp_auto
  ihave Hm := HmB $$ HFr
  try rw [show raftpb.MsgAppResp = #((W32 4 : raftpb.MessageType)) from rfl]
  haveI : go.NotInterface go.int32 := ⟨by unfold go.int32; trivial⟩
  wp_apply wp_MessageType_Enum (W32 4)
  iintro %pty Hpty
  imod cellRO_alloc $$ Hpty with #cTy
  try wp_auto))

/-- The three exits of `HandleAppResult`, in the body's order.

- `a.prev.index < committed`: `committed` is read twice through the log's struct
  (`ownRaftLog_struct`), once for the test and once for the reply.
- `maybeAppend`: the log is taken out at its state and put back at whatever
  `maybeAppend` leaves (`ownRaftPhysC_log_at`); on `ok` that is the new `ls'`, on `!ok`
  its spec says `ls' = ls`.
- the reject path: the `Debugf`'s arguments call `term(m.Index)` and hand its error to
  `zeroTermOnOutOfBounds`, whose premise is exactly `term`'s last conjunct; then
  `min(m.Index, lastIndex())`, `findConflictByTerm`, and the rejecting reply.

Every `send` is `SendOk`'s `MsgAppResp` clause (d) with no entries. -/
theorem raft.handleAppendEntries.wp_proof
    (wp_logSliceFromMsgApp : logSliceFromMsgApp.spec (GF := GF) (hG := hG))
    (wp_raftLog_maybeAppend : raftLog.maybeAppend.spec (GF := GF) (hG := hG))
    (wp_raftLog_term : raftLog.term.spec (GF := GF) (hG := hG))
    (wp_raftLog_zeroTermOnOutOfBounds : raftLog.zeroTermOnOutOfBounds.spec (GF := GF) (hG := hG))
    (wp_raftLog_lastIndex : raftLog.lastIndex.spec (GF := GF) (hG := hG))
    (wp_raftLog_findConflictByTerm : raftLog.findConflictByTerm.spec (GF := GF) (hG := hG))
    (wp_raft_send : raft.send.spec (GF := GF) (hG := hG))
    (wp_GetCommit : raftpb.Message.GetCommit.spec (GF := GF) (hG := hG))
    (wp_GetIndex : raftpb.Message.GetIndex.spec (GF := GF) (hG := hG))
    (wp_GetLogTerm : raftpb.Message.GetLogTerm.spec (GF := GF) (hG := hG))
    (wp_GetFrom : raftpb.Message.GetFrom.spec (GF := GF) (hG := hG))
    (wp_MessageType_Enum : raftpb.MessageType.Enum.spec (GF := GF) (hG := hG)) :
    raft.handleAppendEntries.spec (GF := GF) (hG := hG) := by
  intro c r id s ml m ents sn ctx rs G G' Hwf Hnw Hconf Hfid Htyapp Hnl Htz
  wp_start as Hpre
  iNamed Hpre
  unfold msgInC
  icases Hm with ⟨%cm, Hm, %Hcm⟩
  obtain ⟨Hcmod, Hcs, Hcsz⟩ := Hcm
  simp only [needsCap_of_eq Htyapp]
  wp_auto
  wp_apply wp_logSliceFromMsgApp ml true cm Hcs $$ [$Hm] as %es %els ⟨#Hes, #Hents, Hcap, Hmback⟩
  ihave Hm := Hmback $$ Hes
  ihave Hm := msgPtsCC_msgPtsC ml _ _ _ cm Hcs $$ Hm
  -- (out_size C3) the received entries, at their contents, with their sizes under the flag
  ihave #HesZ : entsROz s.gh.sn.sz es ents $$ [Hes Hents]
  · have Hm' : cm.f.entries.map EntryC.model = ents := by
      have := congrArg MsgSt.ents Hcmod; simpa [MsgC.model] using this
    rw [← Hm']
    iapply entsPtsC_entsPtsZ
    unfold entsPtsC
    iexists els
    iframe Hes Hents
    ipureintro
    intro hs e he
    exact (Hcsz hs (by rw [Htyapp]; simp [MsgApp, MsgSnap])).2.2.1 e he
  have hmsg : cm.f.msgM = m := by
    have := congrArg MsgSt.msg Hcmod; simpa [MsgC.model] using this
  have hT : cm.f.term.getD (zero_val w64) = m.Term' := by rw [← hmsg]; rfl
  have hLT : cm.f.logTerm.getD (zero_val w64) = m.LogTerm' := by rw [← hmsg]; rfl
  have hI : cm.f.index.getD (zero_val w64) = m.Index' := by rw [← hmsg]; rfl
  rw [Hcmod]
  simp only [MsgC.model, MsgFC.msgM, hT, hLT, hI]
  try simp only
  -- the stale test reads `r.raftLog.committed`
  wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
  icases ownRaftPhysC_log_same c r id s $$ Hphys with ⟨Hlog, Hlogback⟩
  icases ownRaftLog_struct _ _ $$ Hlog with ⟨%lv, Hl, %Hlv, Hlb⟩
  wp_auto
  ihave Hlog := Hlb $$ Hl
  ihave Hphys := Hlogback $$ Hlog
  obtain ⟨Hcm, -⟩ := Hlv
  rw [Hcm]
  wp_if_destruct
  · -- stale: acknowledge `committed`
    reply_head
    wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
    icases ownRaftPhysC_log_same c r id s $$ Hphys with ⟨Hlog, Hlogback⟩
    icases ownRaftLog_struct _ _ $$ Hlog with ⟨%lv2, Hl, %Hlv2, Hlb⟩
    wp_auto
    ihave Hlog := Hlb $$ Hl
    ihave Hphys := Hlogback $$ Hlog
    imod cellRO_alloc $$ «$v2» with #cIx
    imod msgOwnZ_lit0 s.gh.sn.sz «$a0_ptr» _ ⟨W32 4, m.From', 0, 0, 0, lv2.committed', 0, 0, false, 0⟩ ⊤
      $$ [«$a0»] with Hr
    · iframe «$a0» cTy cFr cIx
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      msg_nulls
    obtain ⟨Hcm2, -⟩ := Hlv2
    rw [Hcm2]
    wp_apply wp_send_appResp wp_raft_send (Hdst := Hfid) (Htz := (by first | exact Htz | simpa using Htz | simp_all)) (tr := s.gh.tr) (Htr := by rfl)
      (P := HandleAppResult id s m ents) $$ [$Hphys $Hr $HG $Hgate] as ⟨Hphys, HG'⟩
    · ipureintro
      exact .inl ⟨Hif, rfl⟩
    iapply HΦ
    iframe Hphys
    isplitr
    · ipureintro
      exact .inl ⟨Hif, rfl⟩
    iidx HG'
  · -- `maybeAppend`
    wp_apply wp_GetCommit.1 $$ [$Hm] as Hm
    wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
    icases ownRaftPhysC_log_at c r id s $$ Hphys with ⟨Hlog, %Hgh0, Hlogback⟩
    -- (D19i part 1) `m.Index` at or above `committed`, so above the floor
    icases ownRaftLog_fl _ _ $$ Hlog with ⟨%Hflb, Hlog⟩
    wp_apply wp_raftLog_maybeAppend _ s.logst
        (logSlice.mk m.Term' (entryID.mk m.LogTerm' m.Index') es) ents m.Commit'
        Hwf Hnw (fun Hm => Hconf (by omega) Hm) (by simp only; omega) $$ [$Hlog $Hcap]
      as %lastnewi %ok %ls' ⟨Hlog, %Hma, %Hmagh⟩
    · -- (out_size C3) the received entries' sizes (`msgInC`)
      simp only [named]
      rw [show s.logst.sn = s.gh.sn from Hgh0.1.2.2]
      iexact HesZ
    -- (D21 M3) the boundary, the pending snapshot and the storage kept
    have Hkeep : ls'.prev = s.logst.prev ∧ ls'.snap = s.logst.snap ∧
        ls'.storage = s.logst.storage ∧ uint.Z s.logst.committed ≤ uint.Z ls'.committed := by
      split at Hma
      · obtain ⟨-, -, rfl⟩ := Hma; exact ⟨rfl, rfl, rfl, Int.le_refl _⟩
      · obtain ⟨-, -, hp, -, -, hcm, -, hsn, -, -, hst, -⟩ := Hma
        exact ⟨hp, hsn, hst, by rw [hcm]; exact plogCommitTo_ge _ _⟩
    ihave Hphys := Hlogback $$ %ls' Hlog
      %(⟨⟨fun h => (Hgh0.1.1 h).elim (fun h1 => .inl (Hmagh.2.1 h1)) (fun h1 => .inr (Hmagh.1 ▸ h1)),
          Hgh0.1.2.1.keep Hmagh.2.2.1 Hmagh.1 Hkeep.2.2.2,
          Hmagh.2.2.1.2.2.2.2.2.2.2.1.trans Hgh0.1.2.2⟩,
         fun _ => Hkeep, Hkeep.2.2.1, by rw [Hmagh.2.2.1.2.2.2.1]; exact List.Subset.refl _⟩)
      %(fun h => absurd h Hnl)
      %(fun h => absurd h Hnl)
    cases Hpm : plogMaybeAppend s.logst.prev (s.logst.sents ++ s.logst.uents)
        (entryID.mk m.LogTerm' m.Index') ents with
    | some res =>
      -- accepted
      obtain ⟨lni, es'⟩ := res
      rw [Hpm] at Hma
      obtain ⟨rfl, rfl, Hprev, Hes', Happ, Hcm', Ha', Hsn', Hu', Hst', Hsg', Hfl'⟩ := Hma
      wp_auto
      reply_head
      imod cellRO_alloc $$ «$v2» with #cIx
      imod msgOwnZ_lit0 s.gh.sn.sz «$a0_ptr» _ ⟨W32 4, m.From', 0, 0, 0, lastnewi, 0, 0, false, 0⟩ ⊤
        $$ [«$a0»] with Hr
      · iframe «$a0» cTy cFr cIx
        isplitr
        · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        msg_nulls
      wp_apply wp_send_appResp wp_raft_send (Hdst := Hfid) (Htz := (by first | exact Htz | simpa using Htz | simp_all)) (tr := s.gh.tr) (Htr := by rfl)
        (P := HandleAppResult id s m ents) $$ [$Hphys $Hr $HG $Hgate] as ⟨Hphys, HG'⟩
      · ipureintro
        exact .inr (.inl ⟨by omega, _, es', ls', Hpm, Hprev, Hes', Happ, Hcm',
          ⟨Ha', Hsn', Hu', Hprev, Hst', Hsg', Hfl'⟩, ⟨Hmagh.2.2.2.1, Hmagh.2.2.2.2 rfl⟩, rfl⟩)
      iapply HΦ
      iframe Hphys
      isplitr
      · ipureintro
        exact .inr (.inl ⟨by omega, _, es', ls', Hpm, Hprev, Hes', Happ, Hcm',
          ⟨Ha', Hsn', Hu', Hprev, Hst', Hsg', Hfl'⟩, ⟨Hmagh.2.2.2.1, Hmagh.2.2.2.2 rfl⟩, rfl⟩)
      iidx HG'
    | none =>
      -- rejected: `a.prev` does not match
      rw [Hpm] at Hma
      obtain ⟨rfl, rfl, rfl⟩ := Hma
      ihave Hphys : ownRaftPhysCV c c.voters r id s $$ [Hphys]
      · iapply ownRaftPhysC_eq c r id _ _ ?_ $$ Hphys
        cases s; rfl
      have Hnm : ¬ PlogMatches s.logst.prev (s.logst.sents ++ s.logst.uents)
          (entryID.mk m.LogTerm' m.Index') := by
        intro Hc
        unfold plogMaybeAppend at Hpm
        rw [ite_eq_left Hc] at Hpm
        cases Hpm
      wp_auto
      wp_apply raft.wp_load_idC $$ Hphys as Hphys
      wp_apply wp_GetIndex.1 $$ [$Hm] as Hm
      wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
      icases ownRaftPhysC_log_same c r id s $$ Hphys with ⟨Hlog, Hlogback⟩
      wp_apply wp_raftLog_term $$ [$Hlog] as %t %err ⟨Hlog, -, -, -, #Herr, -⟩
      · iapply storPast_zero
      ihave Hphys := Hlogback $$ Hlog
      wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
      wp_apply wp_raftLog_zeroTermOnOutOfBounds $$ [$Herr] as %t' -
      wp_apply wp_GetIndex.1 $$ [$Hm] as Hm
      wp_apply wp_GetLogTerm.1 $$ [$Hm] as Hm
      wp_apply wp_GetIndex.1 $$ [$Hm] as Hm
      wp_apply wp_GetFrom.1 $$ [$Hm] as Hm
      wp_raft_logC
      -- `hintIndex := min(m.Index, lastIndex())`
      wp_apply wp_GetIndex.1 $$ [$Hm] as Hm
      wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
      icases ownRaftPhysC_log_same c r id s $$ Hphys with ⟨Hlog, Hlogback⟩
      wp_apply wp_raftLog_lastIndex $$ [$Hlog] as %li ⟨Hlog, %Hli⟩
      ihave Hphys := Hlogback $$ Hlog
      wp_apply wp_min2_uint64
      wp_apply wp_GetLogTerm.1 $$ [$Hm] as Hm
      wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
      icases ownRaftPhysC_log_same c r id s $$ Hphys with ⟨Hlog, Hlogback⟩
      wp_apply wp_raftLog_findConflictByTerm $$ [$Hlog] as %hint %hintterm ⟨Hlog, %Hfc⟩
      ihave Hphys := Hlogback $$ Hlog
      try wp_auto
      reply_head
      wp_apply wp_GetIndex.1 $$ [$Hm] as Hm
      imod cellRO_alloc $$ «$v2» with #cIx
      imod cellRO_alloc $$ «$v3» with #cRj
      imod cellRO_alloc $$ «$v4» with #cRh
      imod cellRO_alloc $$ «$v5» with #cLt
      imod msgOwnZ_lit0 s.gh.sn.sz «$a0_ptr» _ ⟨W32 4, m.From', 0, 0, hintterm, m.Index', 0, 0, true, hint⟩ ⊤
        $$ [«$a0»] with Hr
      · iframe «$a0» cTy cFr cIx cRj cRh cLt
        isplitr
        · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        msg_nulls
      -- (2026-10-19, D21 M3) the hint: `findConflictByTerm(min(m.Index, lastIndex()), m.LogTerm)`
      have Hrh : RejHintOk s.logst.prev (s.logst.sents ++ s.logst.uents) m.Index' m.LogTerm' hint := by
        have Hmin := w64Min_spec m.Index' li
        refine ⟨by have := Hfc.1; omega, fun h1 h2 hC => Hfc.2.2 ?_ hC⟩
        unfold plogLastIndexZ at h2
        simp only [List.length_append] at h2
        push_cast at h2
        omega
      wp_apply wp_send_appResp wp_raft_send (Hdst := Hfid) (Htz := (by first | exact Htz | simpa using Htz | simp_all)) (tr := s.gh.tr) (Htr := by rfl)
        (P := HandleAppResult id s m ents) $$ [$Hphys $Hr $HG $Hgate] as ⟨Hphys, HG'⟩
      · ipureintro
        exact .inr (.inr ⟨by omega, Hnm, hint, hintterm, Hrh, Hfc.2.1, rfl⟩)
      iapply HΦ
      iframe Hphys
      isplitr
      · ipureintro
        exact .inr (.inr ⟨by omega, Hnm, hint, hintterm, Hrh, Hfc.2.1, rfl⟩)
      iidx HG'

end proof

end EtcdGrove
end Perennial
