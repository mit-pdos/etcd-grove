/- I-R. W73. Link the singleton entry WP into the first broadcast after a leader appends its election entry.
The standard WPs erase the progress updates. Use the singleton read at reset
to rule out the empty and snapshot paths, then expose the ProgressTracker.Visit
post at every other peer. This module is independent of the ordinary send path. -/
module

public import Spec.go_etcd_io.raft.v3.raft__maybeSendAppend
public import Spec.go_etcd_io.raft.v3.tracker.Progress__IsPaused
public import Spec.go_etcd_io.raft.v3.tracker.Progress__SentEntries
public import Spec.go_etcd_io.raft.v3.tracker.Progress__SentCommit
public import Spec.go_etcd_io.raft.v3.raftLog__term
public import Spec.go_etcd_io.raft.v3.raftLog__entries
public import Spec.go_etcd_io.raft.v3.raft__send
public import Spec.go_etcd_io.raft.v3.payloadsSize
public import Spec.go_etcd_io.raft.v3.raftpb.MessageType__Enum
public import Proof.go_etcd_io.raft.v3.LemmasSendR
public import Proof.go_etcd_io.raft.v3.TracedSend
public import Proof.go_etcd_io.raft.v3.FounderVisit
public import Proof.go_etcd_io.raft.v3.FounderEntries
public import Spec.go_etcd_io.raft.v3.raft__bcastAppend
public import Spec.go_etcd_io.raft.v3.tracker.ProgressTracker__Visit
public import Spec.go_etcd_io.raft.v3.raft__sendAppend

@[expose] public section
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

/-! (out_size C3) The `MsgApp`'s framed sum (the Scope's §2.3, row `MsgApp`): its entries are cut at
`maxMsgSize ≤ entsCutMax` (`raftLog.entries`), so one entry, or protobuf sizes summing to at most
`2^20`; a log entry has an index past `0`, so its protobuf size is at least `2`, so there are at most
`2^19` of them. -/
section msgapp_sum
variable [GooseExts]

private theorem entrySize_ge2 (c : EntryC) (h : c.model.Index' ≠ W64 0) : 2 ≤ entrySize c := by
  unfold entrySize
  cases hi : c.index with
  | none => exact absurd (by simp only [EntryC.model, hi, Option.getD_none]; rfl) h
  | some v =>
    simp only [Option.map_some, optVarintSize]
    have := varintSize_pos ((uint.Z v).toNat)
    omega

private theorem sum_add64 (cs : List EntryC) :
    (cs.map (fun e => entBytes e + 64)).sum = (cs.map entBytes).sum + 64 * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

private theorem len_le_sum (cs : List EntryC) (h : ∀ c ∈ cs, 2 ≤ entrySize c) :
    2 * cs.length ≤ (cs.map entrySize).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h c (by simp)
    have h2 := ih (fun c' hc' => h c' (by simp [hc']))
    omega

private theorem msgApp_sum (m : w64) (cs : List EntryC) (hok : ∀ c ∈ cs, entSizeOk c)
    (hix : ∀ c ∈ cs, c.model.Index' ≠ W64 0) (hc : entsCut m cs) (hm : uint.nat m ≤ entsCutMax) :
    (cs.map (fun e => entBytes e + 64)).sum ≤ 2 ^ 36 := by
  rcases hc with h | h
  · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 h
    have := hok c (by simp)
    unfold entSizeOk entBytesMax at this
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · rw [sum_add64]
    have h2 := sum_map_le_sum_map cs entBytes entrySize (fun x _ => entBytes_le_entrySize x)
    have h3 := len_le_sum cs (fun c hc => entrySize_ge2 c (hix c hc))
    unfold entsCutMax at hm
    omega

end msgapp_sum

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- I-R. The first broadcast advances its visited set even on a paused peer. -/
abbrev raft.maybeSendAppend.spec_reset : Prop :=
  ∀ {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (s : NState) (to : w64) (sendIfEmpty : Bool) (G : List Msg → IProp GF),
  to ≠ id →
  to ∈ domSet s.progress →
  s.role = .leader →
  s.stepfn = stepFuncOf .leader →
  s.term ≠ W64 0 →
  IdxFreeN nc s.gh.tr G →
  ∀ (ls : LogState) (e : EntryM) (D : GSet w64),
  s.logst = logAppend ls [e] →
  uint.Z ls.fl ≤ uint.Z (logLast ls) →
  LogNoWrap ls →
  Founder.firstVisit id (logLast ls) D s.prvals →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
      "Hphys" ∷ ownRaftPhysCV c c.voters r id s ∗
      "Hgate" ∷ (∀ (mm : Msg) (o : List Msg), ⌜AppOk id (toPState s) mm ∧ mm.commit = (toPState s).commit ∧
          mm.dst = to ∧ uint.Z ((prvalsMatch s.prvals !! to).getD (W64 0)) ≤ uint.Z mm.index ∧ mm.rejecthint = W64 0⌝ -∗ G o -∗
        HookGateOpt s.gh.tr r (sendOutGate id s c MsgApp [mm]) (G (o ++ [mm]))) ∗
      "HG" ∷ G s.outbox ∗
      "#Hnosnap" ∷ NoSnapG nc s.gh.tr s.logst }}
    (App (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"maybeSendAppend"))
      (Val #to)) (Val #sendIfEmpty))
  {{ (b : Bool) (ms : List Msg) (pvs : GMap w64 Progress), RET #b;
      ownRaftPhysCV c c.voters r id { sendMsgs s ms with prvals := pvs } ∗
      ⌜ReplSends id s ms⌝ ∗
      ⌜prvalsMatch pvs = prvalsMatch s.prvals⌝ ∗
      ⌜Founder.firstVisit id (logLast ls) ({[to]} ∪ D) pvs⌝ ∗
      G ({ sendMsgs s ms with prvals := pvs } : NState).outbox }}

private theorem entries_after_reset
    (wp_last : raftLog.lastIndex.spec (GF := GF) (hG := hG))
    (wp_slice : raftLog.slice.spec (GF := GF) (hG := hG))
    (l : Loc) (ls : LogState) (id v : w64) (p : Progress) (e : EntryM) (maxSize : w64)
    (k : Int) (hr : ResetPr id (logLast ls) v p)
    (hf : uint.Z ls.fl ≤ uint.Z (logLast ls)) (hw : LogNoWrap ls) (post : LogState) (heq : post = logAppend ls [e]) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ "Hlog" ∷ ownRaftLog l post ∗
        "#Hk" ∷ storPast post.storage k }}
      (App (App (Val (l @!! go.GoType.PointerType raftLog.ty @!! go!"entries")) (Val #p.next))
        (Val #maxSize))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        ownRaftLog l post ∗ ⌜err = interface.nil⌝ ∗ entsCutRO post.sn.sz maxSize sl [e] ∗
        ⌜post.snap = none → k < uint.Z p.next⌝ }} := by
  subst post
  exact raftLog.entries.wp_proof_reset wp_last wp_slice l ls id v p e maxSize k hr hf hw

set_option hygiene false in
/-- One arm's fetch of `ents := r.raftLog.entries(pr.Next, r.maxMsgSize)`, after giving
`pr` back. -/
local macro "msa_fetch" : tactic => `(tactic| (
  try rw [Hnx]
  ihave Hphys := Hpback $$ [Hpv Hinfl]
  · iapply ownProgress_intro $$ Hpv Hinfl
    ipureintro; exact Habs
  -- (2026-12-01, #66 T2 phase 4b: F3) the peer's floor `cf` (`prAkW`): `entries(Next)` succeeds only
  -- past it (no snapshot pending), so the entries are of the term unless the peer is recorded
  icases ownRaftPhysC_hld c r id s $$ Hphys with ⟨%Hhl, Hphys⟩
  icases ownRaftPhysC_f2 c r id s $$ Hphys with ⟨#Hf2, Hphys⟩
  ihave #Hv := prAkW_lookup s to p ⟨Hlead, Hsf, Hpvs, by rw [Hhl Hlead Hsf]; exact Hto⟩ $$ Hf2
  iunfold prAkV at Hv
  icases Hv with ⟨%cf, #Hcf, %Hpk⟩
  wp_apply raft.wp_load_maxMsgSizeC $$ Hphys as %mms ⟨%Hmms, Hphys⟩
  wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
  icases ownRaftPhysC_log_same c r id s $$ Hphys with ⟨Hlog, Hlogback⟩
  wp_apply entries_after_reset wp_last wp_slice _ ls id to p e _ cf hr hf hw s.logst hlog $$ [Hlog]
    as %sl_e %err_e ⟨Hlog, %Herr_e, #HentsC0, %Hkf⟩
  · iframe
    iexact Hcf
  icases ownRaftLog_fl _ _ $$ Hlog with ⟨%Hflc, Hlog⟩
  ihave Hphys := Hlogback $$ Hlog
  let es_e := [e]
  have Hin : ∀ x ∈ es_e, x ∈ s.logst.sents ++ s.logst.uents := by
    rw [hlog]
    simp [es_e, logAppend]
  have Hpre : es_e <+: plogFrom s.logst.prev (s.logst.sents ++ s.logst.uents) p.next := by
    rw [hlog, Founder.reset_suffix hw hr e]
    exact List.prefix_refl _
  subst Herr_e
  try wp_auto
  -- (out_size C3) the entries at their contents, at the node's flag (`LogGhOk`: the log's storage
  -- names are the ghost's), and the `MsgApp`'s framed sum from the cut
  icases ownRaftPhysC_gh c r id s $$ Hphys with ⟨%Hgh, Hphys⟩
  iunfold entsCutRO at HentsC0
  icases HentsC0 with ⟨%csE, #HentsC, %HcsE0⟩
  ihave #HentsC : entsPtsC (GF := GF) s.gh.sn.sz sl_e DFrac.discard csE $$ [HentsC]
  · rw [← Hgh.1.2.2]; iexact HentsC
  ihave %HszE := entsPtsC_sized _ _ _ $$ HentsC
  have HcsE : csE.map EntryC.model = es_e ∧
      (s.gh.sn.sz = true → (csE.map (fun e => entBytes e + 64)).sum ≤ 2 ^ 36) := by
    refine ⟨HcsE0.1, fun hs => msgApp_sum mms csE (HszE hs) (fun c hc => ?_)
      (HcsE0.2 (by rw [Hgh.1.2.2]; exact hs) (Hmms hs)) (Hmms hs)⟩
    have he := Hin _ (HcsE0.1 ▸ List.mem_map_of_mem hc)
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
    have := Hlwf k _ hk
    intro h0; rw [h0] at this; word
  ihave #Hents := entsPtsC_entsPts _ _ _ _ _ HcsE.1 $$ HentsC
  -- (F3) the entries of the term, or the peer recorded: `Next` is past the floor
  have Hf3 : (∀ e ∈ es_e, e.Term' = s.term) ∨ (s.gh.ak !! (to, s.term)).isSome := by
    rcases Hpk with h | h
    · exact .inr h
    · left
      refine TermFromL.prefix_terms Hlwf (h.termFrom ?_) Hpre
      unfold cutFloor
      split
      · omega
      · rename_i hs
        have := Hkf (Option.not_isSome_iff_eq_none.1 hs)
        omega))

/-- The leader's progress bound after `SentEntries` (2026-10-16, stage R8a, D11): the entries sent
are a prefix of the log from `Next` on (`Hpre`), so `Next + |ents| ≤ lastIndex + 1`
(`plogFrom_prefix_bound`). -/
private theorem sentEntries_ok (s : NState) (p : Progress) (sl_e : GoSlice) (es_e : List EntryM)
    (psz : w64) (Hok : s.role = .leader → PrOkN s.gh.ns s.logst p) (Hnw : LogNoWrap s.logst)
    (Hlen : es_e.length = sint.nat sl_e.len ∧ 0 ≤ sint.Z sl_e.len)
    (Hlo : uint.Z s.logst.prev.index' + 1 ≤ uint.Z p.next)
    (Hpre : es_e <+: plogFrom (toPState s).base (toPState s).log p.next) :
    s.role = .leader → PrOkN s.gh.ns s.logst (progressSentEntries p sl_e.len psz) := by
  intro Hl
  have Hp := Hok Hl
  have Hlz := Hnw.logLast_Z
  have Hn2 := Hp.1.2.1
  have Hb := plogFrom_prefix_bound s.logst.prev (s.logst.sents ++ s.logst.uents) es_e p.next Hpre
    Hlo (by unfold plogLastIndexZ; rw [List.length_append]; push_cast; omega)
  unfold plogLastIndexZ at Hb
  rw [List.length_append] at Hb
  have He : (es_e.length : Int) = sint.Z sl_e.len := by
    rw [Hlen.1]; word
  push_cast at Hb
  refine Hp.sentEntries Hnw Hlen.2 ?_
  omega

/-- (2026-11-30, T2 stage 2: F2) `SentEntries` keeps `PrAk` (as `sentEntries_ok` the bound). -/
private theorem sentEntries_ak (cf : Int) (s : NState) (id to : w64) (p : Progress) (sl_e : GoSlice)
    (es_e : List EntryM) (psz : w64) (Hok : s.role = .leader → PrOkN s.gh.ns s.logst p)
    (Hak : s.role = .leader → s.stepfn = stepFuncOf .leader → to ≠ id → PrAk cf s to p)
    (Hnw : LogNoWrap s.logst)
    (Hlen : es_e.length = sint.nat sl_e.len ∧ 0 ≤ sint.Z sl_e.len)
    (Hlo : uint.Z s.logst.prev.index' + 1 ≤ uint.Z p.next)
    (Hpre : es_e <+: plogFrom (toPState s).base (toPState s).log p.next) :
    s.role = .leader → s.stepfn = stepFuncOf .leader → to ≠ id →
      PrAk cf s to (progressSentEntries p sl_e.len psz) := by
  intro Hl Hf Hne
  have Hp := Hok Hl
  have Hlz := Hnw.logLast_Z
  have Hn2 := Hp.1.2.1
  have Hb := plogFrom_prefix_bound s.logst.prev (s.logst.sents ++ s.logst.uents) es_e p.next Hpre
    Hlo (by unfold plogLastIndexZ; rw [List.length_append]; push_cast; omega)
  unfold plogLastIndexZ at Hb
  rw [List.length_append] at Hb
  have He : (es_e.length : Int) = sint.Z sl_e.len := by
    rw [Hlen.1]; word
  push_cast at Hb
  refine (Hak Hl Hf Hne).sentEntries Hnw Hlen.2 ?_
  omega

set_option hygiene false in
/-- The message goes out: `r.send(MsgApp)`, `pr.SentEntries`, `pr.SentCommit`,
`return true`. -/
local macro "msa_send" : tactic => `(tactic| (
  -- the literal reads `r.raftLog.committed` through the log's record
  try rw [show raftpb.MsgApp = #((W32 3 : raftpb.MessageType)) from rfl]
  wp_apply wp_MessageType_Enum (W32 3)
  iintro %pty Hpty
  imod cellRO_alloc $$ Hpty with #cTy
  imod cellRO_alloc $$ «$v0» with #cTo
  wp_auto
  imod cellRO_alloc $$ «$v2» with #cIx
  imod cellRO_alloc $$ «$v3» with #cLt
  wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
  icases ownRaftPhysC_log_same c r id s $$ Hphys with ⟨Hlog, Hlogback⟩
  icases ownRaftLog_struct _ _ $$ Hlog with ⟨%lvc, Hl, %Hlvc, Hlb⟩
  wp_auto
  ihave Hlog := Hlb $$ Hl
  ihave Hphys := Hlogback $$ Hlog
  imod cellRO_alloc $$ «$v5» with #cCo
  ihave Hents2 : entsPtsC (GF := GF) s.gh.sn.sz sl_e DFrac.discard csE $$ HentsC
  iunfold entsPtsC at Hents2
  icases Hents2 with ⟨%els, #Hsl, #Hbig, -⟩
  ihave Hnilb : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod ownSlice_persist $$ Hnilb with #Hnilb
  ihave Hnilr : (slice.nil ↦* ([] : List Loc) : IProp GF) $$ []
  · iapply ownSlice_nil
  -- (out_size C3) at the entries' contents, of bounded size (`HcsE`: the cut's framed sum)
  imod msgOwnZ_of_structC s.gh.sn.sz «$a0_ptr»
    { state' := zeroValDef, Type' := pty, To' := «$v0_ptr», From' := null, Term' := null,
      LogTerm' := «$v3_ptr», Index' := «$v2_ptr», Entries' := sl_e, Commit' := «$v5_ptr»,
      Vote' := null, Snapshot' := null, Reject' := null, RejectHint' := null,
      Context' := slice.nil, Responses' := slice.nil, unknownFields' := slice.nil, sizeCache' := 0 }
    els csE ⟨W32 3, to, 0, 0, pterm, p.next - W64 1, lvc.committed', 0, false, 0⟩ [] ⊤ rfl rfl
    (fun hs _ => ⟨by simp, fun e he => HszE hs e he, HcsE.2 hs⟩) $$ [«$a0» Hnilr] with Hm
  · iframe «$a0» cTy cTo cIx cLt cCo Hsl Hbig Hnilb Hnilr
    msg_nulls
  ihave Hm : msgOwnZ (GF := GF) s.gh.sn.sz «$a0_ptr» (DFrac.own 1)
      ⟨⟨W32 3, to, 0, 0, pterm, p.next - W64 1, lvc.committed', 0, false, 0⟩, es_e, none, [], []⟩
    $$ [Hm]
  · rw [← HcsE.1]; iexact Hm
  -- (Q8 stage 1, slice 6) what is known of the message, for the caller's gate
  have Happ : AppOk id (toPState s)
      (Msg.mk .app id to s.term false (p.next - W64 1) pterm lvc.committed' (W64 0) es_e) := by
    have Hn1 : p.next - W64 1 + W64 1 = p.next := by word
    refine ⟨rfl, rfl, rfl, Hto, Hterm_at, ?_, Hpkgin, by rw [Hn1]; exact Hpkgpre, ?_⟩
    · show uint.Z lvc.committed' ≤ uint.Z s.logst.committed
      rw [Hlvc.1]; exact Int.le_refl _
    · refine app_payload_from_log s.logst.prev (s.logst.sents ++ s.logst.uents) pterm
        (p.next - W64 1) es_e Hlwf (by simp only [List.length_append]; push_cast; omega)
        ⟨Herr1.1, by unfold plogLastIndexZ; simp only [List.length_append]; push_cast; omega⟩
        (by rw [Hn1]; exact Hpkgpre)
  -- (slice 17) and the peer's `Match` is at most the index it is sent from (`PrOk`'s `Match < Next`
  -- outside `StateSnapshot`)
  have Hmatch : uint.Z ((prvalsMatch s.prvals !! to).getD (W64 0)) ≤ uint.Z (p.next - W64 1) := by
    simp only [prvalsMatch, GMap.fmap_eq, GMap.lookup_fmap, Hpvs, Option.map_some, Option.getD_some]
    exact Hpok0.1.match_le_prev Hnosnap
  ihave Hg := Hgate $$
    %(Msg.mk .app id to s.term false (p.next - W64 1) pterm lvc.committed' (W64 0) es_e) %s.outbox
    %(⟨Happ, Hlvc.1, rfl, Hmatch, rfl⟩ : AppOk id (toPState s)
        (Msg.mk .app id to s.term false (p.next - W64 1) pterm lvc.committed' (W64 0) es_e) ∧ _ ∧ _ ∧ _ ∧ _) HG
  wp_apply wp_raft_send c r id s «$a0_ptr»
      ⟨W32 3, to, 0, 0, pterm, p.next - W64 1, lvc.committed', 0, false, 0⟩ es_e none [] []
      [Msg.mk .app id to s.term false (p.next - W64 1) pterm lvc.committed' (W64 0) es_e]
      (G (s.outbox ++ [Msg.mk .app id to s.term false (p.next - W64 1) pterm lvc.committed' (W64 0) es_e]))
      (Or.inl rfl) (Or.inr (Or.inl ⟨.app, Or.inl rfl, rfl, rfl, Hto, Htz, fun _ => Hf3, rfl⟩))
      (fun h => absurd h (by simp [MsgSnap])) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      rfl (fun _ => mtypeOf_send_eq (u := W32 3) rfl) $$ [Hphys Hm Hg] as ⟨Hphys, HG⟩
  · iframe Hphys Hm
    isplitr
    · iapply tsSrc_ne; exact (fun h => absurd h (by simp [MsgSnap]))
    iexact Hg
  wp_apply wp_payloadsSize sl_e es_e DFrac.discard $$ [] as %psz ⟨-, -⟩
  · iframe # ∗
  -- `pr.SentEntries(...)`: `send` changed only the outbox, so `pr` is still at `p`
  icases ownRaftPhysC_pr_upd c r id _ to pr p $$ Hphys %Hlk %Hpvs with ⟨%Hok, %cf, %Hak, %Hnw, Hpa, Hpback⟩
  have Hwin2 : p.state = .replicate → 0 < sint.Z sl_e.len → inflightsFull p.infl = false :=
    fun H1 => absurd H1 Hnrep
  wp_apply wp_Progress_SentEntries pr p _ _ Hnosnap Hwin2 $$ [Hpa] as Hpa
  · iframe
  ihave Hphys := Hpback $$ %_ Hpa %(progressSentEntries_learner _ _ _)
    %(sentEntries_ok s p sl_e es_e psz Hok Hnw Hlen Hlo Hpkgpre)
    %(sentEntries_ak cf s id to p sl_e es_e psz Hok Hak Hnw Hlen Hlo Hpkgpre)
  -- `pr.SentCommit(r.raftLog.committed)`: the argument first, then `pr` once more, at
  -- the value `SentEntries` left
  wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
  icases ownRaftPhysC_log_same c r id _ $$ Hphys with ⟨Hlog, Hlogback⟩
  icases ownRaftLog_struct _ _ $$ Hlog with ⟨%lvc2, Hl, %Hlvc2, Hlb⟩
  wp_auto
  ihave Hlog := Hlb $$ Hl
  ihave Hphys := Hlogback $$ Hlog
  icases ownRaftPhysC_pr_upd c r id _ to pr (progressSentEntries p sl_e.len psz)
    $$ Hphys %Hlk %(GMap.lookup_insert_eq _ _ _) with ⟨%Hok2, %cf2, %Hak2, -, Hpa, Hpback⟩
  wp_apply wp_Progress_SentCommit $$ [Hpa] as Hpa
  · iframe
  ihave Hphys := Hpback $$ %_ Hpa %rfl %(fun Hl => (Hok2 Hl).sentCommit _)
    %(fun Hl Hf Hne => (Hak2 Hl Hf Hne).fields rfl rfl rfl)
  iapply HΦ $$ %true
    %([Msg.mk MsgType.app id to s.term false (p.next - W64 1) pterm lvc.committed' (W64 0)
        es_e] : List Msg)
    %(<[to := progressSentCommit (progressSentEntries p sl_e.len psz) lvc2.committed']>
        (<[to := progressSentEntries p sl_e.len psz]> s.prvals))
  isplitl [Hphys]
  · iapply ownRaftPhysC_eq c r id _ _ ?_ $$ Hphys
    rfl
  isplitr
  · ipureintro
    intro m Hm
    simp only [List.mem_singleton] at Hm
    subst Hm
    exact ⟨Or.inl Happ, fun _ => Hlvc.1, Hcfg, (fun h => nomatch h)⟩
  isplitr
  · ipureintro
    show prvalsMatch _ = _
    rw [GMap.insert_insert]
    refine prvalsMatch_insert_same _ _ p _ Hpvs ?_
    simp only [progressSentCommit, progressSentEntries]
    split <;> (try split) <;> rfl
  isplitr
  · ipureintro
    rw [GMap.insert_insert]
    simpa only [Hpaused, Bool.false_eq_true, ↓reduceIte] using
      hv.peer Hpvs Hto sl_e.len psz lvc2.committed' Hpositive
  iidx HG))

/-- I-R. At reset, both reads succeed and the append has one entry. -/
theorem raft.maybeSendAppend.wp_proof_reset
    (wp_Progress_IsPaused : tracker.Progress.IsPaused.spec (GF := GF) (hG := hG))
    (wp_Progress_SentEntries : tracker.Progress.SentEntries.spec (GF := GF) (hG := hG))
    (wp_Progress_SentCommit : tracker.Progress.SentCommit.spec (GF := GF) (hG := hG))
    (wp_raftLog_term : raftLog.term.spec (GF := GF) (hG := hG))
    (wp_last : raftLog.lastIndex.spec (GF := GF) (hG := hG))
    (wp_slice : raftLog.slice.spec (GF := GF) (hG := hG))
    (wp_raft_send : raft.send.spec (GF := GF) (hG := hG))
    (wp_payloadsSize : payloadsSize.spec (GF := GF) (hG := hG))
    (wp_MessageType_Enum : raftpb.MessageType.Enum.spec (GF := GF) (hG := hG)) :
    raft.maybeSendAppend.spec_reset (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.int32 := ⟨by unfold go.int32; trivial⟩
  intro nc c r id s to sendIfEmpty G Hto Hcfg Hlead Hsf Htz Hidx ls e D hlog hf hw hv
  -- (Q8 stage 1, slice 6) the gate's type as the message literal's
  rw [show (MsgApp : w32) = W32 3 from rfl]
  wp_start as Hpre
  iNamed Hpre
  -- `r.trk.Progress` is read through the tracker field
  icases ownRaftPhysC_tracker_same c r id s $$ Hphys with ⟨%tv, Htrkf, Htrk, Hback⟩
  icases ownTrackerC_progress_map c _ _ $$ Htrk with ⟨#Hprs, %Hdom, Htrk⟩
  icases ownTrackerC_prvals_dom c _ _ $$ Htrk with ⟨%Hpdom, Htrk⟩
  dsimp only at Hdom Hpdom
  obtain ⟨pr, Hlk⟩ : ∃ pr, s.progress !! to = some pr := by
    rw [← GMap.elem_of_dom]; exact Hcfg
  obtain ⟨p, Hpvs⟩ : ∃ p, s.prvals !! to = some p := by
    rw [← GMap.elem_of_dom, Hpdom, GMap.elem_of_dom, Hlk]; exact ⟨_, rfl⟩
  have hr := (hv to p Hpvs Hto).1
  wp_auto
  ihave Hphys := Hback $$ %tv Htrkf Htrk
  -- (D21 M3) the no-snapshot mode's facts and the peer's bound, for the two snapshot fallbacks
  icases ownRaftPhysC_ns c r id s $$ Hphys with ⟨%Hnsl, #Hnscap, Hphys⟩
  icases ownRaftPhysC_prvals_ok c r id s $$ Hphys with ⟨%Hok0, -, Hphys⟩
  have Hpok0 := Hok0.lookup Hlead Hpvs
  wp_apply wp_map_lookup1 $$ Hprs as -
  rw [Hlk]
  dsimp only [Option.getD_some]
  -- `pr.IsPaused()` and `prevIndex := pr.Next - 1`, on `pr` borrowed
  icases ownRaftPhysC_pr c r id s to pr p $$ Hphys %Hlk %Hpvs with ⟨Hpa, Hpback⟩
  wp_apply wp_Progress_IsPaused $$ [$Hpa] as Hpa
  cases Hpaused : progressIsPaused p
  case true =>
    -- paused: nothing is sent, `false`
    wp_auto
    ihave Hphys := Hpback $$ Hpa
    ihave Hphys := ownRaftPhysC_send_nil c r id s $$ Hphys
    iapply HΦ $$ %false %([] : List Msg) %s.prvals
    isplitl [Hphys]
    · iapply ownRaftPhysC_eq c r id _ _ ?_ $$ Hphys
      cases s; rfl
    ihave HG : G (({ sendMsgs s [] with prvals := s.prvals } : NState).outbox) $$ [HG]
    · iidx HG
    iframe HG
    ipureintro
    exact ⟨fun _ h => (nomatch h), rfl, hv.paused Hpvs Hto Hpaused⟩
  -- not paused, so not in `StateSnapshot` -- `SentEntries`' first premise
  have Hnosnap : p.state ≠ .snapshot := by
    intro Hc; simp [progressIsPaused, Hc] at Hpaused
  -- `pr.Next`, read off the value: the record's `next`
  iNamed Hpa
  obtain ⟨-, Hst, -, Hnx, -⟩ := (progressAbs_Some _ _ _).1 Habs
  wp_auto
  rw [Hnx]
  ihave Hphys := Hpback $$ [Hpv Hinfl]
  · iapply ownProgress_intro $$ Hpv Hinfl
    ipureintro; exact Habs
  wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
  -- `r.raftLog.term(pr.Next - 1)`
  icases ownRaftPhysC_log_same c r id s $$ Hphys with ⟨Hlog, Hlogback⟩
  icases ownRaftLog_nowrap _ _ $$ Hlog with ⟨%Hnw, Hlog⟩
  icases ownRaftLog_wf _ _ $$ Hlog with ⟨%Hlwf, Hlog⟩
  wp_apply wp_raftLog_term _ s.logst _ $$ [$Hlog] as %pterm %err ⟨Hlog, %Herr, %Hterm_at, %Hkl, -, #Hcut⟩
  icases ownRaftLog_fl _ _ $$ Hlog with ⟨%Hflc, Hlog⟩
  icases ownRaftLog_committed _ _ $$ Hlog with ⟨%Hcmc, Hlog⟩
  ihave Hphys := Hlogback $$ Hlog
  have hbounds := Founder.reset_previous_term hw hf hr e
  have hnil := Herr.2 (by rw [hlog]; exact hbounds.1) (by rw [hlog]; exact hbounds.2)
  subst err
  -- `err = nil`: the iff gives `pr.Next` a lower bound against the log
  have Herr1 := Herr.1 rfl
  -- and the term it returned is the log's at `pr.Next - 1`: `AppOk`'s `logterm` clause
  have Hterm_at := Hterm_at rfl
  have Hlo : uint.Z s.logst.prev.index' + 1 ≤ uint.Z p.next := by word
  wp_auto
  -- `pr.State`, `pr.Inflights.Full()`, `pr.Next`: borrow `pr` again
  icases ownRaftPhysC_pr c r id s to pr p $$ Hphys %Hlk %Hpvs with ⟨Hpa, Hpback⟩
  iNamed Hpa
  obtain ⟨-, Hst, -, Hnx, -⟩ := (progressAbs_Some _ _ _).1 Habs
  wp_auto
  -- the three arms of the `||`, each ending at the same state (Rocq's `msa_pkg`)
  wp_if_destruct
  · have Hrep : p.state = .replicate := prstateW64_inj _ _ (by rw [← Hst, Hif]; rfl)
    rw [hr.2.2.2] at Hrep
    cases Hrep
  · -- not in `StateReplicate`: the first disjunct is true, fetch `ents`
    have Hnrep : p.state ≠ .replicate := by
      intro Hc; apply Hif; rw [Hst, Hc]; rfl
    msa_fetch
    have Hpkgin : ∀ e ∈ es_e, e ∈ (toPState s).log := Hin
    have Hpkgpre : es_e <+: plogFrom (toPState s).base (toPState s).log p.next := Hpre
    clear Hin Hpre
    ihave %Hlen := entsPts_len _ _ _ $$ Hents
    have Hpositive : 0 < sint.Z sl_e.len := by
      have hx := Hlen.1
      simp only [es_e, List.length_cons, List.length_nil] at hx
      word
    wp_if_destruct
    · exfalso; word
    · msa_send
/-- I-R. The first broadcast's send at one peer, indexed by Visit's accumulated set. -/
abbrev raft.sendAppend.spec_reset : Prop :=
  ∀ {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (s : NState) (to : w64) (G : List Msg → IProp GF),
  to ≠ id →
  to ∈ domSet s.progress →
  s.role = .leader →
  s.stepfn = stepFuncOf .leader →
  s.term ≠ W64 0 →
  IdxFreeN nc s.gh.tr G →
  ∀ (ls : LogState) (e : EntryM) (D : GSet w64),
  s.logst = logAppend ls [e] →
  uint.Z ls.fl ≤ uint.Z (logLast ls) →
  LogNoWrap ls →
  Founder.firstVisit id (logLast ls) D s.prvals →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
      "Hphys" ∷ ownRaftPhysCV c c.voters r id s ∗
      "Hgate" ∷ (∀ (mm : Msg) (o : List Msg), ⌜AppOk id (toPState s) mm ∧ mm.commit = (toPState s).commit ∧
          mm.dst = to ∧ uint.Z ((prvalsMatch s.prvals !! to).getD (W64 0)) ≤ uint.Z mm.index ∧ mm.rejecthint = W64 0⌝ -∗ G o -∗
        HookGateOpt s.gh.tr r (sendOutGate id s c MsgApp [mm]) (G (o ++ [mm]))) ∗
      "HG" ∷ G s.outbox ∗
      "#Hnosnap" ∷ NoSnapG nc s.gh.tr s.logst }}
    (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"sendAppend")) (Val #to))
  {{ (ms : List Msg) (pvs : GMap w64 Progress), RET #();
      ownRaftPhysCV c c.voters r id { sendMsgs s ms with prvals := pvs } ∗
      ⌜ReplSends id s ms⌝ ∗
      ⌜prvalsMatch pvs = prvalsMatch s.prvals⌝ ∗
      ⌜Founder.firstVisit id (logLast ls) ({[to]} ∪ D) pvs⌝ ∗
      G ({ sendMsgs s ms with prvals := pvs } : NState).outbox }}

theorem raft.sendAppend.wp_proof_reset
    (wp_raft_maybeSendAppend : raft.maybeSendAppend.spec_reset (GF := GF) (hG := hG)) :
    raft.sendAppend.spec_reset (GF := GF) (hG := hG) := by
  intro nc c r id s to G Hto Hcfg Hlead Hsf Htz Hidx ls e D Hlog Hfl Hnw Hvi
  wp_start as Hpre
  iNamed Hpre
  wp_auto
  wp_apply wp_raft_maybeSendAppend c r id s to true G Hto Hcfg Hlead Hsf Htz Hidx ls e D Hlog Hfl Hnw Hvi
    $$ [$Hphys $Hgate $HG $Hnosnap]
    as %b %ms %pvs ⟨Hphys, %Hms, %Hmm, %Hvi2, HG⟩
  iapply HΦ
  iframe Hphys HG
  ipureintro
  exact ⟨Hms, Hmm, Hvi2⟩

/-- I-R. The actual broadcast inherits the first-probe guarantee on the final
tracker domain. Visit permits repeated ids. The self branch does not send. -/
theorem raft.bcastAppend.wp_proof_reset
    (wp_ProgressTracker_Visit : tracker.ProgressTracker.Visit.spec (GF := GF) (hG := hG))
    (wp_Progress_IsPaused : tracker.Progress.IsPaused.spec (GF := GF) (hG := hG))
    (wp_Progress_SentEntries : tracker.Progress.SentEntries.spec (GF := GF) (hG := hG))
    (wp_Progress_SentCommit : tracker.Progress.SentCommit.spec (GF := GF) (hG := hG))
    (wp_raftLog_term : raftLog.term.spec (GF := GF) (hG := hG))
    (wp_last : raftLog.lastIndex.spec (GF := GF) (hG := hG))
    (wp_slice : raftLog.slice.spec (GF := GF) (hG := hG))
    (wp_raft_send : raft.send.spec (GF := GF) (hG := hG))
    (wp_payloadsSize : payloadsSize.spec (GF := GF) (hG := hG))
    (wp_MessageType_Enum : raftpb.MessageType.Enum.spec (GF := GF) (hG := hG)) :
  ∀ {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (s : NState) (G : List Msg → IProp GF),
  ∀ (ls : LogState) (e : EntryM),
  s.logst = logAppend ls [e] →
  LogNoWrap ls →
  uint.Z ls.fl ≤ uint.Z (logLast ls) →
  (∀ i p, s.prvals !! i = some p → i ≠ id → ResetPr id (logLast ls) i p) →
  s.role = .leader →
  s.stepfn = stepFuncOf .leader →
  s.term ≠ W64 0 →
  IdxFreeN nc s.gh.tr G →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
      "Hphys" ∷ ownRaftPhysCV c c.voters r id s ∗
      "#Hgate" ∷ □ (∀ (to : w64) (mm : Msg) (o : List Msg), ⌜to ≠ id ∧ to ∈ domSet s.progress⌝ -∗
          ⌜AppOk id (toPState s) mm ∧ mm.commit = (toPState s).commit ∧ mm.dst = to ∧
            uint.Z ((prvalsMatch s.prvals !! to).getD (W64 0)) ≤ uint.Z mm.index ∧ mm.rejecthint = W64 0⌝ -∗ G o -∗
        HookGateOpt s.gh.tr r (sendOutGate id s c MsgApp [mm]) (G (o ++ [mm]))) ∗
      "HG" ∷ G s.outbox ∗
      "#Hnosnap" ∷ NoSnapG nc s.gh.tr s.logst }}
    (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"bcastAppend")) (Val #()))
  {{ (ms : List Msg) (pvs : GMap w64 Progress), RET #();
      ownRaftPhysCV c c.voters r id { sendMsgs s ms with prvals := pvs } ∗
      ⌜ReplSends id s ms⌝ ∗
      ⌜prvalsMatch pvs = prvalsMatch s.prvals⌝ ∗
      ⌜Founder.firstVisit id (logLast ls) (domSet s.progress) pvs ∧ domSet pvs = domSet s.progress ∧
        (0 < uint.Z (logLast ls) → ∀ v p, pvs !! v = some p → v ≠ id → Founder.protectedProbe p)⌝ ∗
      G ({ sendMsgs s ms with prvals := pvs } : NState).outbox }} := by
  intro nc c r id s G ls e Hlog Hnw Hfl Hreset Hlead Hsf Htz Hidx
  have wp_raft_sendAppend : raft.sendAppend.spec_reset (GF := GF) (hG := hG) :=
    raft.sendAppend.wp_proof_reset
      (raft.maybeSendAppend.wp_proof_reset wp_Progress_IsPaused wp_Progress_SentEntries
        wp_Progress_SentCommit wp_raftLog_term wp_last wp_slice wp_raft_send wp_payloadsSize wp_MessageType_Enum)
  wp_start as Hpre
  iNamed Hpre
  wp_auto
  -- (stage R8a) the leader's progress bound, carried through the `Visit`
  icases ownRaftPhysC_prvals_ok c r id s $$ Hphys with ⟨%Hok0, -, Hphys⟩
  icases ownRaftPhysC_tracker_prvals $$ Hphys with ⟨%tv, Htrkf, Htrk, #Hf2, Hrest⟩
  wp_apply wp_ProgressTracker_Visit c _ tv ⟨s.votes, s.progress, s.prvals⟩ _
      (fun D pvsx => iprop(∃ (ms : List Msg),
        "rp" ∷ r_ptr ↦ r ∗
        -- (Q8 stage 1, slice 6) the caller's resource, through each message's gate
        "HG" ∷ G (s.outbox ++ ms) ∗
        "%Hms" ∷ ⌜ReplSends id s ms⌝ ∗
        "%Hmm" ∷ ⌜prvalsMatch pvsx = prvalsMatch s.prvals⌝ ∗
        "%Hfirst" ∷ ⌜Founder.firstVisit id (logLast ls) D pvsx⌝ ∗
        "%Hok" ∷ ⌜PrvalsOk { sendMsgs s ms with prvals := pvsx }⌝ ∗
        -- (2026-12-01, T2 (A)) F2
        "#Hf2" ∷ prAkW { sendMsgs s ms with prvals := pvsx } ∗
        "Hrest" ∷ (∀ tvx pvsx', r.[raft, go!"trk"] ↦ tvx -∗
            ownTrackerC c tvx ⟨s.votes, s.progress, pvsx'⟩ -∗
            ⌜PrvalsOk { sendMsgs s ms with prvals := pvsx' }⌝ -∗
            prAkW { sendMsgs s ms with prvals := pvsx' } -∗
            ownRaftPhysCV c c.voters r id { sendMsgs s ms with prvals := pvsx' })))
    $$ [$Htrkf $Htrk r Hrest HG]
  · isplitl [r Hrest HG]
    · iexists []
      simp only [named, List.append_nil]
      iframe r HG
      isplitr
      · ipureintro; intro m Hm; simp at Hm
      isplitr
      · ipureintro; trivial
      isplitr
      · ipureintro; exact Founder.firstVisit.start Hreset
      isplitr
      · ipureintro; exact Hok0.of_fields rfl rfl rfl
      isplitr
      · iapply prAkW_congr s { sendMsgs s [] with prvals := s.prvals } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2
      iintro %tvx %pvsx Hf Ht %Hok' #Hf2x
      ihave #Hf2x := prAkW_congr (GF := GF) { sendMsgs s [] with prvals := pvsx } { s with prvals := pvsx }
        rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2x
      ihave Hphys := Hrest $$ %tvx %pvsx Hf Ht %(Hok'.of_fields rfl rfl rfl) Hf2x
      iapply ownRaftPhysC_eq c r id _ _ (by cases s; simp [sendMsgs]) $$ Hphys
    -- the closure
    imodintro
    unfold visitClosureC
    iintro %i %pr %tv0 %pvs0 %p %D
    wp_start as ⟨%Hicfg, %Hpri, %Hpvi, %HmaxI, Htrkf, Hpr, Hback, HI⟩
    iNamed HI
    ihave Htrk := Hback $$ %p Hpr %rfl
    ihave #Hf2i : prAkW (GF := GF) { sendMsgs s ms with prvals := <[i := p]> pvs0 } $$ []
    · rw [GMap.insert_id _ _ _ Hpvi]; iexact Hf2
    ihave Hphys := Hrest $$ Htrkf Htrk %(by rw [GMap.insert_id _ _ _ Hpvi]; exact Hok) Hf2i
    wp_auto
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    by_cases Hii : i = id
    · -- the leader itself: nothing is sent
      rw [decide_eq_true Hii]
      wp_auto
      icases ownRaftPhysC_tracker_prvals $$ Hphys with ⟨%tv1, Htrkf, Htrk, -, Hrest⟩
      ihave Htrk := ownTrackerC_cast c tv1 _ ⟨s.votes, s.progress, <[i := p]> pvs0⟩ ?_ $$ Htrk
      · rfl
      iapply HΦ
      iexists tv1, _
      iframe Htrkf Htrk
      iexists ms
      simp only [named]
      iframe rp HG
      isplitr
      · ipureintro; exact Hms
      isplitr
      · ipureintro; rw [GMap.insert_id _ _ _ Hpvi]; exact Hmm
      isplitr
      · ipureintro; rw [GMap.insert_id _ _ _ Hpvi, Hii]; exact Hfirst.self
      isplitr
      · ipureintro; rw [GMap.insert_id _ _ _ Hpvi]; exact Hok
      isplitr
      · iexact Hf2i
      iintro %tvx %pvsx Hf Ht %Hok' #Hf2x
      ihave Hphys := Hrest $$ %tvx %pvsx Hf [Ht] %Hok' Hf2x
      · iapply ownTrackerC_cast c tvx ⟨s.votes, s.progress, pvsx⟩ _ ?_ $$ Ht
        rfl
      iapply ownRaftPhysC_eq c r id _ _ (by cases s; rfl) $$ Hphys
    · -- a peer: `sendAppend` may add `App`s and change `Progress`es
      rw [decide_eq_false Hii]
      wp_auto
      have Hvi : Founder.firstVisit id (logLast ls) D (<[i := p]> pvs0) := by
        rw [GMap.insert_id _ _ _ Hpvi]; exact Hfirst
      wp_apply wp_raft_sendAppend _ _ _ { sendMsgs s ms with prvals := <[i := p]> pvs0 } i G Hii (by exact Hicfg) (by exact Hlead) (by exact Hsf) (by exact Htz) Hidx
        ls e D Hlog Hfl Hnw Hvi $$ [$Hphys HG] as %ms' %pvs' ⟨Hphys, %Hms', %Hmm', %Hvi', HG⟩
      · -- (Q8 stage 1, slice 6) the caller's gate for this peer's message, at `s`
        isplitr
        · iintro %mm %o %Hmm1 HG
          iapply hookGateOpt_congr s.gh.tr _ r (sendOutGate id s c MsgApp [mm]) _ _ ?hg1 ?hg2
          case hg1 => rfl
          case hg2 => rfl
          iapply Hgate $$ %i %mm %o %(And.intro Hii Hicfg) %(appGate_send_prvals id s ms _ i mm
            (by rw [GMap.insert_id _ _ _ Hpvi]; exact Hmm) Hmm1) HG
        isplitl [HG]
        · simp only [sendMsgs]; iexact HG
        iapply noSnapG_congr nc s.gh.tr _ s.logst _ ?hn1 ?hn2 $$ Hnosnap
        case hn1 => rfl
        case hn2 => rfl
      try wp_auto
      icases ownRaftPhysC_prvals_ok c r id _ $$ Hphys with ⟨%Hok', -, Hphys⟩
      icases ownRaftPhysC_tracker_prvals $$ Hphys with ⟨%tv1, Htrkf, Htrk, #Hf2', Hrest⟩
      ihave Htrk := ownTrackerC_cast c tv1 _ ⟨s.votes, s.progress, pvs'⟩ ?_ $$ Htrk
      · rfl
      iapply HΦ
      iexists tv1, _
      iframe Htrkf Htrk
      iexists ms ++ ms'
      simp only [named, ← List.append_assoc]
      iframe rp
      isplitl [HG]
      · simp only [sendMsgs]; iexact HG
      isplitr
      · ipureintro
        exact replSends_app id s ms ms' Hms ((replSends_send_prvals id s ms _ ms').1 Hms')
      isplitr
      · ipureintro; simp only at Hmm'; rw [Hmm', GMap.insert_id _ _ _ Hpvi]; exact Hmm
      isplitr
      · ipureintro; exact Hvi'
      isplitr
      · ipureintro; exact Hok'.of_fields rfl rfl rfl
      isplitr
      · iapply prAkW_congr _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $$ Hf2'
        all_goals rfl
      iintro %tvx %pvsx Hf Ht %Hok'' #Hf2x
      ihave Hrest' := Hrest $$ %tvx %pvsx Hf [Ht] %(Hok''.of_fields rfl rfl rfl)
      · iapply ownTrackerC_cast c tvx ⟨s.votes, s.progress, pvsx⟩ _ ?_ $$ Ht
        rfl
      ihave Hphys := Hrest' $$ [Hf2x]
      · iapply prAkW_congr _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $$ Hf2x
        all_goals rfl
      iapply ownRaftPhysC_eq c r id _ _ (by cases s; simp [sendMsgs, List.append_assoc]) $$ Hphys
  iintro ⟨%tvfin, %pvsfin, Htrkf, Htrk, HI⟩
  iNamed HI
  icases ownTrackerC_prvals_dom c tvfin _ $$ Htrk with ⟨%Hdom, Htrk⟩
  ihave Hphys := Hrest $$ %tvfin %pvsfin Htrkf Htrk %Hok Hf2
  wp_auto
  iapply HΦ $$ %ms %pvsfin
  iframe Hphys
  simp only [sendMsgs]
  iframe HG
  ipureintro
  exact ⟨Hms, Hmm, Hfirst, Hdom, fun hb _ _ hp hn => Hfirst.done Hdom Hnw hb hp hn⟩

end proof

end EtcdGrove
end Perennial
