/-
Lean-first (no Rocq counterpart). **`RawNode.Ready` at a traced node** (2026-11-11, trace-check Q8 stage 1
slice 28n; `notes/decisions.md`, "Q8 stage 1 (slice 28n)"). Raft-internal (not on `etc/api/raft.txt`).

`RawNode.Ready.spec` keeps its untraced premise (`γ.reTrace = none`) and its statement; its two halves'
specs are one for both modes since slice 28n (`readyWithoutAccept` logs nothing; `acceptReady` logs
the `Ready` line and hands out a token per message, `readyTok`). Here the traced triple: the same
triple at a traced cluster, with the term ceiling and the receipts' fit (the `Ready` line's numbers
within the trace's bound), and each handed-out message's token (`recvTokOf`, which the node API passes
to the message's `Step` at its receiver). The proof is `RawNode.Ready.wp_proof`'s over the same specs.
-/
module

public import Spec.go_etcd_io.raft.v3.RawNode__Ready
public import Spec.go_etcd_io.raft.v3.RawNode__readyWithoutAccept
public import Spec.go_etcd_io.raft.v3.RawNode__acceptReady
public import Proof.go_etcd_io.raft.v3.RawNodeAtLemmas
import Proof.go_etcd_io.raft.v3.Protocol.Enter

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
open RawNodeOwnAccess

section traced
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **`RawNode.Ready` at a traced node** (see the file header): `RawNode.Ready.spec`'s triple at
`γ.reTrace = some γd`, with the term ceiling below the trace's bound and the receipts' fit, and the
handed-out messages' tokens. -/
abbrev RawNode.Ready.tracedTriple : Prop :=
  ∀ (γ : RaftNames) (rn : Loc) (id : w64) (x : CrashNames) (rs : RNState) (q : Qp) (g : Nat) (γd : GName),
  rs.steps = [] →
  rs.unpersisted = [] →
  γ.reTrace = some γd →
  uint.Z rs.tc + 1 < traceNumBound →
  receiptBound GF + γ.reBoot.length ≤ traceNumBound →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
      "Hrn" ∷ ownRawNode γ rn id rs ∗
      "Hlive" ∷ genView γ id x q g ∗ "Hfree" ∷ slotFree γ id g }}
    (App (Val (rn @!! go.GoType.PointerType RawNode.ty @!! go!"Ready")) (Val #()))
  {{ (rd : Ready) (ce es : List EntryM) (ms : List QMsg)
      (sts : List ReadStateM) (h : HardStateM) (steps : List Pending) (L : Option SnapLoan)
      (ss : Option (w64 × StateType)) (W : DurMaps), RET #rd;
      "Hrn" ∷ ownRawNode γ rn id
        { rs with delivered := rs.delivered ++ ce, unpersisted := es, steps := steps,
                  outlb := 0, unst := false, phs := phsNext rs.phs h, psnap := false,
                  slent := L, dur := readyDurable rs.dur (phsNext rs.phs h) L es,
                  role := roleAfter rs.role ss, bw := W } ∗
      "Hlive" ∷ genView γ id x q g ∗
      "Henter" ∷ ((∀ (E : CoPset) (q' : Qp), ⌜↑(raftN γ) ⊆ E⌝ -∗ notCrashed -∗
        ownDurGhost γ id rs.dur ∗ genView γ id x q' g ={E}=∗
          notCrashed ∗ ownDurGhost γ id (readyDurable rs.dur (phsNext rs.phs h) L es) ∗ genView γ id x q' g ∗
          slotFree γ id g ∗ durFrags γ id W ∗ [∗list] q ∈ ms, isRaftMsg γ id q.st) ∧
        -- (2026-11-30, S0's RawNode staging) **at a crash**: the durable half moves to a write point
        -- of the batch the storage kept (`ReadyCrashPt`: the whole batch, a cut of landing point A,
        -- or a point that writes the `Ready`'s term and vote), with the arm's crash token, giving
        -- the id's slot back (the node API's `readyEnterAt_crash`/`_crashCut`/`_crashTV`)
        (∀ (E : CoPset) (q' : Qp) (D : RaftState), ⌜↑(raftN γ) ⊆ E⌝ -∗
          ⌜ReadyCrashPt rs.dur (phsNext rs.phs h) L es D⌝ -∗ crashed -∗ raftCrashTok γ id x -∗
          ownDurGhost γ id rs.dur ∗ genView γ id x q' g ={E}=∗ ownDurGhost γ id D ∗ raftIdSlot γ id)) ∗
      "#Hlead" ∷ (⌜roleAfter rs.role ss = StateLeader⌝ -∗ [∗list] q ∈ ms, isRaftMsg γ id q.st) ∗
      -- (restart S7.3, `RawNode.Ready.spec`'s) each message's `MsgSnap` facts, outright
      "#Hsnapto" ∷ ([∗list] q ∈ ms, snapToOk γ id q.st) ∗
      "#Hsrcs" ∷ readyMsgOrigins γ id rs.sn ms ∗
      "#Hss" ∷ softStateIs rd.SoftState' ss ∗
      "#Hce" ∷ entsRO rd.CommittedEntries' ce ∗
      "#Hcommitted" ∷ isCommitted γ (rs.delivered ++ ce) ∗
      -- (out_size C3, `RawNode.Ready.spec`'s) at contents, sized in a cluster bounding proposed data
      "#Hents" ∷ entsROz γ.maxData.isSome rd.Entries' es ∗
      "Hmsgs" ∷ rd.Messages' ↦* ms.map QMsg.loc ∗
      "Hmsgs_cap" ∷ ownSliceCap Loc rd.Messages' (DFrac.own 1) ∗
      "Hmsgs_own" ∷ ([∗list] q ∈ ms, msgOwnZ γ.maxData.isSome q.loc (readyDq q.st) q.st) ∗
      "Hmsgs_cred" ∷ ([∗list] q ∈ ms,
        rdCred γ (if q.st.msg.Type' = MsgReadIndex then 1 else 0)) ∗
      "%Hmsgs_term" ∷ ⌜∀ q ∈ ms, uint.Z q.st.msg.Term' ≤ uint.Z rs.tc⌝ ∗
      "Hsnapz" ∷ rdSnapOut γ rs rd ce es L ∗
      "%Hpsn" ∷ ⌜rs.psnap = false → L = none⌝ ∗
      "#Hrs" ∷ readStatesPts rd.ReadStates' sts ∗
      "#Hrs_ok" ∷ ([∗list] st ∈ sts, readStateRaw γ st) ∗
      "#Hhard" ∷ hsOptC rd.HardState' h ∗
      "#Hhsw" ∷ hsWit γ (phsNext rs.phs h) (dlvAfter rs.delivered ce L).length ∗
      "Happ" ∷ readyOut rs.storage rs.sn es L ∗
      "#Hfrz" ∷ (⌜L ≠ none⌝ ∨ ceFrozen rs.storage rs.delivered.length ce es) ∗
      "#Hdk" ∷ dlvKeysAt rs.sn rs.delivered.length
        ((dlvAfter rs.delivered ce L).drop rs.delivered.length) ∗
      -- the `Ready` line's tokens, one per handed-out message (`acceptReady`'s `readyTok`)
      "Htoks" ∷ [∗list] q ∈ ms, recvTokOf γd q.st.msg q.st.ents q.st.ctx }}

/-- See `RawNode.Ready.tracedTriple`: `RawNode.Ready.wp_proof`'s composition, `acceptReady`'s tokens
read at the traced cluster. -/
theorem RawNode.Ready.traced
    (wp_RawNode_readyWithoutAccept : RawNode.readyWithoutAccept.spec (GF := GF) (hG := hG))
    (wp_RawNode_acceptReady : RawNode.acceptReady.spec (GF := GF) (hG := hG)) :
    RawNode.Ready.tracedTriple (GF := GF) (hG := hG) := by
  intro γ rn id x rs q g γd Hsteps0 Hunp0 HtrG Htcb Hfit
  wp_start as H
  iNamed H
  wp_auto
  -- (#33 S4) the node at its protocol state, outside the scope (`ownRawNode_at`)
  icases ownRawNode_at γ rn id rs $$ Hrn with ⟨%ps, %qs, %ip, Hrn⟩
  wp_apply wp_RawNode_readyWithoutAccept γ rn id rs ps qs ip none (fun _ h => by cases h) Hsteps0 Hunp0 $$ [$Hrn]
    as %rd %ce %es %ms %sts %h %L H
  iNamed H
  icases Hrn with ⟨%s, Hrn, -, -, -⟩
  ihave #HhardO := hsOptC_hsOpt _ _ $$ Hhard
  iapply (wp_ncfupd _ _ rfl)
  unfold ncfupd
  iintro Hnc
  imod ownRawNodeReady_handout_at ⊤ γ rn id rs rd ce es ms L x q g h s CoPset.subseteq_top
    CoPset.subseteq_top $$ HhardO Hnc Hlive Hfree Hrn
    with ⟨Hnc, %W, %ss0, Hrn, Happ, #Hfrz, #Hdk, Hcr, -, -, Hlive, Hpb, #Hss0, %Hssn0, #Hmw, #Hml, #Hmss, #Hsrcs, -, -, %Hdtv, #Hlwd⟩
  imodintro
  iframe Hnc
  ihave Hsc0 := rnScopeAt_none (GF := GF) (γ := γ) (id := id) { rs with bw := W } s
  wp_apply wp_RawNode_acceptReady γ rn id { rs with bw := W } rd ce es ms h L s none (fun _ h => by cases h)
    (fun _ => ⟨Htcb, Hfit⟩) $$ [$Hrn $Hsc0 $HhardO]
    as %steps %ss %qs' %ip' H
  iNamed H
  icases Hrn with ⟨%fp0, %gc0, Hrn, -⟩
  ihave Hrn := ownRawNodeAt_ownRawNode _ _ _ _ _ _ _ none rfl $$ Hrn
  ihave %Hsseq := softStateIs_agree rd.SoftState' ss0 ss Hssn0 Hssn $$ [Hss0 Hss]
  · iframe Hss0 Hss
  subst Hsseq
  iapply HΦ $$ %rd %ce %es %ms %sts %h %steps %L %ss0 %W
  iframe Hss Hce Hcommitted Hents Hmsgs Hmsgs_cap Hmsgs_own Hcr Happ Hrs Hrs_ok Hhard Hhsw
    Hsnapz Hfrz Hdk Hlive Hmss Hsrcs
  isplitl [Hrn]
  · iExactEq Hrn; rfl
  isplitl [Hpb]
  · isplit
    · iintro %E %q' %HE Hnc ⟨Hd, Hl⟩
      imod raft_enter E γ id rs.dur x q' g (readyDurable rs.dur (phsNext rs.phs h) L es) W HE
        $$ Hnc Hd Hl Hpb
        with ⟨Hnc, Hd, Hl, Hf, #Hfr⟩
      imodintro
      iframe Hnc Hd Hl Hf Hfr
      iapply releasedRaftMsgs_forget γ id ms
      iapply bigSepL_wand_pers (durFrags (GF := GF) γ id W) (fun q : QMsg => releasedRaftMsg γ id q.st) ms
        $$ Hmw Hfr
    -- (2026-11-30, S0's RawNode staging) at a crash, to a write point (`rawReady_crash`)
    · iintro %E %q' %D %HE %Hpt #Hc Htok ⟨Hd, Hl⟩
      ihave #Hdrd := lagWitD_drop γ id rs.dur _ (L.map (·.snap)) es $$ Hlwd
      iapply rawReady_crash E γ id x q' g rs.dur (phsNext rs.phs h) L es W D _ HE Hdtv Hpt
        $$ Hdrd Hc Htok Hd Hl Hpb
  isplitr
  · iintro %hl
    iapply releasedRaftMsgs_forget γ id ms
    iapply Hml $$ %hl
  isplitr
  · ipureintro; exact Hmsgs_term
  isplitr
  · ipureintro; exact Hpsn
  simp only [readyTok, HtrG]
  ihave Htoks := bigSepL_pure_drop (fun q : QMsg => TrSent q.st)
    (fun q : QMsg => iprop(recvTokOf (GF := GF) γd q.st.msg q.st.ents q.st.ctx ∗ trFromOk γd q.st)) ms $$ Htoks
  iapply bigSepL_sep_dropR (fun q : QMsg => recvTokOf (GF := GF) γd q.st.msg q.st.ents q.st.ctx)
    (fun q : QMsg => trFromOk (GF := GF) γd q.st) ms $$ Htoks

end traced

end EtcdGrove
end Perennial
