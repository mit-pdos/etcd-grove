/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/H3/Bcast.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).

Unit H3: `bcastPrepare` (a `Prepare` to each peer, in `PreferredPeerOrder`'s order) and
`replyPrepare`.

In a section with one `HeapGS` (hub request H2-R0 / H3-R0).
-/
module

public import Gryff.Proof.gryff.Replica2.Specs
public import Gryff.Proof.gryff.H3.Pure
public import Gryff.Proof.gryff.Replica.Base
public import Gryff.GeneratedProof.gryff.examples.gryffnet

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.replica2.h3

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net proto
open Perennial.gryff.replica2
open Perennial.gryff.model (RState Copy LB Proposal Msg Ev Out Cmd Deps)

attribute [local instance] GooseGlobalGS.gooseInvGS

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext] [Perennial.gryff.model.GrN] [Perennial.gryff.GryffCfg]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [π : NetProtoGS] [sem : go.Semantics]
variable [gA : examples.gryffnet.Assumptions] [fa : src.fastrpc.Assumptions] [wire.BufioSpecs GF]
variable [binA : wire.BinaryVarintHyps GF]
variable [strconvA : strconv.Assumptions] -- N-5


set_option goose.wp.extras true

/-- `N - 1` (`e.R.N - 1`), read back. -/
theorem sint_nR_sub1_h3 : sint.Z (W64 (model.nR : Int) - W64 1) = (model.nR : Int) - 1 := by
  nR_decide

/-- `bcastPrepare`'s step `q = (q + 1) % N` from `(a + j) % n` (`n ∈ {2, 3}`, `j + 1 < n`): the next
peer, not `a`. -/
theorem srem_step (n a j : Nat) (hn : n = 2 ∨ n = 3) (ha : a < n) (hj : j + 1 < n) :
    BitVec.srem (W32 (((a + j) % n : Nat) : Int) + W32 1) (W32 (n : Int)) =
        W32 (((a + (j + 1)) % n : Nat) : Int) ∧
      W32 (((a + (j + 1)) % n : Nat) : Int) ≠ W32 (a : Int) := by
  rcases hn with rfl | rfl <;> (rcases a with _ | _ | _ | _ <;> rcases j with _ | _ | _) <;>
    first | omega | decide

/-- A `PrepareReply` whose `Command` slice is persistent is a message (`msgAt`, H3-R3). -/
theorem prepareReply_msgAt (pR : Loc) (gm : wire.gryffproto.PrepareReply.Msg) (sl : GoSlice) :
    pR ↦ wire.gryffproto.PrepareReply.goVal gm sl ∗ sl ↦*□ gm.Command ⊢
      (msgAt pR (.prepareReply (prepareReplyOf gm)) : IProp GF) := by
  iintro ⟨Hp, Hs⟩
  unfold msgAt
  iexists gm, sl
  iframe
  ipureintro; rfl

/-- What the recovery handlers read of the replica's fixed fields (persistent). -/
abbrev recFixed (γ : GryffNames GF) (ρ : Repl2Names) (k : Fin model.nR) (r gR h : Loc) : IProp GF :=
  iprop(h.[src.gryff.EPaxosRMWHandler, go!"R"] ↦□ r ∗ r.[src.gryff.Replica, go!"Replica"] ↦□ gR ∗
    gR.[src.genericsmr.Replica, go!"Id"] ↦□ rid32 k ∗
    gR.[src.genericsmr.Replica, go!"N"] ↦□ W64 (model.nR : Int) ∗
    □ h2Fixed k gR h ∗ □ prepCodes h ∗ □ genericOk γ ρ k r gR h)

theorem EPaxosRMWHandler.bcastPrepare.wp_proof (γ : GryffNames GF) (ρ : Repl2Names) (k : Fin model.nR) (r gR h : Loc)
    (t : List Ev) (s : RState) (q i b : w32) (outs rest : List Out) (hid : s.id = rid32 k)
    (hb : model.bcastPrepare s q i b = some outs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.gryff.src.gryff ∗ recFixed γ ρ k r gR h ∗
        pendingOuts γ ρ k r t (outs ++ rest) }}
      (App (App (App (Val (h @!! go.GoType.PointerType src.gryff.EPaxosRMWHandler.ty @!!
        go!"bcastPrepare")) (Val #q)) (Val #i)) (Val #b))
    {{ RET #(); pendingOuts γ ρ k r t rest }} := by
  wp_start as ⟨⟨#HR, #HgR, #Hid, #HN, #Hfix, #Hcodes, #Hok⟩, Hpend⟩
  iunfold h2Fixed at Hfix
  icases Hfix with ⟨%pS, %alS, %addrs, %st, %cPA, %cA, %cC, %cCS, %cPAR, %cPAO, %cAR, %cEx,
    #HThr, #HExec, #HPO, #HPOS, #HPAL, #HPALS, %HPAl, #HSt, #HStOk, #Hrest⟩
  -- `Alive` (N1-3): the lock's network side
  icases pendingOuts_alive γ ρ k r gR t _ $$ [$HgR $Hpend] with ⟨Hpend, Hal⟩
  iunfold aliveAt at Hal
  icases Hal with ⟨%aS, #HAl, #HAlS⟩
  iunfold prepCodes at Hcodes
  icases Hcodes with ⟨%cP, %cPR, #HcP, #HcPc, #HcPR, #HcPRc⟩
  have ho := pure.bcast_peersN hid (.prepare { leaderId := s.id, replica := q, inst := i, ballot := b })
  simp only [model.bcastPrepare] at hb
  rw [hb, Option.some.injEq] at ho
  subst ho
  wp_apply wp_with_defer_recover
  iintro %defer %pnc Hdefer Hpnc
  wp_auto
  -- the message, as `msgAt`
  ihave Hm : msgAt «$r0_ptr» (.prepare { leaderId := s.id, replica := q, inst := i, ballot := b })
    $$ [«$r0»]
  · unfold msgAt
    iexists _; iframe «$r0»; ipureintro; simp only [prepareOf, hid]
  have hn3 := model.nR_le_three
  have hn2 := model.nR_two_le
  ihave HI : (∃ j : Nat, "%Hj" ∷ ⌜j + 1 ≤ model.nR⌝ ∗ "sent" ∷ sent_ptr ↦ W64 (j : Int) ∗
      "q" ∷ q_ptr ↦ W32 (((k.val + j) % model.nR : Nat) : Int) ∗
      "Hm" ∷ msgAt «$r0_ptr» (.prepare { leaderId := s.id, replica := q, inst := i, ballot := b }) ∗
      "Hpend" ∷ pendingOuts γ ρ k r t
        (((pure.peersN k).map (fun q' => (kahn.Out.send q'
          (.prepare { leaderId := s.id, replica := q, inst := i, ballot := b }) : Out))).drop j
          ++ rest) : IProp GF) $$ [sent q Hm Hpend]
  · iexists 0
    simp only [List.drop_zero, Nat.add_zero, Nat.mod_eq_of_lt k.isLt]
    iframe Hm Hpend
    isplitr
    · ipureintro; omega
    iframe sent
    simp only [rid32]; iexact q
  wp_for HI
  wp_if_destruct
  · have hj2 : j + 1 < model.nR := by
      have h := Hif; rw [sint_nR_sub1_h3] at h; word
    have hq := srem_step model.nR k.val j model.nR_cases k.isLt hj2
    rw [sint_W64_nR, hq.1, sint_W32_nR, if_neg (by have := model.nR_pos; omega)]
    wp_auto
    wp_if_destruct
    · exact absurd Hif (by simpa [rid32] using hq.2)
    ihave %HaL := ownSlice_len _ _ _ $$ HAlS
    have hqlt : (k.val + (j + 1)) % model.nR < model.nR := Nat.mod_lt _ model.nR_pos
    have hqn : sint.Z (W64 (sint.Z (W32 (((k.val + (j + 1)) % model.nR : Nat) : Int)))) =
        (((k.val + (j + 1)) % model.nR : Nat) : Int) := by
      word
    rw [hqn]
    have hlt : (((k.val + (j + 1)) % model.nR : Nat) : Int) < sint.Z aS.len := by
      have h1 := HaL.1; have h2 := HaL.2
      simp only [aliveList_length, sint.nat, sint.Z] at h1 h2 ⊢; omega
    rw [if_pos ⟨by omega, hlt⟩]
    have hne : (k.val + (j + 1)) % model.nR ≠ k.val := by
      intro e; apply hq.2; rw [e]
    wp_apply wp_load_slice_index aS _ (aliveList k) DFrac.discard true (by omega) $$ [HAlS] as -
    · iframe HAlS; ipureintro
      rw [Int.toNat_natCast]
      simpa [Fin.ext_iff, hne] using aliveList_get k ⟨_, hqlt⟩
    -- the send
    let qf : Fin model.nR := ⟨(k.val + (j + 1)) % model.nR, hqlt⟩
    have hqk : qf ≠ k := by
      intro e; have := congrArg Fin.val e; exact hne this
    have hdrop : ∀ (M : Msg), ((pure.peersN k).map (fun q' => (kahn.Out.send q' M : Out))).drop j =
        kahn.Out.send qf M :: ((pure.peersN k).map (fun q' => (kahn.Out.send q' M : Out))).drop (j + 1) := by
      intro M
      have hl : j < ((pure.peersN k).map (fun q' => (kahn.Out.send q' M : Out))).length := by
        simp [pure.peersN, model.peerOffsets]; omega
      rw [List.drop_eq_getElem_cons hl]
      congr 1
      simp only [List.getElem_map, pure.peersN, model.peerOffsets, List.getElem_range, qf]
      congr 2; first | (congr 1; omega) | (apply Fin.ext; simp only; congr 1; omega)
    rw [hdrop, List.cons_append]
    wp_method_call; wp_call
    wp_auto
    have hspec := Replica.SendMsg.wp γ ρ k qf r gR h t
      (.prepare { leaderId := s.id, replica := q, inst := i, ballot := b }) «$r0_ptr» cP
      (((pure.peersN k).map (fun q' => (kahn.Out.send q'
          (.prepare { leaderId := s.id, replica := q, inst := i, ballot := b }) : Out))).drop (j + 1)
          ++ rest) hqk
    simp only [genM, msgTy, msgKind, rid32, qf] at hspec
    wp_apply hspec $$ [Hm Hpend] as ⟨Hm, Hpend⟩
    · iframe Hm Hpend Hok HgR HcPc
    wp_for_post
    iframe
    iexists (j + 1)
    iframe Hm Hpend
    isplitr
    · ipureintro; omega
    isplitl [sent]
    · rw [show W64 ((j + 1 : Nat) : Int) = W64 (j : Int) + W64 1 by word]; iexact sent
    iexact q
  · have hj2 : j + 1 = model.nR := by
      have h := Hif; rw [sint_nR_sub1_h3] at h; word
    wp_apply wp_recoverPanic $$ [Hpnc] as Hpnc
    · iexact Hpnc
    rw [List.drop_eq_nil_of_le (by simp [pure.peersN, model.peerOffsets]; omega), List.nil_append]
    simp only []
    wp_auto
    iapply HΦ $$ Hpend

/-- `replyPrepare(q, reply)`: the reply to peer `q`. -/
theorem EPaxosRMWHandler.replyPrepare.wp_proof (γ : GryffNames GF) (ρ : Repl2Names) (k q : Fin model.nR) (r gR h : Loc)
    (t : List Ev) (pr : Loc) (rm : model.PrepareReplyM) (rest : List Out) (hq : q ≠ k)
    (x : w32) (hx : x = rid32 q) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.gryff.src.gryff ∗ recFixed γ ρ k r gR h ∗
        msgAt pr (.prepareReply rm) ∗ pendingOuts γ ρ k r t (.send q (.prepareReply rm) :: rest) }}
      (App (App (Val (h @!! go.GoType.PointerType src.gryff.EPaxosRMWHandler.ty @!!
        go!"replyPrepare")) (Val #x)) (Val #pr))
    {{ RET #(); msgAt pr (.prepareReply rm) ∗ pendingOuts γ ρ k r t rest }} := by
  subst hx
  wp_start as ⟨⟨#HR, #HgR, #Hid, #HN, #Hfix, #Hcodes, #Hok⟩, Hm, Hpend⟩
  iunfold prepCodes at Hcodes
  icases Hcodes with ⟨%cP, %cPR, #HcP, #HcPc, #HcPR, #HcPRc⟩
  wp_auto
  wp_method_call; wp_call
  wp_auto
  have hspec := Replica.SendMsg.wp γ ρ k q r gR h t (.prepareReply rm) pr cPR rest hq
  simp only [genM, msgTy, msgKind] at hspec
  wp_apply hspec $$ [Hm Hpend] as ⟨Hm, Hpend⟩
  · iframe Hm Hpend Hok HgR HcPRc
  iapply HΦ; iframe

end

end Perennial.gryff.replica2.h3
