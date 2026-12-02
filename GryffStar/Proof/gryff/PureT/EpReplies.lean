/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/PureT/EpReplies.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).
gryff-star (G1.2): the part's own, rewritten for the new handlers: `handlePreAcceptReply` (EPaxos*'s
fast rule) and `handleAcceptReply` (PreAcceptOK is gone). A reply finds its copy and bookkeeping or is
ignored, so only its instance's range is needed.
-/
module

public import GryffStar.Proof.gryff.PureT.EpSteps

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.pure.tot

open model kahn

variable [GrN]

/-- A copy's bookkeeping replaced by one with the same proposals, commands, replies and set I. -/
theorem Good.setLB {st : Fin nR → RState} {r : Fin nR} {s : RState} (h : Good st r s) {q i : w32}
    {c : Copy} {lb lb' : LB} (hc : s.inst q i = some c) (hlb : c.lb = some lb)
    (h1 : lb'.clientProposals = lb.clientProposals) (h2 : lb'.cmds = lb.cmds)
    (h3 : lb'.prepareReplies = lb.prepareReplies) (h4 : lb'.inv = lb.inv) :
    Good st r (s.setInst q i { c with lb := some lb' }) := by
  obtain ⟨-, hcok⟩ := h.copy hc
  have hLB := hcok.lb lb hlb
  exact h.setC hc hcok.cmds rfl rfl (fun l hl => by
    simp only [Option.some.injEq] at hl; subst hl
    exact LBok.of hLB h1 (h2 ▸ hLB.cmds) h3 h4) (by simp [pl, hlb, h1])

/-- `Good.setLB` for any copy `c'` with `c`'s commands, leader and slot. -/
theorem Good.setLB' {st : Fin nR → RState} {r : Fin nR} {s : RState} (h : Good st r s) {q i : w32}
    {c c' : Copy} {lb lb' : LB} (hc : s.inst q i = some c) (hlb : c.lb = some lb)
    (hcl : c'.lb = some lb') (hcm : c'.cmds = c.cmds) (hl : c'.leader = c.leader)
    (hs : c'.slot = c.slot)
    (h1 : lb'.clientProposals = lb.clientProposals) (h2 : lb'.cmds = lb.cmds)
    (h3 : lb'.prepareReplies = lb.prepareReplies) (h4 : lb'.inv = lb.inv) :
    Good st r (s.setInst q i c') := by
  obtain ⟨-, hcok⟩ := h.copy hc
  have hLB := hcok.lb lb hlb
  exact h.setC hc (hcm ▸ hcok.cmds) hl hs (fun l hl' => by
    rw [hcl] at hl'; simp only [Option.some.injEq] at hl'; subst hl'
    exact LBok.of hLB h1 (h2 ▸ hLB.cmds) h3 h4) (by simp [pl, hlb, hcl, h1])

/-- The leader's commit after its bookkeeping was replaced by `lb2` and then changed by `f`. -/
theorem commit_modLB {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) {q i : w32} {c : Copy} {lb : LB} (hc : s.inst q i = some c)
    (hlb : c.lb = some lb) {lb2 : LB}
    (f1 : lb2.clientProposals = lb.clientProposals) (f2 : lb2.cmds = lb.cmds)
    (f3 : lb2.prepareReplies = lb.prepareReplies) (f4 : lb2.inv = lb.inv) {f : LB → LB}
    (g1 : (f lb2).clientProposals = lb2.clientProposals) (g2 : (f lb2).cmds = lb2.cmds)
    (g3 : (f lb2).prepareReplies = lb2.prepareReplies) (g4 : (f lb2).inv = lb2.inv) :
    Ok (commitAsLeader ((s.setInst q i { c with lb := some lb2 }).modLB q i f) q i) (GO st r) := by
  have hG1 := Good.setLB hG hc hlb f1 f2 f3 f4
  rw [modLB_of (setInst_self _ _ _ _)]
  have hG2 := Good.setLB hG1 (setInst_self _ _ _ _) rfl g1 g2 g3 g4
  exact Ok.mono (commitAsLeader_ok hI hG2 (setInst_self _ _ _ _) rfl) (fun res h => h.1)

macro "lbeq" : tactic => `(tactic| first | rfl | ((repeat' split) <;> rfl))

theorem stepPreAcceptReply_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) (m : PreAcceptReplyM) (hm : MInvE (Pf st) r (.preAcceptReply m)) :
    Ok (stepPreAcceptReply s m) (GO st r) := by
  have hb : InstB (Pf st) m.replica m.inst := hm
  simp only [stepPreAcceptReply, hb.inBox hI, Bool.not_true, Bool.false_eq_true, if_false]
  try tsimp []
  split
  · next c hc =>
    split
    · next lb hlb =>
      have hLB := (hG.copy hc).2.lb lb hlb
      repeat' split
      all_goals first
        | exact Ok.ret ⟨hG, by simp⟩
        | exact Ok.ret ⟨Good.setLB hG hc hlb rfl rfl rfl rfl, by simp⟩
        | (refine Ok.mono (acceptAsLeader_ok hI ?_ (setInst_self _ _ _ _) rfl ?_ _ _ _) (fun res h => h.1)
           · exact Good.setLB hG hc hlb rfl rfl rfl rfl
           · exact hLB.cmds)
        | (refine commit_modLB hI hG hc hlb ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl)
    · exact Ok.ret ⟨hG, by simp⟩
  · exact Ok.ret ⟨hG, by simp⟩

theorem stepAcceptReply_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) (m : AcceptReplyM) (hm : MInvE (Pf st) r (.acceptReply m)) :
    Ok (stepAcceptReply s m) (GO st r) := by
  have hb : InstB (Pf st) m.replica m.inst := hm
  simp only [stepAcceptReply, hb.inBox hI, Bool.not_true, Bool.false_eq_true, if_false]
  try tsimp []
  split
  · next c hc =>
    split
    · next lb hlb =>
      split
      · exact Ok.ret ⟨hG, by simp⟩
      split
      · exact Ok.ret ⟨hG, by simp⟩
      split
      · refine Ok.mono (commitAsLeader_ok hI ?_ (setInst_self _ _ _ _) rfl) (fun res h => h.1)
        exact Good.setLB hG hc hlb rfl rfl rfl rfl
      · exact Ok.ret ⟨Good.setLB hG hc hlb rfl rfl rfl rfl, by simp⟩
    · exact Ok.ret ⟨hG, by simp⟩
  · exact Ok.ret ⟨hG, by simp⟩

end Perennial.gryff.pure.tot
