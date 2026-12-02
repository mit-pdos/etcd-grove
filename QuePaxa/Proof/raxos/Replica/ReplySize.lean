/-
**The recorders' replies fit gRPC's bound** (`notes/quepaxa-plain-plan.md` §8, F8): what the handlers
prove of the replies they send (the registered models' `rrSend`/`dRespSend` carry the size, so that
`grpcRepliesBounded (consensusSvc γ r)` holds), from the consensus ghost state's bounds
(`Cons/Short.lean`) and the encodings' (`MsgSize.lean`):

* an ESP reply is the not-found reply, or the recorder's state after a `record` event, whose values'
  ids are short (`record_short`, F4/F5);
* a FetchBatches reply holds at most one registered batch per requested id, at most 50 (F3, F4).
-/
module

public import QuePaxa.Proof.raxos.Proto
public import QuePaxa.Proof.raxos.MsgSize
public import QuePaxa.Proof.raxos.Cons.Short

@[expose] public section

variable [Perennial.raxos.QpCfg]

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.raxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open Perennial.raxos.pure Perennial.raxos.msg

section sizes
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF] [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **An ESP reply fits** (F8): the not-found reply, or a recorder's state after a `record` event. -/
theorem espReply_wire (γ : QNames) (E : CoPset) (hE : ↑consN ⊆ E) (r : Int) (m : PM) (rr : RR) :
    ⊢@{IProp GF} inv consN (consInv γ) -∗ (⌜rr = rrNotFound⌝ ∨
      ∃ p st, ⌜m.p = some p ∧ rr = rrOf st⌝ ∗ evIn γ (.record r m.index m.s p.val st)) ={E}=∗
      ⌜(encRR rr).length < 2 ^ 32⌝ := by
  iintro #Hinv H
  icases H with (%h | ⟨%p, %st, %h, #Hev⟩)
  · subst h
    imodintro; ipureintro
    exact encRR_len _ (fun p hp => by simp [rrNotFound] at hp) (fun p hp => by simp [rrNotFound] at hp)
  · imod record_short γ E hE _ _ _ _ _ $$ Hinv Hev with ⟨%hl, #HF, #HM⟩
    ihave %hF := regs_short γ _ $$ HF
    ihave %hM := regs_short γ _ $$ HM
    imodintro; ipureintro
    rw [h.2]
    refine encRR_len _ (fun q hq => ?_) (fun q hq => ?_)
    · simp only [rrOf, Option.some.injEq] at hq; subst hq; exact ⟨hl.1, hF⟩
    · simp only [rrOf, Option.some.injEq] at hq; subst hq; exact ⟨hl.2, hM⟩

/-- **A FetchBatches reply fits** (F8): registered batches, at most 50. -/
theorem fetchReply_wire (γ : QNames) (bs : List Batch) (hl : bs.length ≤ 50) :
    ([∗list] b ∈ bs, batchReg (GF := GF) γ b.id b) ⊢ ⌜(encDResp bs).length < 2 ^ 32⌝ := by
  iintro H
  ihave %h := bregs_short γ bs $$ H
  ipureintro; exact encDResp_len bs hl h

end sizes

end Perennial.raxos
