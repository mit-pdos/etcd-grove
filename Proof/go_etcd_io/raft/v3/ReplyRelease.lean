/-
I-R. At the Ready boundary, an ordinary reply waits for the batch's fragments.
A leader may release a queued reply immediately using its own entered campaign.
Both proofs concern the sender, even when the queued reply predates its current term.
-/
module

public import Proof.go_etcd_io.raft.v3.InvRaftPhys
public import Proof.go_etcd_io.raft.v3.Protocol.Entered

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- I-R. A released replication response in a bootstrapped cluster certifies
the positive-term entry of the member named by its From field. -/
def replyEntered (γ : RaftNames) (st : MsgSt) : IProp GF :=
  iprop(□ (⌜γ.reBoot ≠ [] ∧ (st.msg.Type' = MsgAppResp ∨ st.msg.Type' = MsgHeartbeatResp)⌝ -∗
    enteredPositive γ st.msg.From'))

instance replyEntered_pers (γ : RaftNames) (st : MsgSt) :
    Persistent (replyEntered (GF := GF) γ st) := by
  unfold replyEntered
  infer_instance

/-- I-R. The ordinary message facts together with the release-time evidence. -/
def releasedRaftMsg (γ : RaftNames) (id : w64) (st : MsgSt) : IProp GF :=
  iprop(isRaftMsg γ id st ∗ replyEntered γ st)

instance releasedRaftMsg_pers (γ : RaftNames) (id : w64) (st : MsgSt) :
    Persistent (releasedRaftMsg (GF := GF) γ id st) := by
  unfold releasedRaftMsg
  infer_instance

/-- I-R. Both replies carry a nonzero term. The ceiling exception for votes
cannot apply to them, so the current cut term is also positive. -/
theorem OutTermOk.reply_pos {st : MsgSt} {t tc : w64}
    (ht : OutTermOk t tc st.msg) (hs : SentMsgShape st)
    (hr : st.msg.Type' = MsgAppResp ∨ st.msg.Type' = MsgHeartbeatResp) : 0 < uint.Z t := by
  have hne : st.msg.Term' ≠ W64 0 := by
    apply hs.2.2.2.1
    rcases hr with h | h <;> rw [h] <;>
      simp [MsgAppResp, MsgHeartbeatResp, MsgProp, MsgReadIndex, MsgTransferLeader]
  have hn : uint.Z st.msg.Term' ≠ 0 := fun hz => hne (uint_Z_inj.1 (by rw [hz]; rfl))
  rcases ht with h | ⟨_, ha, hb⟩
  · have := uint_Z_nonneg st.msg.Term'
    omega
  · exact False.elim (hr.elim ha hb)

variable [CrashGS GF] in
/-- I-R. The actual leader supplies the witness even if a response was queued
before election. No fragments of the outstanding batch are required. -/
theorem ownRaftGhost_leader_entered (γ : RaftNames) (id : w64) (s : PState) {md : Bool} :
    ownRaftGhost (GF := GF) γ id s md ⊢
      □ (⌜s.role = .leader⌝ -∗ □ (⌜γ.reBoot ≠ [] ∧ 0 < uint.Z s.term⌝ -∗
        enteredPositive γ id)) := by
  by_cases h : s.role = .leader
  · iintro H
    ihave #Hl := ownRaftGhost_isLeader γ id s h $$ H
    iintro !> %_ !> %hb
    iapply enteredPositive_of_isLeader γ id s.term hb.1 $$ Hl
  · iintro - !> %hh
    exact absurd hh h

/-- I-R. Stamp each reply using the real source and the current term's bound. -/
theorem releasedRaftMsgs_of_source (γ : RaftNames) (id t tc : w64) (ms : List QMsg)
    (ht : ∀ q ∈ ms, OutTermOk t tc q.st.msg) :
    ⊢ (□ (⌜γ.reBoot ≠ [] ∧ 0 < uint.Z t⌝ -∗ enteredPositive (GF := GF) γ id)) -∗
      ([∗list] q ∈ ms, isRaftMsg γ id q.st) -∗
      [∗list] q ∈ ms, releasedRaftMsg γ id q.st := by
  induction ms with
  | nil =>
    iintro - -
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | cons q ms ih =>
    iintro #Hsrc Hms
    icases BigSepL.bigSepL_cons.1 $$ Hms with ⟨#Hq, Hms⟩
    iapply BigSepL.bigSepL_cons.2
    isplitr [Hms]
    · unfold releasedRaftMsg replyEntered
      isplitr; · iexact Hq
      iintro !> %hr
      iunfold isRaftMsg at Hq
      icases Hq with ⟨%hs, -, -, %hf, -⟩
      rw [hf (.inr (.inr hr.2))]
      iapply Hsrc $$ %(And.intro hr.1 ((ht q (by simp)).reply_pos hs hr.2))
    · iapply ih (fun m hm => ht m (List.mem_cons_of_mem _ hm)) $$ Hsrc Hms

/-- Untraced and traced RawNode clients may forget the extra evidence. -/
theorem releasedRaftMsgs_forget (γ : RaftNames) (id : w64) (ms : List QMsg) :
    ⊢ ([∗list] q ∈ ms, releasedRaftMsg (GF := GF) γ id q.st) -∗
      [∗list] q ∈ ms, isRaftMsg γ id q.st := by
  iintro H
  iapply (BigSepL.bigSepL_mono (Φ := fun _ (q : QMsg) => releasedRaftMsg (GF := GF) γ id q.st)
    fun _ => by unfold releasedRaftMsg; iintro ⟨H, -⟩; iexact H) $$ H

end
end EtcdGrove
end Perennial
