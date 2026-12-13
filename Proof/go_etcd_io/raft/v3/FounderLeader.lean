/- Lean-first. G10 W74. A prior campaign bounds the durable term at early publication. -/
module
public import Proof.go_etcd_io.raft.v3.InvNodeRule
public import Proof.go_etcd_io.raft.v3.InvApi
public import Proof.go_etcd_io.raft.v3.Protocol.EnterCutLag
public import Proof.go_etcd_io.raft.v3.InvRawnodeReady
public import Proof.go_etcd_io.raft.v3.RawNodeStartSpec

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.Founder
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section protocol
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- I-R. Even without a nonempty bootstrap log a campaign is above base0. -/
theorem won_positive (γ : RaftNames) (id T : w64) :
    isLeader (GF := GF) γ id T ⊢ ⌜0 < uint.Z T⌝ := by
  unfold isLeader isWin isWinCore isCampK
  iintro ⟨%q, %c, ⟨%γw, %F, %k, %M, -, ⟨%γc, %hc, -⟩, -⟩, -⟩
  ipureintro
  exact hc.2.1.2 _ _ (plogTermAt_base base0 F)

/-- I-W. The leader's campaign was entered already at any durable state
for the same id, including prior to entering this Ready. -/
theorem won_durable (γ : RaftNames) (id T : w64) (S : RaftState) :
    ⊢ isLeader (GF := GF) γ id T -∗ ownDurGhost γ id S -∗
      ownDurGhost γ id S ∗ ⌜0 < uint.Z T ∧ uint.Z T ≤ uint.Z S.term⌝ := by
  unfold ownDurGhost
  iintro #Hl ⟨%E, Hsh, #Hd, Hslot⟩
  ihave %ht := won_positive γ id T $$ Hl
  icases durShares_leader γ id T (1 : Qp).half E $$ Hsh Hl with ⟨Hsh, %hc⟩
  isplitl [Hsh Hslot]
  · iexists E; iframe Hsh Hd Hslot
  iunfold durPers at Hd
  icases Hd with ⟨%kd, %fp, %hf, -⟩
  ipureintro
  exact ⟨ht, hf.2.2.1 T hc⟩
end protocol

section ready
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- I-N. Project before ownRawNodeReady_handout_at's cut. The stored
role may be stale on an empty Ready, so demand an actual publication. -/
theorem early_certificate (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (rd : Ready) (ce es : List EntryM) (ms : List QMsg) (L : Option SnapLoan) (s : NState) :
    ownRawNodeReadyS (GF := GF) γ rn id rs rd ce es ms false L s ⊢
      (∃ ss, softStateIs rd.SoftState' ss ∗ ⌜rd.SoftState' = null → ss = none⌝ ∗
        □ (⌜roleAfter rs.role ss = StateLeader⌝ -∗ ⌜ms ≠ []⌝ -∗ isLeader γ id s.term)) ∗
      ownRawNodeReadyS γ rn id rs rd ce es ms false L s := by
  apply persistent_entails_right
  iintro ⟨%c, %fp, %ds, %rnv, %sv, %hprev, %gc, H⟩
  iNamed H
  icases Hrdlead with ⟨%ss, #Hss, %hss⟩
  iexists ss
  iframe Hss
  isplitr; · ipureintro; exact hss.1
  iunfold ownStepGhost at Hghost
  icases Hghost with ⟨Hg, -⟩
  ihave #Hlead : iprop(leaderWit γ id (toPState s)) $$ [Hg]
  · iunfold ownRaftGhost at Hg
    icases Hg with ⟨%γs, %V, %πc, %kl, -, -, -, -, -, -, -, -, -, #Hl, -⟩
    iExactEq Hl; rfl
  iintro !> %hr %hne
  have hl : (toPState s).role = .leader := (proleRole_leader _).2 ((hss.2 hr).resolve_left hne)
  iunfold leaderWit at Hlead
  isimp only [hl] at Hlead
  iExactEq Hlead; rfl

/-- I-W. Persistent across generations, at the public raftState boundary. -/
theorem won_state (γ : Cluster) (id T : w64) (S : RaftState) :
    ⊢ isLeader (GF := GF) γ.raftNames id T -∗ raftState γ id S -∗
      raftState γ id S ∗ ⌜0 < uint.Z S.term⌝ := by
  iintro #Hl Hstate
  ihave Hstate := (raftState_open γ id S).1 $$ Hstate
  icases Hstate with ⟨Hd, #Ht, #Hb⟩
  icases won_durable γ.raftNames id T S $$ Hl Hd with ⟨Hd, %hh⟩
  isplitl [Hd]
  · iapply (raftState_open γ id S).2; iframe Hd Ht Hb
  ipureintro
  exact Int.lt_of_lt_of_le hh.1 hh.2

/-- I-W. Enter at a crash. Discarding the batch instead leaves the same
pre-state to which won_state already applies. -/
theorem won_crash (n : NodeH) (γ : Cluster) (N : Namespace) (id T : w64)
    (st st' : NodeDriverState) (ms : List QMsg) (wp : WritePt) (x : CrashNames) (q : Qp)
    (E : CoPset) (he : ↑N ⊆ E) :
    ⊢ isLeader (GF := GF) γ.raftNames id T -∗
      crashed -∗ nodeCrashTok γ id x -∗ nodeArm n γ x -∗ nodeRunning n γ N q -∗
      readyEnterAt n γ N id st st' ms wp -∗ raftState γ id (st.cutState st' wp) ={E}=∗
        raftState γ id st'.durable ∗ nodeVacant γ id ∗
        ⌜0 < uint.Z (st.cutState st' wp).term ∧ 0 < uint.Z st'.durable.term⌝ := by
  iintro #Hl #Hc Htok #Ha Hr He Hs
  icases won_state γ id T _ $$ Hl Hs with ⟨Hs, %hpre⟩
  imod readyEnterAt_crash n γ N id st st' ms wp x q E he $$ Hc Htok Ha Hr He Hs with ⟨Hs, Hv⟩
  icases won_state γ id T _ $$ Hl Hs with ⟨Hs, %hpost⟩
  imodintro; iframe Hs Hv
  ipureintro; exact ⟨hpre,hpost⟩
/-- I-N. A client-visible persistent fact for the actual soft state,
without exposing the private campaign key or relating T to any message term. -/
theorem early_bound (γ : Cluster) (rn : Loc) (id : w64) (rs : RNState)
    (rd : Ready) (ce es : List EntryM) (ms : List QMsg) (L : Option SnapLoan) (s : NState)
    (ss : Option (w64 × StateType)) (hn : rd.SoftState' = null → ss = none)
    (hr : roleAfter rs.role ss = StateLeader) (hne : ms ≠ []) :
    softStateIs (GF := GF) rd.SoftState' ss ∗
      ownRawNodeReadyS γ.raftNames rn id rs rd ce es ms false L s ⊢
      ownRawNodeReadyS γ.raftNames rn id rs rd ce es ms false L s ∗
      □ ∀ S, raftState γ id S -∗ raftState γ id S ∗ ⌜0 < uint.Z S.term⌝ := by
  iintro ⟨#Hss, H⟩
  icases early_certificate γ.raftNames rn id rs rd ce es ms L s $$ H with
    ⟨⟨%ss', #Hss', %hn', #Hlead⟩, H⟩
  ihave %h := softStateIs_agree rd.SoftState' ss ss' hn hn' $$ [$Hss $Hss']
  subst ss'
  ihave #Hl := Hlead $$ %hr %hne
  iframe H
  iintro !> %S Hs
  iapply won_state γ id s.term S $$ Hl Hs

/-- I-N. At present the sentMsg publisher can be relabelled freely
for both response types. The wire message, including From, is unchanged.
Only a stronger origin post can connect the publisher's evidence to From. -/
theorem response_relabel (γ : ApiImpl.Cluster) (N : Namespace) (src src' : w64) (st : MsgSt)
    (hr : st.msg.Type' = MsgAppResp ∨ st.msg.Type' = MsgHeartbeatResp) :
    ApiImpl.sentMsg (GF := GF) γ N src st ⊢ ApiImpl.sentMsg γ N src' st := by
  have hn : st.msg.Type' ≠ MsgApp ∧ st.msg.Type' ≠ MsgSnap := by
    rcases hr with h | h <;> simp only [h, MsgAppResp, MsgHeartbeatResp, MsgApp, MsgSnap] <;> constructor <;> word
  have hf : replicationFrom src' st := by
    intro h
    exact absurd (h.resolve_left hn.1) hn.2
  have hs : SnapNotSelf src' st := fun h => absurd h hn.2
  unfold ApiImpl.sentMsg isRaftMsg
  iintro ⟨Hcl, ⟨Hshape, Habs, Hdat, -, Hxf, -, Hns, Htime, Hf3⟩, Hrest⟩
  iframe Hcl Hshape Habs Hdat Hxf Hns Htime Hf3 Hrest
  ipureintro; exact ⟨hf, hs⟩
end ready
end Perennial.EtcdGrove.Founder
