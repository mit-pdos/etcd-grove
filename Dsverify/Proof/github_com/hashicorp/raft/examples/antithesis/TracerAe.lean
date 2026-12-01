/-
Lean-first (no Rocq counterpart).

# #68 H2b: the outgoing AppendEntries' law for the deployment (helper ae, 2026-11-30)

`aeLaw tc (antWa γ)` (`tracer/TxDefs.lean`: an AppendEntries' `rpc.send`, `rpc.return` and `rpc.fail` reports) for the
deployment's sink over the tracer's per-node invariant (`antSCV`, `antRV`) and the deployment's wire `antWa`
(`TracerTx.lean`):

* **the send** (`sim_sendAppend`, `accOk_sendAppend`): the request's fields as the checker reads them (`aeReqV_eq`:
  its numbers below `2^62`, gprot's `aeValid_get_send`), the protocol premise (`j` a server, the sender raft's leader
  of `T`, the request valid at `σ`, its commit index within the sender's durable prefix) from raft's `aeValid` at one
  lower bound `σ`, the copy ticket minted (`cpOk_send`) and put on the wire (`cpOut_send`) with the sender's term
  token;
* **the return** (`ant_aeReturn`): a refusal is unguarded (`sim_returnFree`); a success (`sim_returnAppend`) takes the
  responder's ack token (the wire's response, `respTok`) and the sender's leadership; raft gets its response
  annotation (`antWa_resp`) and the responder's failure witness (helper ae: the kit transport now carries it,
  `aeFail` at the wire's `ns`, which is raft's `noSnap` in the deployment);
* **the fail**: helper sr's `ant_failLawsV`.

(Helper af) The sender's leadership of `T` is raft's hook `led i T` (`aeOwnP`, `isTransport`'s premise: the leader
report's token, of the term `i` leads, which raft's role law returns with `setState(Leader)`'s observation, design F);
its term token is minted by the send's report (`accOk_sendAeW`: the term led is reached, `Sim`'s term). `AeSendH` is
gone.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerTx
public import Dsverify.Proof.github_com.hashicorp.raft.gprot.AeBounds

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI HraftCheck HraftSim HraftCollect HraftTrace
open github_com.hashicorp.raft github_com.hashicorp.raft.proto

/-! ## The request and the response as the checker reads them -/

section pure
variable [GooseExts]

theorem typeNameV_kindName (k : Nat) : typeNameV k = kindName k := by
  unfold typeNameV kindName kCommand kNoop kBarrier kConfig
  rfl

/-- A reported entry is the checker's, for a term below `2^63`. -/
theorem entOf_eqT (e : PEntry) (h : e.term < 2 ^ 63) : HraftTrace.entOf e = HraftSim.entOf e := by
  unfold HraftTrace.entOf HraftSim.entOf
  rw [typeNameV_kindName]
  have ht : sint.Z (W64 (e.term : Int)) = (e.term : Int) := by
    have : uint.nat (W64 (e.term : Int)) = e.term := by word
    rw [sint_nat (W64 (e.term : Int)) (by omega), this]
  simp only [ht, kCommand]
  try rfl

theorem entsOf_eqT (ents : RLog) (h : ∀ e ∈ ents, e.term < 2 ^ 63) : HraftTrace.entsOf ents = logOf ents := by
  unfold HraftTrace.entsOf logOf
  exact List.map_congr_left (fun e he => entOf_eqT e (h e he))

/-- **An AppendEntries request as the checker reads it** (`appendReq`), for its numbers below `2^62`. -/
theorem aeReqV_eq (rq : AppendEntriesRequest) (ents : RLog) (T prev pt lci : Nat)
    (hf : uint.nat rq.Term' = T ∧ uint.nat rq.PrevLogEntry' = prev ∧ uint.nat rq.PrevLogTerm' = pt ∧
      uint.nat rq.LeaderCommitIndex' = lci)
    (hb : gprot.AeBnd T prev pt ents lci) : aeReqV rq ents = aeReqOf T prev pt ents lci := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  unfold aeReqV aeReqOf
  rw [sint_nat rq.Term' (by omega), sint_nat rq.PrevLogEntry' (by omega), sint_nat rq.PrevLogTerm' (by omega),
    sint_nat rq.LeaderCommitIndex' (by omega), entsOf_eqT ents (fun e he => by have := b5 e he; omega), h1, h2, h3, h4]

/-- An AppendEntries response as the checker reads it (`appendResp`), for a term below `2^63`. -/
theorem aeRespV_eq (rp : AppendEntriesResponse) (h : uint.nat rp.Term' < 2 ^ 63) :
    aeRespV rp = aeRespOf (uint.nat rp.Term') rp.Success' := by
  unfold aeRespV aeRespOf
  rw [sint_nat _ h]

theorem aeKindV_cases (rq : AppendEntriesRequest) : aeKindV rq = go!"append" ∨ aeKindV rq = go!"heartbeat" := by
  unfold aeKindV; split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `sim_sendAppend`'s protocol premise, with the sender among the servers (for the durable prefix's growth). -/
def SendAeA (i j : SID) (T prev pt : Nat) (ents : RLog) (lci : Nat) (σ : PState) : Prop :=
  i ∈ σ.srvs ∧ (j ∈ σ.srvs ∧ σ.leader T = some i ∧ AEok σ T prev pt ents lci ∧ lci ≤ (σ.srv i).dur.1)

theorem aStable_sendAe (i j : SID) (v : NodeV) (T prev pt : Nat) (ents : RLog) (lci : Nat) :
    AStableT i v (SendAeA i j T prev pt ents lci) := by
  intro σ σ' h hg _ _
  obtain ⟨hi, hj, hl, hae, hcd⟩ := h
  have hg' := hg
  obtain ⟨hs, _, hlg, _, _, _, _, _, _, _, hdur, _⟩ := hg
  exact ⟨by rw [hs]; exact hi, by rw [hs]; exact hj, hlg _ _ hl, AEok_growsH hg' hae,
    Nat.le_trans hcd (hdur i hi)⟩

theorem accOk_sendAe (cfg : HraftCheck.Config) (i j : SID) (v : NodeV) (kind : Str) (T prev pt : Nat) (ents : RLog)
    (lci : Nat) (hji : j ≠ i) (hk : kind = go!"append" ∨ kind = go!"heartbeat") :
    AccOk cfg i v (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))) v
      [.ready (nameOf i), .leader (nameOf i) T, .recd T lci] [.recd T lci] (SendAeA i j T prev pt ents lci) :=
  fun S σ V hS hP hR hi hV htok hA =>
    accOk_sendAppend simLaws.sendAppend cfg i j v kind T prev pt ents lci hji hk S σ V hS hP hR hi hV htok hA.2


/-- `SendAeA` survives the history's growth. -/
theorem SendAeA.growsH {i j : SID} {T prev pt : Nat} {ents : RLog} {lci : Nat} {σ σ' : PState}
    (h : SendAeA i j T prev pt ents lci σ) (hg : GrowsH σ σ') : SendAeA i j T prev pt ents lci σ' := by
  obtain ⟨hi, hj, hl, hae, hcd⟩ := h
  have hg' := hg
  obtain ⟨hs, _, hlg, _, _, _, _, _, _, _, hdur, _⟩ := hg
  exact ⟨by rw [hs]; exact hi, by rw [hs]; exact hj, hlg _ _ hl, AEok_growsH hg' hae,
    Nat.le_trans hcd (hdur i hi)⟩

/-! ### Why a sent commit index is accepted (helper mx)

`sim_sendAppend` takes the commit index `lci` recorded (`RecOk`: `0`, or `Tok.recd`), or a leader commit of a
term `T' ≤ T` (`LedOk`). From raft's provenance `cidxProvLe` (the transport's premise): `0`; a leader commit
(`cidxLead`), whose quorum's acks (`matchJ`'s, the responders' `respTok`) are tokens; a follower commit, learnt
from a request of a term `Tf ≤ T`, whose record at `Tf` (`Tok.reci`, minted by the follower's success reply:
`accOk_replyAppendOk`) is `AeFolH`'s. (The boot case is refuted: the tracer's `boot` hook is `False`.) -/

/-- The case of a sent commit index. -/
inductive AeWhy where
  /-- (helper fo) a follower commit, recorded at the term `Tf ≤ T` of its request (`Tok.reci Tf c'`, `lci ≤ c'`). -/
  | fol (Tf c' : Nat)
  | zeroC
  | led (T' : Nat) (Q : List (SID × Nat))

/-- The tokens of a case: the record, nothing, the quorum's acks. -/
def AeWhy.toks (i : SID) (T lci : Nat) : AeWhy → List Tok
  | .fol Tf c' => [.reci Tf c']
  | .zeroC => []
  | .led T' Q => Q.map (fun jm => .fact (ackFactOf jm.1 i T' jm.2))

/-- The protocol premise of a case. -/
def AeWhy.A (i : SID) (T lci : Nat) : AeWhy → PState → Prop
  | .fol Tf c' => fun _ => Tf ≤ T ∧ lci ≤ c'
  | .zeroC => fun _ => lci = 0
  | .led T' Q => fun σ => T' ≤ T ∧ Q ≠ [] ∧ LedA i T' lci Q σ

theorem AeWhy.A_growsH {i : SID} {T lci : Nat} {σ σ' : PState} (w : AeWhy) (h : w.A i T lci σ)
    (hg : GrowsH σ σ') : w.A i T lci σ' := by
  cases w with
  | fol Tf c' => exact h
  | zeroC => exact h
  | led T' Q => exact ⟨h.1, h.2.1, LedA.growsH h.2.2 hg⟩

/-- An ack's token says its leader's leadership is reported. -/
theorem ackTok_leader {S : State} {j i : SID} {T m : Nat} (h : TokOk S (.fact (ackFactOf j i T m))) :
    TokOk S (.leader (nameOf i) T) := by
  unfold TokOk at h
  simp only [ackFactOf] at h
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)] at h
  simp only [ite_true] at h
  exact h.1

/-- `LedOk` from a nonempty quorum's acks (the first ack gives the leadership). -/
theorem ledOk_acks {S : State} {σ : PState} {i : SID} {T c : Nat} {Q : List (SID × Nat)}
    (ht : ∀ jm ∈ Q, TokOk S (.fact (ackFactOf jm.1 i T jm.2))) (hQ : Q ≠ []) (hA : LedA i T c Q σ) :
    LedOk S σ i T c := by
  apply ledOk_of _ hA
  intro t ht'
  unfold ledToks at ht'
  rcases List.mem_cons.mp ht' with h | h
  · subst h
    obtain ⟨jm, Q', rfl⟩ := List.exists_cons_of_ne_nil hQ
    exact ackTok_leader (ht jm List.mem_cons_self)
  · obtain ⟨jm, hjm, rfl⟩ := List.mem_map.mp h
    exact ht jm hjm

/-- **rpc.send, an append or heartbeat, by the case of its commit index** (`sim_sendAppend.law`). -/
theorem accOk_sendAeW (cfg : HraftCheck.Config) (i j : SID) (v : NodeV) (kind : Str) (T prev pt : Nat)
    (ents : RLog) (lci : Nat) (w : AeWhy) (hji : j ≠ i) (hk : kind = go!"append" ∨ kind = go!"heartbeat") :
    AccOk cfg i v (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))) v
      (.ready (nameOf i) :: .leader (nameOf i) T :: w.toks i T lci) [.recd T lci, .term (nameOf i) T]
      (fun σ => SendAeA i j T prev pt ents lci σ ∧ w.A i T lci σ) := by
  intro S σ V hS hP hR hi hV htok hA
  subst hV
  obtain ⟨⟨-, hj, hl, hae, hcd⟩, hw⟩ := hA
  have hwt : ∀ t ∈ w.toks i T lci, TokOk S t :=
    fun t ht => htok t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
  have hwhy : S.over T = true ∨ RecOk S T lci ∨ ∃ T', T' ≤ T ∧ LedOk S σ i T' lci := by
    cases w with
    | fol Tf c' =>
      have h1 : RecI S Tf c' := hwt (.reci Tf c') (by simp [AeWhy.toks])
      have h2 : RecI S T lci := (h1.mono_t (by exact_mod_cast hw.1)).mono_c (by exact_mod_cast hw.2)
      exact Or.inr (Or.inl (RecI.recOk h2))
    | zeroC => exact Or.inr (Or.inl (Or.inl hw))
    | led T' Q =>
      refine Or.inr (Or.inr ⟨T', hw.1, ledOk_acks (fun jm hjm => hwt _ ?_) hw.2.1 hw.2.2⟩)
      exact List.mem_map.mpr ⟨jm, hjm, rfl⟩
  obtain ⟨S', hT, hS', hpost⟩ := simLaws.sendAppend cfg S σ V i j kind T prev pt ents lci hS hP hi
    (htok (.ready (nameOf i)) (by simp)) hj hji hk (htok (.leader (nameOf i) T) (by simp)) hl hae hcd hwhy
  refine ⟨S', hT, by rw [HraftAnt.upd_self]; exact hS', ?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with ht | ht
  · subst ht
    rcases hpost with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (RecOk.recI h1)
  · -- (helper af) the sender's term token: it leads `T`, so its term, the view's, reached `T`
    rw [List.mem_singleton] at ht
    subst ht
    obtain ⟨k, hN, -, -, hposi⟩ := hS'.node hi
    simp only [TokOk]
    rw [hposi, get!_of hN.2.2.1]
    have h1 := github_com.hashicorp.raft.proto.leader_le_term hP hl
    have h2 := (hS'.term i hi).1
    have h3 := hS'.com.curTerm i hi
    omega

theorem aStable_sendAeW (i j : SID) (v : NodeV) (T prev pt : Nat) (ents : RLog) (lci : Nat) (w : AeWhy) :
    AStableT i v (fun σ => SendAeA i j T prev pt ents lci σ ∧ w.A i T lci σ) :=
  fun _ _ h hg _ _ => ⟨SendAeA.growsH h.1 hg, w.A_growsH h.2 hg⟩

/-- A nodup list but one element. -/
theorem length_le_filter_ne (Q : List SID) (i : SID) (h : Q.Nodup) :
    Q.length ≤ (Q.filter (fun x => x ≠ i)).length + 1 := by
  induction Q with
  | nil => simp
  | cons j Q ih =>
    rw [List.nodup_cons] at h
    by_cases hji : j = i
    · subst hji
      have : Q.filter (fun x => x ≠ j) = Q :=
        List.filter_eq_self.2 (fun x hx => by simp only [ne_eq, decide_eq_true_eq]; exact fun e => h.1 (e ▸ hx))
      rw [List.filter_cons_of_neg (by simp), this, List.length_cons]
      omega
    · have := ih h.2
      rw [List.filter_cons_of_pos (by simpa using hji), List.length_cons, List.length_cons]
      omega

end pure

/-! ## The hypothesis -/

section hyp
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **(hypothesis, helpers mx, fo) The record of a follower commit index the leader `i` of `T` sends** (`cidxFolAt`:
`i` set it as a follower answering an AppendEntries of `Tf ≤ T`, before leading `T`): the commit recorded at `Tf`,
`Tok.reci Tf c'` with `lci ≤ c'`. What mints it is the follower's success reply to that request
(`accOk_replyAppendOk`: the view's term is `Tf` there, and `Sim`'s `cidxRec` records the node's commit index at its
term), reported with a commit `c' ≥ lci` before `i` could lead (every write flushes the reply); what is left is to
carry that token from the reply to the send (the request in flight, `rx`: notes §8, "Helper fo"). -/
def AeFolH (ac : AntCtx GF) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(□ ∀ (T Tf lci : Nat), gprot.leaderIs ac.γg T i -∗ ⌜Tf ≤ T⌝ -∗ gprot.durLb ac.γg i lci -∗
    cidxFolAt ac.γg rc i Tf lci -∗ |={⊤}=> ∃ c' : Nat, ⌜lci ≤ c'⌝ ∗ tokF ac.γ (.reci (Tf : Int) (c' : Int)))

instance AeFolH_persistent ac rc i : Persistent (AeFolH (GF := GF) ac rc i) := by unfold AeFolH; infer_instance


/-- (helper mx) A list's tokens, two lists'. -/
theorem tokSet_app (γ : AntNames) (l1 l2 : List Tok) :
    tokSet (GF := GF) γ l1 ∗ tokSet γ l2 ⊢ tokSet γ (l1 ++ l2) := by
  unfold tokSet
  iintro ⟨#H1, #H2⟩ !> %t %ht
  rcases List.mem_append.mp ht with h | h
  · iapply H1; ipureintro; exact h
  · iapply H2; ipureintro; exact h

/-- (helper mx) **A leader commit's quorum, as ack tokens**: with the tracer's response hook and `noSnap`, each
member of `ledCommit`'s quorum but the leader acknowledged at least `c`, by its success response (`matchJ`'s
second case; its install case needs a snapshot, its first is the leader). -/
theorem matchJ_acks (γ : AntNames) (γg : gprot.GNames) (rc : RCtx GF) (i : SID) (T c : Nat)
    (hresp : ∀ j m ok rt, rc.hk.net.resp j m ok rt = respTok γ j m ok) (hns : rc.hk.noSnap = true) :
    ∀ Q : List SID, ([∗list] j ∈ Q, ∃ m : Nat, ⌜c ≤ m⌝ ∗ matchJ γg rc i j T m) ⊢
      ∃ Q' : List (SID × Nat), ⌜Q'.map Prod.fst = Q.filter (fun x => x ≠ i) ∧ ∀ jm ∈ Q', c ≤ jm.2⌝ ∗
        tokSet γ (Q'.map (fun jm => Tok.fact (ackFactOf jm.1 i T jm.2)))
  | [] => by
    iintro -
    iexists []
    isplitr; · ipureintro; simp
    iapply tokSet_sub γ [] _ (by simp)
    iapply tokSet_nil
  | j :: Q => by
    refine BigSepL.bigSepL_cons.1.trans ?_
    iintro ⟨⟨%m, %hm, #Hj⟩, H⟩
    ihave ⟨%Q', %hQ', #Hts⟩ := matchJ_acks γ γg rc i T c hresp hns Q $$ H
    by_cases hji : j = i
    · iexists Q'
      isplitr
      · ipureintro; exact ⟨by simp [hji, hQ'.1], hQ'.2⟩
      iexact Hts
    · unfold matchJ
      icases Hj with (⟨%h, -⟩ | ⟨-, %prev, %pt, %ents, %lci, %rt, %hm', #Hr⟩ | ⟨%h, -⟩)
      · exact absurd h hji
      · subst hm'
        iexists (j, prev + ents.length) :: Q'
        isplitr
        · ipureintro
          refine ⟨by simp [hji, hQ'.1], fun jm hjm => ?_⟩
          rcases List.mem_cons.mp hjm with e | e
          · subst e; exact hm
          · exact hQ'.2 jm e
        iapply tokSet_sub γ (Tok.fact (ackFactOf j i T (prev + ents.length)) ::
          Q'.map (fun jm => Tok.fact (ackFactOf jm.1 i T jm.2))) _ (by intro t ht; simpa using ht)
        iapply tokSet_cons
        iframe Hts
        have hr : rc.hk.net.resp j (.ae i T prev pt ents lci) true rt ⊢
            tokF γ (.fact (ackFactOf j i T (prev + ents.length))) := by
          rw [hresp]; simp only [respTok]; exact .rfl
        iapply hr
        iexact Hr
      · rw [hns] at h; cases h

theorem antWa_ae_ack (γ : AntNames) (γg : gprot.GNames) (j i : SID) (T prev pt : Nat) (ents : RLog) (lci rt : Nat) :
    (∃ γo : SpscNames, (antWa (GF := GF) γ γg j).resp (.ae i T prev pt ents lci) γo true rt) ⊢
      tokF γ (.fact (ackFactOf j i T (prev + ents.length))) := by
  simp only [antWa, antWaResp, respTok]
  iintro ⟨%γo, H⟩
  iexact H

end hyp

/-! ## The law -/

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- (helper mx) **The case of a sent commit index, from its provenance** (`cidxProvLe`, raft's transport premise):
`0` (`zeroC`); a leader commit of `T' ≤ T` (`led`: the quorum's acks, `matchJ_acks`, against a state later than `σ1`,
`gprot.ledCommit_get`; the quorum but the leader is not empty, with at least two servers); a follower commit (`fol`,
`AeFolH`); a commit index restored at boot is refuted (the tracer's `boot` hook, `hboot`). -/
theorem ant_aeWhy (ac : AntCtx GF) (rc : RCtx GF) (i : SID) (T lci : Nat) (σ1 : PState)
    (hresp : ∀ j m ok rt, rc.hk.net.resp j m ok rt = respTok ac.γ j m ok) (hns : rc.hk.noSnap = true)
    (hboot : ∀ c, rc.hk.commit.boot c ⊢ iprop(False)) (hn : 2 ≤ ac.γg.srvs.length) :
    gprot.Inv ac.γg ∗ gprot.psLb ac.γg σ1 ∗ AeFolH ac rc i ∗ gprot.leaderIs ac.γg T i ∗
        cidxProvLe ac.γg rc i T lci ⊢
      |={⊤}=> ∃ (w : AeWhy) (σ2 : PState), ⌜GrowsH σ1 σ2 ∧ w.A i T lci σ2⌝ ∗ tokSet ac.γ (w.toks i T lci) ∗
        gprot.psLb ac.γg σ2 := by
  iintro ⟨#Hg, #H1, #Hfol, #Hl, #Hc⟩
  iunfold cidxProvLe at Hc
  icases Hc with (%h0 | ⟨#Hd, (⟨%T', %hT', #Hld⟩ | ⟨%Tf, %hTf, #Hf⟩ | #Hb)⟩)
  · -- `0`
    iexists AeWhy.zeroC, σ1
    imodintro
    iframe H1
    isplitr; · ipureintro; exact ⟨GrowsH.refl σ1, h0⟩
    iapply tokSet_sub ac.γ [] _ (by simp [AeWhy.toks])
    iapply tokSet_nil
  · -- a leader commit of `T' ≤ T`
    iunfold cidxLead at Hld
    icases Hld with ⟨%n0, #HlT, #Hn0, %hn0, ⟨%k, %p, %hk, #Hcm⟩, #HlC, -⟩
    iunfold ledCommit at HlC
    icases HlC with ⟨%p', %e, %Q, #Hll, %hQ, #HQ⟩
    have hresp' := hresp
    ihave ⟨%Q', %hQ', #Hts⟩ := matchJ_acks ac.γ ac.γg rc i T' lci hresp' hns Q $$ HQ
    imod gprot.ledCommit_get ac.γg ⊤ CoPset.subseteq_top σ1 i T' lci n0 k p p' e Q hn0 hQ.1 hQ.2 ac.fixed
      $$ [Hg H1 HlT Hn0 Hcm Hll] with ⟨%σ2, %hσ, #H2⟩
    · iframe Hg H1 HlT Hn0 Hcm Hll
    obtain ⟨hg, hgr, hl, hlen0, hcm, hQsrv, hQlen⟩ := hσ
    have hnd : Q.Nodup := hQ.2.1
    have hsrvs : σ2.srvs = ac.γg.srvs := hg.2.1
    have hle := length_le_filter_ne Q i hnd
    have hlen' : (Q'.map Prod.fst).length = (Q.filter (fun x => x ≠ i)).length := by rw [hQ'.1]
    rw [List.length_map] at hlen'
    have hQne : Q' ≠ [] := by
      intro e; rw [e, List.length_nil] at hlen'
      rw [hsrvs] at hQlen; omega
    have hA : LedA i T' lci Q' σ2 := by
      refine ⟨hl, hlen0, ⟨k, p, hk, hcm⟩, ?_, fun jm hjm => ?_, by omega⟩
      · rw [hQ'.1]; exact hnd.filter _
      · have hm : jm.1 ∈ Q.filter (fun x => x ≠ i) := by
          rw [← hQ'.1]; exact List.mem_map_of_mem hjm
        rw [List.mem_filter] at hm
        exact ⟨hQsrv _ hm.1, by simpa using hm.2, hQ'.2 jm hjm⟩
    iexists AeWhy.led T' Q', σ2
    imodintro
    iframe H2
    isplitr; · ipureintro; exact ⟨hgr, hT', hQne, hA⟩
    have hsub : tokSet (GF := GF) ac.γ (Q'.map (fun jm => Tok.fact (ackFactOf jm.1 i T' jm.2))) ⊢
        tokSet ac.γ (AeWhy.toks i T lci (AeWhy.led T' Q')) := .rfl
    iapply hsub
    iexact Hts
  · -- a follower commit of a request of `Tf ≤ T`: `AeFolH`
    iunfold AeFolH at Hfol
    imod Hfol $$ %T %Tf %lci Hl %hTf Hd Hf with ⟨%c', %hc', #Ht⟩
    iexists AeWhy.fol Tf c', σ1
    imodintro
    iframe H1
    isplitr; · ipureintro; exact ⟨GrowsH.refl σ1, hTf, hc'⟩
    iapply tokSet_sub ac.γ [Tok.reci (Tf : Int) (c' : Int)] _ (by simp [AeWhy.toks])
    iapply tokSet_one; iexact Ht
  · -- restored at boot: none
    iexfalso
    iapply hboot lci $$ Hb

/-- **An AppendEntries' `rpc.send`** (`aeLaw`'s first part; `sim_sendAppend`), over raft's `led` (helper af). -/
theorem ant_aeSend (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg)
    (hi : tc.i = i) (hresp : ∀ j m ok rt, tc.rc.hk.net.resp j m ok rt = respTok ac.γ j m ok)
    (hns : tc.rc.hk.noSnap = true) (hboot : ∀ c, tc.rc.hk.commit.boot c ⊢ iprop(False))
    (hn : 2 ≤ ac.γg.srvs.length) (hled : ∀ T : Nat, tc.rc.hk.elect.led i T = tokF ac.γ (.leader (nameOf i) (T : Int))) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ AeFolH ac tc.rc i ⊢
      □ ∀ (j : SID) (rq : AppendEntriesRequest) (snd : SID)
          (T prev pt : Nat) (ents : RLog) (lci : Nat) (ss : Snap) (r : Nat),
        gprot.isSrv tc.γ j -∗
        aeReq tc.γ rq snd T prev pt ents lci ss -∗ aePrev tc.γ tc.rc.hk.noSnap j T prev ents lci -∗
        aeOwnP tc snd j T lci -∗ emitStep tc.sc (evSendV (aeKindV rq) (nameV j) (aeReqV rq ents)) r
          (fun r' => iprop(tc.sc.R r' ∗ (antWa ac.γ ac.γg j).req (.ae snd T prev pt ents lci))) := by
  rw [hsc, hγ, antSCV_R]
  iintro #⟨Hinv, Hg, Hrd, HF⟩ !> %j %rq %snd %T %prev %pt %ents %lci %ss %r #Hj #Hrq #Hpv #Hown
  iunfold aeOwnP at Hown
  icases Hown with ⟨%hown, #Hl, #Hcp, #Hld⟩
  -- (helper af) the leader report's token at `T`: raft's `led` (the tracer's leader report, design F)
  ihave #Htl : tokF ac.γ (.leader (nameOf i) (T : Int)) $$ []
  · rw [← hled T, ← hi]; iexact Hld
  rw [hi] at hown
  rw [hγ, hi, hns]
  iapply emitStep_preI _ _ _ _
    iprop(⌜j.length ≤ 64 ∧ logN (HraftTrace.entsOf ents) ≤ 9 + 1072 * 64 ∧ (snd = i ∧ j ≠ i) ∧
        (uint.nat rq.Term' = T ∧ uint.nat rq.PrevLogEntry' = prev ∧ uint.nat rq.PrevLogTerm' = pt ∧
          uint.nat rq.LeaderCommitIndex' = lci)⌝ ∗
      tokF ac.γ (.leader (nameOf i) (T : Int)) ∗
      ∃ (w : AeWhy) (σ1 : PState), ⌜(SendAeA i j T prev pt ents lci σ1 ∧ w.A i T lci σ1) ∧
        gprot.AeBnd T prev pt ents lci⌝ ∗ tokSet ac.γ (w.toks i T lci) ∗ gprot.psLb ac.γg σ1)
  isplitl
  · imod isSrv_len ac hsz j $$ [Hg Hj] with %h1
    · iframe Hg Hj
    imod aeReq_len ac hsz rq snd T prev pt ents lci ss $$ [Hg Hrq] with %h2
    · iframe Hg Hrq
    ihave #Hrq' := Hrq
    iunfold aeReq at Hrq'
    icases Hrq' with ⟨%h4, -, -, -, #Hv, -⟩
    ihave #Hd : iprop(⌜lci = 0⌝ ∨ gprot.durLb ac.γg i lci) $$ []
    · ihave #Hcp' := Hcp
      iunfold cidxProvLe at Hcp'
      icases Hcp' with (%h0 | ⟨#Hd, -⟩)
      · ileft; ipureintro; exact h0
      · iright; iexact Hd
    imod gprot.aeValid_get_send ac.γg ⊤ CoPset.subseteq_top T prev pt ents lci i j lci $$ [Hg Hv Hl Hj Hd]
      with ⟨%σ1, %hσ, #Hlb⟩
    · iframe Hg Hv Hl Hj Hd
    obtain ⟨-, hae, hb, hl, hi, hj, hd⟩ := hσ
    imod ant_aeWhy ac tc.rc i T lci σ1 hresp hns hboot hn $$ [Hg Hlb HF Hl Hcp] with ⟨%w, %σ2, %hw, #Hw, #Hlb2⟩
    · iframe Hg Hlb HF Hl Hcp
    imodintro
    iframe Htl
    isplitr
    · ipureintro; exact ⟨h1, h2, hown, h4⟩
    iexists w, σ2
    iframe Hw Hlb2
    ipureintro; exact ⟨⟨SendAeA.growsH ⟨hi, hj, hl, hae, hd⟩ hw.1, hw.2⟩, hb⟩
  iintro ⟨%h, #Htl', %w, %σ1, %hA, #Htw, #Hlb⟩
  obtain ⟨h1, h2, ⟨hsi, hji⟩, hf⟩ := h
  obtain ⟨hA, hb⟩ := hA
  subst snd
  have hkd := aeKindV_cases rq
  have hfit := repFits_send (antSCV ac γa γr k i) (r + 1) (aeKindV rq) (nameV j) (aeReqV rq ents)
    (antSCV_name ac hsz γa γr k i hik) (aeKindV_len rq) (by have := nameV_len j; omega) h2
  have hev : evSendV (aeKindV rq) (nameV j) (aeReqV rq ents) =
      evSend (aeKindV rq) (nameOf j) (aeReqOf T prev pt ents lci) := by
    rw [aeReqV_eq rq ents T prev pt lci hf hb]; rfl
  rw [hev] at hfit ⊢
  iapply antV_keep ac hL hE' γa γr k i hik hk _ (by show go!"rpc.send" ≠ go!"boot"; decide)
    (.ready (nameOf i) :: .leader (nameOf i) T :: w.toks i T lci) [.recd T lci, .term (nameOf i) T]
    (fun σ => SendAeA i j T prev pt ents lci σ ∧ w.A i T lci σ)
    (none, true, some (j, aeFact i j T prev pt ents lci))
    (fun v => (accOk_sendAeW ac.cfg i j v (aeKindV rq) T prev pt ents lci w hji hkd).c _)
    (fun v => aStable_sendAeW i j v T prev pt ents lci w)
    (cpOk_send (sendsAE_send i j (aeKindV rq) hkd T prev pt ents lci))
    iprop(tokF ac.γ (.ready (nameOf i)) ∗ tokF ac.γ (.leader (nameOf i) (T : Int)) ∗
      tokSet ac.γ (w.toks i T lci) ∗ gprot.psLb ac.γg σ1 ∗ gprot.leaderIs ac.γg T i ∗
      aePrev ac.γg true j T prev ents lci)
    ((antWa ac.γ ac.γg j).req (.ae i T prev pt ents lci))
    (by iintro ⟨#Hrd, #Htl, #Htr, #Hlb, #Hli, #Hpv⟩
        imodintro
        iexists σ1
        iframe Hlb
        isplitr
        · ipureintro; exact hA
        isplitr
        · iapply tokSet_cons; iframe Hrd; iapply tokSet_cons; iframe Htl; iexact Htr
        isplitr
        · simp only [cpTkO]; itrivial
        iintro #Hnt Hout
        ihave #Htt : tokF ac.γ (.term (nameOf i) (T : Int)) $$ []
        · iunfold tokSet at Hnt; iapply Hnt; ipureintro; simp
        simp only [antWa, antWaReq]
        iframe Htt Htl
        isplitl
        · iapply cpOut_send $$ Hout
        isplitr
        · ipureintro; exact hsz.2.1 i (List.mem_of_getElem? hik)
        unfold antWaAe
        iframe Htl Hli Hpv
        ipureintro; exact fun h => hji h.symm)
    r hfit
  iframe Hinv Hg Hrd Htl Htw Hlb Hl Hpv
  iintro %r' HR Ha
  imodintro
  iframe HR Ha

/-- **An AppendEntries' `rpc.return`** (`aeLaw`'s second part): refused, `sim_returnFree`; succeeded,
`sim_returnAppend` (the responder's ack, in the wire's response, and the sender's leadership, raft's `led`), at hooks
whose network part is the tracer's and whose `noSnap` is the wire's. -/
theorem ant_aeReturn (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg)
    (req flight : SID → NetMsg → IProp GF) (done : SID → NetMsg → SpscNames → Bool → Nat → IProp GF)
    {chan : SID → NetMsg → SpscNames → IProp GF} {tie tieC : SID → GName → IProp GF}
    (hnet : tc.rc.hk.net = (tracerHooks ac.γ req flight done chan tie tieC).net) (hns : tc.rc.hk.noSnap = true)
    (hi : tc.i = i) (hled : ∀ T : Nat, tc.rc.hk.elect.led i T = tokF ac.γ (.leader (nameOf i) (T : Int))) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ⊢
      □ ∀ (j : SID) (rq : AppendEntriesRequest) (snd : SID)
          (T prev pt : Nat) (ents : RLog) (lci : Nat) (ss : Snap) (rp : AppendEntriesResponse),
        gprot.isSrv tc.γ j -∗
        aeReq tc.γ rq snd T prev pt ents lci ss -∗ aeOwnP tc snd j T lci -∗
        aeResp tc.γ rp j T (prev + ents.length) (isHb prev ents lci) ss -∗
        (∃ γo : SpscNames, (antWa ac.γ ac.γg j).resp (.ae snd T prev pt ents lci) γo rp.Success' (uint.nat rp.Term')) -∗
        aeFail tc.γ (antWa (GF := GF) ac.γ ac.γg j).ns rp j T prev (isHb prev ents lci) -∗ ∀ r : Nat,
        emitStep tc.sc (evReturnV (aeKindV rq) (nameV j) (aeReqV rq ents) (aeRespV rp)) r
          (fun r' => iprop(tc.sc.R r' ∗ respAnn tc.rc.hk j (.ae snd T prev pt ents lci) rp.Success' (uint.nat rp.Term') ∗
            aeFail tc.γ tc.rc.hk.noSnap rp j T prev (isHb prev ents lci))) := by
  have hwr := antWa_resp ac.γ ac.γg tc.rc.hk req flight done hnet
  have hns' : ∀ j, (antWa (GF := GF) ac.γ ac.γg j).ns = true := fun _ => rfl
  rw [hns]
  simp only [hns']
  rw [hsc, hγ, antSCV_R]
  iintro #⟨Hinv, Hg, Hrd⟩ !> %j %rq %snd %T %prev %pt %ents %lci %ss %rp #Hj #Hrq #Hown #Hrp #Hw #Hfl %r
  iunfold aeOwnP at Hown
  icases Hown with ⟨%hown, #Hl, #Hcp, #Hld⟩
  ihave #Htl : tokF ac.γ (.leader (nameOf i) (T : Int)) $$ []
  · rw [← hled T, ← hi]; iexact Hld
  rw [hi] at hown
  rw [hγ, hi]
  iapply emitStep_pre _ _ _ _ (j.length ≤ 64 ∧ logN (HraftTrace.entsOf ents) ≤ 9 + 1072 * 64 ∧
    uint.nat rp.Term' < 2 ^ 63)
  isplitl
  · imod isSrv_len ac hsz j $$ [Hg Hj] with %h1
    · iframe Hg Hj
    imod aeReq_len ac hsz rq snd T prev pt ents lci ss $$ [Hg Hrq] with %h2
    · iframe Hg Hrq
    ihave #Hrp' := Hrp
    iunfold aeResp at Hrp'
    icases Hrp' with ⟨#Hto, -⟩
    imod gprot.termOk_lt ac.γg ⊤ (fun _ _ => CoPset.mem_full) (uint.nat rp.Term') $$ [Hg Hto] with %h3
    · iframe Hg Hto
    imodintro; ipureintro; exact ⟨h1, h2, by omega⟩
  iintro %h
  obtain ⟨h1, h2, h3⟩ := h
  have hkd := aeKindV_cases rq
  have hfit := repFits_ret (antSCV ac γa γr k i) (r + 1) (aeKindV rq) (nameV j) (aeReqV rq ents) (aeRespV rp)
    (antSCV_name ac hsz γa γr k i hik) (aeKindV_len rq) (by have := nameV_len j; omega) h2
  revert hfit
  cases hs : rp.Success' <;> intro hfit
  · -- refused: unguarded
    have hev : evReturnV (aeKindV rq) (nameV j) (aeReqV rq ents) (aeRespV rp) =
        evReturn (aeKindV rq) (nameOf j) (aeReqV rq ents) (aeRespOf (uint.nat rp.Term') false) := by
      rw [aeRespV_eq rp h3, hs]; rfl
    rw [hev] at hfit ⊢
    iapply antV_keepFree ac hL hE' γa γr k i hik hk _ (by show go!"rpc.return" ≠ go!"boot"; decide)
      (fun v => accOk_returnFree simLaws.returnFree ac.cfg i v _ _ _ _
        (Or.inr (Or.inr (Or.inr ⟨hkd, _, rfl⟩))))
      (cpOk_none (by show aeKindV rq ≠ go!"snapshot"; exact aeKindV_ne rq)
        (by show (go!"rpc.return" : Str) ≠ go!"rpc.send"; decide)
        (by show (go!"rpc.return" : Str) ≠ go!"rpc.reply"; decide))
      iprop((∃ γo : SpscNames, (antWa ac.γ ac.γg j).resp (.ae snd T prev pt ents lci) γo false (uint.nat rp.Term')) ∗
        aeFail ac.γg true rp j T prev (isHb prev ents lci))
      iprop(respAnn tc.rc.hk j (.ae snd T prev pt ents lci) false (uint.nat rp.Term') ∗
        aeFail ac.γg true rp j T prev (isHb prev ents lci))
      (by iintro ⟨H, Hf⟩; imodintro; iframe Hf; iapply hwr; iexact H) r hfit
    iframe Hinv Hg Hrd Hfl
    isplitr
    · iexact Hw
    iintro %r' HR Ha
    imodintro
    icases Ha with ⟨Ha1, Ha2⟩
    iframe HR Ha1
  · -- succeeded: the responder's ack and the sender's leadership
    iapply emitStep_preI _ _ _ _
      iprop(⌜snd = i ∧ gprot.AeBnd T prev pt ents lci ∧
          (uint.nat rq.Term' = T ∧ uint.nat rq.PrevLogEntry' = prev ∧ uint.nat rq.PrevLogTerm' = pt ∧
            uint.nat rq.LeaderCommitIndex' = lci)⌝ ∗
        tokF ac.γ (.leader (nameOf i) (T : Int)))
    isplitl
    · ihave #Hrq' := Hrq
      iunfold aeReq at Hrq'
      icases Hrq' with ⟨%h5, -, -, -, #Hv, -⟩
      imod gprot.aeValid_get ac.γg ⊤ CoPset.subseteq_top T prev pt ents lci $$ [Hg Hv] with ⟨%σ1, %hσ, -⟩
      · iframe Hg Hv
      imodintro
      iframe Htl
      ipureintro; exact ⟨hown.1, hσ.2.2, h5⟩
    iintro ⟨%h, #Htl⟩
    obtain ⟨hsi, hb, hf⟩ := h
    subst snd
    have hev : evReturnV (aeKindV rq) (nameV j) (aeReqV rq ents) (aeRespV rp) =
        evReturn (aeKindV rq) (nameOf j) (aeReqOf T prev pt ents lci) (aeRespOf (uint.nat rp.Term') true) := by
      rw [aeRespV_eq rp h3, hs, aeReqV_eq rq ents T prev pt lci hf hb]; rfl
    rw [hev] at hfit ⊢
    iapply antV_keepT ac hL hE' γa γr k i hik hk _ (by show go!"rpc.return" ≠ go!"boot"; decide)
      [.fact (ackFactOf j i T (prev + ents.length)), .leader (nameOf i) T] [] (fun σ => j ∈ σ.srvs)
      (fun v => accOk_returnAppend simLaws.returnAppend ac.cfg i j v (aeKindV rq) T prev pt ents lci
        (uint.nat rp.Term') hkd)
      (fun v => aStableT_srv i j v)
      (cpOk_none (by show aeKindV rq ≠ go!"snapshot"; exact aeKindV_ne rq)
        (by show (go!"rpc.return" : Str) ≠ go!"rpc.send"; decide)
        (by show (go!"rpc.return" : Str) ≠ go!"rpc.reply"; decide))
      iprop(gprot.Inv ac.γg ∗ gprot.isSrv ac.γg j ∗ tokF ac.γ (.leader (nameOf i) (T : Int)) ∗
        (∃ γo : SpscNames, (antWa ac.γ ac.γg j).resp (.ae i T prev pt ents lci) γo true (uint.nat rp.Term')))
      iprop((∃ γo : SpscNames, (antWa ac.γ ac.γg j).resp (.ae i T prev pt ents lci) γo true (uint.nat rp.Term')) ∗
        aeFail ac.γg true rp j T prev (isHb prev ents lci))
      iprop(respAnn tc.rc.hk j (.ae i T prev pt ents lci) true (uint.nat rp.Term') ∗
        aeFail ac.γg true rp j T prev (isHb prev ents lci))
      (by iintro ⟨#Hg, #Hj, #Htl, #Hw⟩
          imod psLb_srv ac.γg j $$ [Hg Hj] with ⟨%σ1, %hj, #Hlb⟩
          · iframe Hg Hj
          imodintro; iexists σ1; iframe Hlb
          isplitr
          · ipureintro; exact hj
          iapply tokSet_cons
          isplitr
          · iapply antWa_ae_ack; iexact Hw
          iapply tokSet_one; iexact Htl)
      (by iintro ⟨-, H, Hf⟩; imodintro; iframe Hf; iapply hwr; iexact H) r hfit
    iframe Hinv Hg Hrd Hj Htl Hfl
    isplitr
    · iexact Hw
    isplitr
    · iexact Hw
    iintro %r' HR Ha
    imodintro
    icases Ha with ⟨Ha1, Ha2⟩
    iframe HR Ha1

/-- **The deployment's `aeLaw`** (over the wire `antWa`): its send (raft's `led`, the term token minted; the commit index's
case, `ant_aeWhy`, with `AeFolH` for a follower commit) and return (`led`) and fail. -/
theorem ant_aeLaw (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg)
    (req flight : SID → NetMsg → IProp GF) (done : SID → NetMsg → SpscNames → Bool → Nat → IProp GF)
    {chan : SID → NetMsg → SpscNames → IProp GF} {tie tieC : SID → GName → IProp GF}
    (hnet : tc.rc.hk.net = (tracerHooks ac.γ req flight done chan tie tieC).net) (hns : tc.rc.hk.noSnap = true)
    (hi : tc.i = i) (hboot : ∀ c, tc.rc.hk.commit.boot c ⊢ iprop(False)) (hn : 2 ≤ ac.γg.srvs.length)
    (hled : ∀ T : Nat, tc.rc.hk.elect.led i T = tokF ac.γ (.leader (nameOf i) (T : Int))) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ AeFolH ac tc.rc i ⊢
      aeLaw tc (antWa ac.γ ac.γg) := by
  have hresp : ∀ j m ok rt, tc.rc.hk.net.resp j m ok rt = respTok ac.γ j m ok := by
    intro j m ok rt; rw [hnet]; rfl
  iintro #⟨Hinv, Hg, Hrd, Hfo⟩
  ihave ⟨#Hf, -, -, -⟩ := ant_failLawsV ac hL hE' γa γr k i hik hk hsz tc hsc hγ $$ [Hinv Hg Hrd]
  · iframe Hinv Hg Hrd
  ihave #H1 := ant_aeSend ac hL hE' γa γr k i hik hk hsz tc hsc hγ hi hresp hns hboot hn hled $$ [Hinv Hg Hrd Hfo]
  · iframe Hinv Hg Hrd Hfo
  ihave #H2 := ant_aeReturn ac hL hE' γa γr k i hik hk hsz tc hsc hγ req flight done hnet hns hi hled $$ [Hinv Hg Hrd]
  · iframe Hinv Hg Hrd
  unfold aeLaw
  iframe H1 H2 Hf

end laws

end HraftAnt
end EtcdGrove
end Perennial
