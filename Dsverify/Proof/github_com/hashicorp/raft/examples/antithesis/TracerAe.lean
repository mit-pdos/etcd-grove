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

What raft does not export yet is one hypothesis, `AeSendH` (as helper sr's `TnSendH`), per node `i`: a request it
sends is its own (`snd = i`, to another server), `i` the protocol's leader of `T` and a server, the tracer holds
`i`'s reported leadership of `T` (`Tok.leader`, helper la's `LeadAcc` route: the leader report precedes every
replication of `T`), its term token, the commit index's record (`Tok.recd T lci`: `sim_sendAppend`'s `RecOk` or the
term over) and the commit index within `i`'s durable prefix (`durLb`, raft's `cidxProv`). Notes §8, "Helper ae", say
what each needs.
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

end pure

/-! ## The hypothesis -/

section hyp
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **(hypothesis) The tracer's tokens for an AppendEntries the node `i` sends** as the leader of `T` with the
commit index `lci` (raft's premise `aeOwnP`: the request its own, `leaderIs`, `lci`'s provenance `cidxProv`): `i`'s
leadership of `T` reported (`Tok.leader`: helper la's route, a hook carrying the leader report's token to the
replication; **as stated it is false between the election and the leader report**, when no request is sent:
the hook will replace `leaderIs` here), its term token, and the commit's record (`Tok.recd T lci`, from `lci`'s
provenance: notes §8, "Helper ae"). -/
def AeSendH (ac : AntCtx GF) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(□ ∀ (T lci : Nat), gprot.leaderIs ac.γg T i -∗ cidxProv ac.γg rc i lci -∗
    |={⊤}=> tokF ac.γ (.leader (nameOf i) (T : Int)) ∗ tokF ac.γ (.term (nameOf i) (T : Int)) ∗
      tokF ac.γ (.recd (T : Int) (lci : Int)))

instance AeSendH_persistent ac rc i : Persistent (AeSendH (GF := GF) ac rc i) := by unfold AeSendH; infer_instance

theorem antWa_ae_ack (γ : AntNames) (j i : SID) (T prev pt : Nat) (ents : RLog) (lci rt : Nat) :
    (antWa (GF := GF) γ j).resp (.ae i T prev pt ents lci) true rt ⊢
      tokF γ (.fact (ackFactOf j i T (prev + ents.length))) := by
  simp only [antWa, antWaResp, respTok]
  iintro H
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

/-- **An AppendEntries' `rpc.send`** (`aeLaw`'s first part; `sim_sendAppend`), over `AeSendH`. -/
theorem ant_aeSend (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg)
    (hi : tc.i = i) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ AeSendH ac tc.rc i ⊢
      □ ∀ (j : SID) (rq : AppendEntriesRequest) (snd : SID)
          (T prev pt : Nat) (ents : RLog) (lci : Nat) (ss : Snap) (r : Nat),
        gprot.isSrv tc.γ j -∗
        aeReq tc.γ rq snd T prev pt ents lci ss -∗ aePrev tc.γ tc.rc.hk.noSnap j T prev ents lci -∗
        aeOwnP tc snd j T lci -∗ emitStep tc.sc (evSendV (aeKindV rq) (nameV j) (aeReqV rq ents)) r
          (fun r' => iprop(tc.sc.R r' ∗ (antWa ac.γ j).req (.ae snd T prev pt ents lci))) := by
  rw [hsc, hγ, antSCV_R]
  iintro #⟨Hinv, Hg, Hrd, HH⟩ !> %j %rq %snd %T %prev %pt %ents %lci %ss %r #Hj #Hrq - #Hown
  iunfold aeOwnP at Hown
  icases Hown with ⟨%hown, #Hl, #Hcp⟩
  rw [hi] at hown
  rw [hγ, hi]
  iapply emitStep_preI _ _ _ _
    iprop(⌜j.length ≤ 64 ∧ logN (HraftTrace.entsOf ents) ≤ 9 + 1072 * 64 ∧ (snd = i ∧ j ≠ i) ∧
        (uint.nat rq.Term' = T ∧ uint.nat rq.PrevLogEntry' = prev ∧ uint.nat rq.PrevLogTerm' = pt ∧
          uint.nat rq.LeaderCommitIndex' = lci)⌝ ∗
      tokF ac.γ (.leader (nameOf i) (T : Int)) ∗ tokF ac.γ (.term (nameOf i) (T : Int)) ∗
      tokF ac.γ (.recd (T : Int) (lci : Int)) ∗
      ∃ σ1 : PState, ⌜SendAeA i j T prev pt ents lci σ1 ∧ gprot.AeBnd T prev pt ents lci⌝ ∗ gprot.psLb ac.γg σ1)
  isplitl
  · imod isSrv_len ac hsz j $$ [Hg Hj] with %h1
    · iframe Hg Hj
    imod aeReq_len ac hsz rq snd T prev pt ents lci ss $$ [Hg Hrq] with %h2
    · iframe Hg Hrq
    iunfold AeSendH at HH
    imod HH $$ Hl Hcp with ⟨#Htl, #Htt, #Htr⟩
    ihave #Hrq' := Hrq
    iunfold aeReq at Hrq'
    icases Hrq' with ⟨%h4, -, -, -, #Hv, -⟩
    ihave #Hd : iprop(⌜lci = 0⌝ ∨ gprot.durLb ac.γg i lci) $$ []
    · iunfold cidxProv at Hcp
      icases Hcp with (%h0 | ⟨#Hd, -⟩)
      · ileft; ipureintro; exact h0
      · iright; iexact Hd
    imod gprot.aeValid_get_send ac.γg ⊤ CoPset.subseteq_top T prev pt ents lci i j lci $$ [Hg Hv Hl Hj Hd]
      with ⟨%σ1, %hσ, #Hlb⟩
    · iframe Hg Hv Hl Hj Hd
    obtain ⟨-, hae, hb, hl, hi, hj, hd⟩ := hσ
    imodintro
    iframe Htl Htt Htr
    isplitr
    · ipureintro; exact ⟨h1, h2, hown, h4⟩
    iexists σ1
    iframe Hlb
    ipureintro; exact ⟨⟨hi, hj, hl, hae, hd⟩, hb⟩
  iintro ⟨%h, #Htl, #Htt, #Htr, %σ1, %hA, #Hlb⟩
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
    [.ready (nameOf i), .leader (nameOf i) T, .recd T lci] [.recd T lci] (SendAeA i j T prev pt ents lci)
    (none, true, some (j, aeFact i j T prev pt ents lci))
    (fun v => (accOk_sendAe ac.cfg i j v (aeKindV rq) T prev pt ents lci hji hkd).c _)
    (fun v => aStable_sendAe i j v T prev pt ents lci)
    (cpOk_send (sendsAE_send i j (aeKindV rq) hkd T prev pt ents lci))
    iprop(tokF ac.γ (.ready (nameOf i)) ∗ tokF ac.γ (.leader (nameOf i) (T : Int)) ∗
      tokF ac.γ (.term (nameOf i) (T : Int)) ∗ tokF ac.γ (.recd (T : Int) (lci : Int)) ∗ gprot.psLb ac.γg σ1)
    ((antWa ac.γ j).req (.ae i T prev pt ents lci))
    (by iintro ⟨#Hrd, #Htl, #Htt, #Htr, #Hlb⟩
        imodintro
        iexists σ1
        iframe Hlb
        isplitr
        · ipureintro; exact hA
        isplitr
        · iapply tokSet_cons; iframe Hrd; iapply tokSet_cons; iframe Htl; iapply tokSet_one; iexact Htr
        isplitr
        · simp only [cpTkO]; itrivial
        iintro - Hout
        simp only [antWa, antWaReq]
        iframe Htt
        iapply cpOut_send $$ Hout)
    r hfit
  iframe Hinv Hg Hrd Htl Htt Htr Hlb
  iintro %r' HR Ha
  imodintro
  iframe HR Ha

/-- **An AppendEntries' `rpc.return`** (`aeLaw`'s second part): refused, `sim_returnFree`; succeeded,
`sim_returnAppend` (the responder's ack, in the wire's response, and the sender's leadership, `AeSendH`), at hooks
whose network part is the tracer's and whose `noSnap` is the wire's. -/
theorem ant_aeReturn (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg)
    (req flight : SID → NetMsg → IProp GF) (done : SID → NetMsg → Bool → Nat → IProp GF)
    (hnet : tc.rc.hk.net = (tracerHooks ac.γ req flight done).net) (hns : tc.rc.hk.noSnap = true)
    (hi : tc.i = i) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ AeSendH ac tc.rc i ⊢
      □ ∀ (j : SID) (rq : AppendEntriesRequest) (snd : SID)
          (T prev pt : Nat) (ents : RLog) (lci : Nat) (ss : Snap) (rp : AppendEntriesResponse),
        gprot.isSrv tc.γ j -∗
        aeReq tc.γ rq snd T prev pt ents lci ss -∗ aeOwnP tc snd j T lci -∗
        aeResp tc.γ rp j T (prev + ents.length) (isHb prev ents lci) ss -∗
        (antWa ac.γ j).resp (.ae snd T prev pt ents lci) rp.Success' (uint.nat rp.Term') -∗
        aeFail tc.γ (antWa (GF := GF) ac.γ j).ns rp j T prev (isHb prev ents lci) -∗ ∀ r : Nat,
        emitStep tc.sc (evReturnV (aeKindV rq) (nameV j) (aeReqV rq ents) (aeRespV rp)) r
          (fun r' => iprop(tc.sc.R r' ∗ respAnn tc.rc.hk j (.ae snd T prev pt ents lci) rp.Success' (uint.nat rp.Term') ∗
            aeFail tc.γ tc.rc.hk.noSnap rp j T prev (isHb prev ents lci))) := by
  have hwr := antWa_resp ac.γ tc.rc.hk req flight done hnet
  have hns' : ∀ j, (antWa (GF := GF) ac.γ j).ns = true := fun _ => rfl
  rw [hns]
  simp only [hns']
  rw [hsc, hγ, antSCV_R]
  iintro #⟨Hinv, Hg, Hrd, HH⟩ !> %j %rq %snd %T %prev %pt %ents %lci %ss %rp #Hj #Hrq #Hown #Hrp #Hw #Hfl %r
  iunfold aeOwnP at Hown
  icases Hown with ⟨%hown, #Hl, #Hcp⟩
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
      iprop((antWa ac.γ j).resp (.ae snd T prev pt ents lci) false (uint.nat rp.Term') ∗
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
    · iunfold AeSendH at HH
      imod HH $$ Hl Hcp with ⟨#Htl, -⟩
      ihave #Hrq' := Hrq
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
        (antWa ac.γ j).resp (.ae i T prev pt ents lci) true (uint.nat rp.Term'))
      iprop((antWa ac.γ j).resp (.ae i T prev pt ents lci) true (uint.nat rp.Term') ∗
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

/-- **The deployment's `aeLaw`** (over the wire `antWa`): its send and return (`AeSendH`) and fail. -/
theorem ant_aeLaw (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg)
    (req flight : SID → NetMsg → IProp GF) (done : SID → NetMsg → Bool → Nat → IProp GF)
    (hnet : tc.rc.hk.net = (tracerHooks ac.γ req flight done).net) (hns : tc.rc.hk.noSnap = true)
    (hi : tc.i = i) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ AeSendH ac tc.rc i ⊢ aeLaw tc (antWa ac.γ) := by
  iintro #⟨Hinv, Hg, Hrd, Hs⟩
  ihave ⟨#Hf, -, -, -⟩ := ant_failLawsV ac hL hE' γa γr k i hik hk hsz tc hsc hγ $$ [Hinv Hg Hrd]
  · iframe Hinv Hg Hrd
  ihave #H1 := ant_aeSend ac hL hE' γa γr k i hik hk hsz tc hsc hγ hi $$ [Hinv Hg Hrd Hs]
  · iframe Hinv Hg Hrd Hs
  ihave #H2 := ant_aeReturn ac hL hE' γa γr k i hik hk hsz tc hsc hγ req flight done hnet hns hi $$ [Hinv Hg Hrd Hs]
  · iframe Hinv Hg Hrd Hs
  unfold aeLaw
  iframe H1 H2 Hf

end laws

end HraftAnt
end EtcdGrove
end Perennial
