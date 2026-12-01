/-
The facts the hraft kit transport's RPCs carry across the network (`rpctransport`, notes/dsv-hraft.md,
S4): the lab's message predicates (`iface/Net.lean`: `aeReq`, `aeResp`, `rvReq`, ...) restated over the
wire values (`WireEnc.lean`) instead of raft's heap structs, and **the service spec of a server's
`RaftRPC` receiver** (`raftSvc`), the net/rpc world's spec at that server's address: each method's
deposit is the encoding of a valid request with its facts, and the answers the receiving raft's
response facts or an error. A receiver rebuilds the lab's predicates over the fresh structs it decodes
into; a sender gets the responder's facts back from the reply's encoding.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rpctransport.WireEnc
public import Dsverify.Proof.github_com.hashicorp.raft.iface.Net
public import Net.Proof.net.rpc.Proto

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace github_com.hashicorp.raft.examples.hraftnet.rpctransport

open github_com.hashicorp.raft github_com.hashicorp.raft.proto github_com.hashicorp.raft.gprot

/-! ## Pure facts -/

/-- The wire entries `vs` are the protocol entries `ents` at Raft indexes `prev+1..` (`logIs`'s
pure part: index, term, type, data). -/
def entsMatch (vs : List EntV) (prev : Nat) (ents : RLog) : Prop :=
  vs.length = ents.length ∧ ∀ j v e, vs[j]? = some v → ents[j]? = some e →
    uint.nat v.index = prev + 1 + j ∧ uint.nat v.term = e.term ∧ uint.nat v.ty = e.kind ∧ v.data = e.data

/-- A wire header of sender `snd` (`hdrOk`'s pure part: version 3, `ID` and `Addr` its id). -/
def hdrIs (h : HdrV) (snd : SID) : Prop := h.pv = W64 3 ∧ h.id = snd ∧ h.addr = snd

section facts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-! ## Requests and responses on the wire -/

/-- `aeReq` over the wire request `v`. -/
def aeReqW (γ : GNames) (v : AEReqV) (snd : SID) (T prev pt : Nat) (ents : RLog) (lci : Nat)
    (ss : Snap) : IProp GF :=
  iprop(⌜uint.nat v.term = T ∧ uint.nat v.prev = prev ∧ uint.nat v.prevTerm = pt ∧
      uint.nat v.lci = lci ∧ hdrIs v.hdr snd ∧ v.leader = snd ∧ entsMatch v.ents prev ents⌝ ∗
    aeValid γ T prev pt ents lci ∗ histLb γ ss)

/-- `aeResp` over the wire answer `r` (any failure: the receiver's error). -/
def aeRespW (γ : GNames) (r : AERespV) (j : SID) (T k : Nat) (hb : Prop) (ss : Snap) : IProp GF :=
  iprop(⌜r.failed = true⌝ ∨ ⌜r.failed = false⌝ ∗ termOk γ (uint.nat r.term) ∗
    (⌜r.success = false⌝ ∨ (⌜hb⌝ ∨ ackIs γ j T k) ∗ respWit γ j T ss) ∗
    ⌜∃ snd : SID, hdrIs r.hdr snd⌝)

/-- (#68 H2b, helper ae) **`aeFail` over the wire answer `r`** (with the responder's hook `ns`): a failed call,
or the responder's failure witness of a refusal in the request's term (`gprot.failW`, at the answer's `LastLog`).
Raft's answer carries it (`aeRespQ`); the kit transport passes it to the requester. -/
def aeFailW (γ : GNames) (ns : Bool) (r : AERespV) (j : SID) (T prev : Nat) (hb : Prop) : IProp GF :=
  iprop(⌜r.failed = true ∨ ns = false ∨ hb ∨ r.success = true ∨ T < uint.nat r.term⌝ ∨
    failW γ j T prev (uint.nat r.lastLog))

instance aeFailW_persistent γ ns r j T prev hb : Persistent (aeFailW (GF := GF) γ ns r j T prev hb) := by
  unfold aeFailW; infer_instance

/-- A failed call's `aeFailW`. -/
theorem aeFailW_failed (γ : GNames) (ns : Bool) (r : AERespV) (j : SID) (T prev : Nat) (hb : Prop)
    (h : r.failed = true) : ⊢ aeFailW (GF := GF) γ ns r j T prev hb := by
  unfold aeFailW; ileft; ipureintro; exact Or.inl h

/-- Raft's `aeFail` of its answer `rp`, over the wire answer encoding it. -/
theorem aeFail_W (γ : GNames) (ns : Bool) (rp : AppendEntriesResponse) (r : AERespV) (j : SID) (T prev : Nat)
    (hb : Prop) (ht : r.term = rp.Term') (hl : r.lastLog = rp.LastLog') (hs : r.success = rp.Success') :
    aeFail (GF := GF) γ ns rp j T prev hb ⊢ aeFailW γ ns r j T prev hb := by
  unfold aeFail aeFailW
  rw [ht, hl, hs]
  iintro (%h | #H)
  · ileft; ipureintro; exact Or.inr h
  · iright; iexact H

/-- The wire answer's `aeFailW`, as raft's `aeFail` of the struct decoded from it. -/
theorem aeFailW_aeFail (γ : GNames) (ns : Bool) (rp : AppendEntriesResponse) (r : AERespV) (j : SID)
    (T prev : Nat) (hb : Prop) (hf : r.failed = false) (ht : rp.Term' = r.term) (hl : rp.LastLog' = r.lastLog)
    (hs : rp.Success' = r.success) :
    aeFailW (GF := GF) γ ns r j T prev hb ⊢ aeFail γ ns rp j T prev hb := by
  unfold aeFail aeFailW
  rw [ht, hl, hs]
  iintro (%h | #H)
  · ileft; ipureintro
    rcases h with h | h
    · rw [hf] at h; cases h
    · exact h
  · iright; iexact H

/-- `rvReq` over the wire request `v`. -/
def rvReqW (γ : GNames) (v : VoteReqV) (c : SID) (T li lt : Nat) : IProp GF :=
  iprop(⌜uint.nat v.term = T ∧ uint.nat v.lastIdx = li ∧ uint.nat v.lastTerm = lt ∧ hdrIs v.hdr c ∧
      v.cand = c⌝ ∗ candIs γ c T li lt)

/-- `rvResp` over the wire answer `r`. -/
def rvRespW (γ : GNames) (r : VoteRespV) (j c : SID) (T : Nat) : IProp GF :=
  iprop(⌜r.failed = true⌝ ∨ ⌜r.failed = false⌝ ∗ termOk γ (uint.nat r.term) ∗
    (⌜r.granted = false⌝ ∨ voteIs γ j T c) ∗ ⌜∃ snd : SID, hdrIs r.hdr snd⌝)

/-- `pvReq` over the wire request `v`. -/
def pvReqW (v : PreVoteReqV) (c : SID) (T li lt : Nat) : Prop :=
  uint.nat v.term = T ∧ uint.nat v.lastIdx = li ∧ uint.nat v.lastTerm = lt ∧ hdrIs v.hdr c

/-- `pvResp` over the wire answer `r`. -/
def pvRespW (γ : GNames) (r : PreVoteRespV) (T : Nat) : IProp GF :=
  iprop(⌜r.failed = true ∧ ¬ unexpCmd <:+: r.err⌝ ∨ ⌜r.failed = false⌝ ∗
    (⌜uint.nat r.term = T⌝ ∨ termOk γ (uint.nat r.term)) ∗ ⌜∃ snd : SID, hdrIs r.hdr snd⌝)

/-- `isReq` over the wire request `v` (the snapshot's bytes `v.data`, with their meaning `snapP`). -/
def isReqW (γ : GNames) (snapP : Nat → List w8 → IProp GF) (v : SnapReqV) (snd j : SID)
    (T s st : Nat) : IProp GF :=
  iprop(⌜uint.nat v.term = T ∧ uint.nat v.lastIdx = s ∧ uint.nat v.lastTerm = st ∧
      v.version = W64 1 ∧ uint.nat v.size = v.data.length ∧ snd ≠ j ∧ 1 ≤ s ∧ hdrIs v.hdr snd ∧
      v.leader = snd ∧ v.data.length < 2 ^ 63⌝ ∗
    (∃ ss : List Server, ⌜v.cfg = encodeServers ss⌝ ∗ snapCfg γ s (uint.nat v.cfgIdx) ss) ∗
    leaderIs γ T snd ∗ aeValid γ T s st [] s ∗ snapP s v.data)

/-- `isResp` over the wire answer `r`. -/
def isRespW (γ : GNames) (r : SnapRespV) : IProp GF :=
  iprop(⌜r.failed = true⌝ ∨ ⌜r.failed = false⌝ ∗ termOk γ (uint.nat r.term))

/-- `tnReq` over the wire header `h`. -/
def tnReqW (h : HdrV) (c : SID) : Prop := hdrIs h c

/-! ## The service spec of server `j`'s `RaftRPC` -/

/-- A deposit's answers: the success answers `ok` (a reply encoding and its facts), or any
error message (the server's own errors, net/rpc's `errOk`). -/
def answers (ok : List w8 → IProp GF) (Φ : List w8 → GoString → IProp GF) : IProp GF :=
  iprop((∀ rep, ok rep -∗ Φ rep []) ∗ (∀ msg : GoString, ⌜msg ≠ []⌝ -∗ Φ [] msg))

/-- (#68 H2b) A wire answer's annotation: none for a failed call, else the channel's response
annotation `(wa j).resp`, at some response channel (helper da: the server's, `γi`; a wire's annotation
ignores the channel's names, the net/rpc wire having no spsc channel of its own). -/
def wAnn (ca : ChanAnn GF) (m : NetMsg) (failed ok : Bool) (rt : Nat) : IProp GF :=
  iprop(⌜failed = true⌝ ∨ ∃ γc : SpscNames, ca.resp m γc ok rt)

/-- **The service spec of server `j`'s `RaftRPC` receiver** (`snapP`, the FSMs' snapshot meaning):
per method, the deposit of a valid request's encoding, whose success answers are the encodings of
`j`'s answers with their facts; (#68 H2b) the wire's annotations `wa j` (a `ChanAnn`: the request's
`req`, a non-failed answer's `resp`). -/
def raftSvc (γ : GNames) (snapP : Nat → List w8 → IProp GF) (wa : github_com.hashicorp.raft.proto.SID → github_com.hashicorp.raft.ChanAnn GF) (j : SID) : net.rpc.MethodSpec GF :=
  fun m bs Φ =>
    if m = go!"AppendEntries" then
      iprop(∃ (v : AEReqV) (snd : SID) (T prev pt : Nat) (ents : RLog) (lci : Nat) (ss : Snap),
        ⌜bs = encAEReq v⌝ ∗ aeReqW γ v snd T prev pt ents lci ss ∗ (wa j).req (.ae snd T prev pt ents lci) ∗
        answers (fun rep => iprop(∃ r : AERespV, ⌜rep = encAEResp r⌝ ∗
          aeRespW γ r j T (prev + ents.length) (isHb prev ents lci) ss ∗
          wAnn (wa j) (.ae snd T prev pt ents lci) r.failed r.success (uint.nat r.term) ∗
          aeFailW γ (wa j).ns r j T prev (isHb prev ents lci))) Φ)
    else if m = go!"RequestVote" then
      iprop(∃ (v : VoteReqV) (c : SID) (T li lt : Nat),
        ⌜bs = encVoteReq v⌝ ∗ rvReqW γ v c T li lt ∗ (wa j).req (.rv c T li lt) ∗
        answers (fun rep => iprop(∃ r : VoteRespV, ⌜rep = encVoteResp r⌝ ∗ rvRespW γ r j c T ∗
          wAnn (wa j) (.rv c T li lt) r.failed r.granted (uint.nat r.term))) Φ)
    else if m = go!"RequestPreVote" then
      iprop(∃ (v : PreVoteReqV) (c : SID) (T li lt e : Nat),
        ⌜bs = encPreVoteReq v ∧ pvReqW v c T li lt⌝ ∗ (wa j).req (.pv c T li lt e) ∗
        answers (fun rep => iprop(∃ r : PreVoteRespV, ⌜rep = encPreVoteResp r⌝ ∗ pvRespW γ r T ∗
          wAnn (wa j) (.pv c T li lt e) r.failed r.granted (uint.nat r.term))) Φ)
    else if m = go!"InstallSnapshot" then
      iprop(∃ (v : SnapReqV) (snd : SID) (T s st : Nat),
        ⌜bs = encSnapReq v⌝ ∗ isReqW γ snapP v snd j T s st ∗ (wa j).req (.is snd T s st) ∗
        answers (fun rep => iprop(∃ r : SnapRespV, ⌜rep = encSnapResp r⌝ ∗ isRespW γ r ∗
          wAnn (wa j) (.is snd T s st) r.failed true (uint.nat r.term))) Φ)
    else if m = go!"TimeoutNow" then
      iprop(∃ (h : HdrV) (c : SID),
        ⌜bs = encTimeoutReq h ∧ tnReqW h c⌝ ∗ (wa j).req (.tn c) ∗
        answers (fun rep => iprop(∃ r : TimeoutRespV, ⌜rep = encTimeoutResp r⌝ ∗
          wAnn (wa j) (.tn c) r.failed true 0)) Φ)
    else iprop(False)

end facts

end github_com.hashicorp.raft.examples.hraftnet.rpctransport

end Perennial
