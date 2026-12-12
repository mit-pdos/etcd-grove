/- Lean-first (no Rocq counterpart).

**The acceptor's side of the pairing** (`handleConn`): what it read is whole frames of requests the
dialer wrote, each `reqOk` (`server_read`), and a reply to the next one keeps `repProto`
(`server_reply`). The acceptor's state at a request boundary: it read the requests `qs` and wrote
one reply to each (`List.Forall₂ (repFor ok) qs rs`).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section pure
variable [GooseExts]

/-- The tag word of a request (`encReq`'s first word). -/
def Req.tag : Req → w64
  | .ping _ => W64 0
  | .list _ => W64 1
  | .getPred _ => W64 2
  | .notify _ _ => W64 3
  | .findSuc _ _ _ => W64 4
  | .clearPred _ _ => W64 5
  | .skipSuc _ _ => W64 6

/-- A request's arguments (`encReq` after the tag). -/
def Req.args : Req → List w8
  | .ping vn => encVnode vn
  | .list h => lp h
  | .getPred vn => encVnode vn
  | .notify t s => encVnode t ++ encVnode s
  | .findSuc t n k => encVnode t ++ u64Le n ++ lp k
  | .clearPred t s => encVnode t ++ encVnode s
  | .skipSuc t s => encVnode t ++ encVnode s

theorem encReq_tag_args (q : Req) : encReq q = u64Le q.tag ++ q.args := by
  cases q <;> simp [encReq, Req.tag, Req.args, List.append_assoc]

/-- **The next request**: whole frames of the requests `qsR` then one more frame `bd`, a prefix
of the frames of the requests `qs` (bounded, each `reqOk`): `bd` is a request of `qs`. -/
theorem req_next (ok : VnodeV → Prop) {qsR qs : List Req} {bd : List w8}
    (hR : ∀ q ∈ qsR, (encReq q).length ≤ frameMax)
    (hqs : ∀ q ∈ qs, reqOk ok q ∧ (encReq q).length ≤ frameMax) (hbd : bd.length ≤ frameMax)
    (h : frames (qsR.map encReq) ++ frame bd <+: frames (qs.map encReq)) :
    ∃ q, bd = encReq q ∧ reqOk ok q ∧ (encReq q).length ≤ frameMax := by
  have hA : ∀ a ∈ qsR.map encReq, a.length ≤ frameMax := by
    intro a ha; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha; exact hR r hr
  have hB : ∀ a ∈ qs.map encReq, a.length ≤ frameMax := by
    intro a ha; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha; exact (hqs r hr).2
  have h1 := frames_frame_prefix (body := bd) (x := []) hA hB
    (by have := frameMax_lt; omega) (by rw [List.append_nil]; exact h)
  have hm : bd ∈ qs.map encReq := h1.subset (by simp)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
  exact ⟨q, rfl, hqs q hq⟩

end pure

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [π : NetProtoGS]

/-- **What the acceptor read**: after the requests `qsR`, a frame `bd` (bounded) is a request `q`
the dialer wrote (`sentLb`), `reqOk`. -/
theorem server_read (ok : VnodeV → Prop) (cn : Nat) (qsR : List Req) (bd : List w8)
    (hR : ∀ q ∈ qsR, (encReq q).length ≤ frameMax) (hbd : bd.length ≤ frameMax) :
    recvTok (Gg := hG.goose_globalGS) cn true (reqProto ok) (frames (qsR.map encReq) ++ frame bd) ⊢
    recvTok (Gg := hG.goose_globalGS) cn true (reqProto ok) (frames (qsR.map encReq) ++ frame bd) ∗
      ∃ q, ⌜bd = encReq q ∧ reqOk ok q ∧ (encReq q).length ≤ frameMax⌝ ∗
        sentLb (Gg := hG.goose_globalGS) cn false (frames ((qsR ++ [q]).map encReq)) := by
  iintro Hr
  ihave #Hlb := recvTok_sentLb _ _ _ _ $$ Hr
  icases recvTok_proto _ _ _ _ $$ Hr with ⟨Hr, #Hp⟩
  iframe Hr
  unfold protoPrefix
  icases Hp with (%h | ⟨%ext, %hpre, #Hext⟩)
  · exfalso
    have := congrArg List.length h
    simp [frame_length] at this
  unfold reqProto
  icases Hext with %hx
  obtain ⟨qs, rfl, hqs⟩ := hx
  obtain ⟨q, hq, hok, hl⟩ := req_next ok hR hqs hbd hpre
  iexists q
  isplitr
  · ipureintro; exact ⟨hq, hok, hl⟩
  subst hq
  have : frames ((qsR ++ [q]).map encReq) = frames (qsR.map encReq) ++ frame (encReq q) := by
    simp [frames_append, frames_cons, frames_nil]
  rw [this]
  rw [show false = !true from rfl]
  iexact Hlb

/-- **A reply keeps the acceptor's protocol**: after the replies `rs` to the requests `qsR` (one
each), a reply `r` to the next request `q`, which the dialer wrote, fitting a frame. -/
theorem server_reply (ok : VnodeV → Prop) (cn : Nat) (qsR : List Req) (q : Req) (rs : List Rep)
    (r : Rep) (hF : List.Forall₂ (repFor ok) qsR rs) (hr : repFor ok q r)
    (hR : ∀ x ∈ qsR ++ [q], (encReq x).length ≤ frameMax)
    (hrs : ∀ x ∈ rs, (encRep x).length ≤ frameMax) :
    sentLb (Gg := hG.goose_globalGS) cn false (frames ((qsR ++ [q]).map encReq)) ⊢
    □ (⌜(encRep r).length ≤ frameMax⌝ -∗
      repProto (Gg := hG.goose_globalGS) ok cn (frames (rs.map encRep) ++ frame (encRep r))) := by
  iintro #Hlb
  imodintro
  iintro %hl
  unfold repProto
  iexists qsR ++ [q], rs ++ [r]
  iframe Hlb
  ipureintro
  have hlen := hF.length_eq
  refine ⟨by simp [frames_append, frames_cons, frames_nil], ?_, hR, ?_⟩
  · rw [List.length_append, List.length_singleton, ← hlen, List.take_of_length_le (by simp)]
    exact List.Forall₂.append hF (List.Forall₂.cons hr List.Forall₂.nil)
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hrs x hx
    · simp at hx; subst hx; exact hl

end laws

end github_com.armon.go_chord

end Perennial
