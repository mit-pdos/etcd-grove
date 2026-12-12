/- Lean-first (no Rocq counterpart).

**The acceptor's side of the pairing** (`handleConn`): what it read is whole frames of requests the
dialer wrote, each `reqOk` (`server_read`), and a reply to the next one keeps `repProto`
(`server_reply`). The acceptor's state at a request boundary: it read the requests `qs` and wrote
one reply to each (`List.Forall₂ (repFor ok) qs rs`).
-/
module

public import Chord.Proof.github_com.armon.go_chord.ClientDefs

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
variable [sem : go.Semantics]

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

/-- The largest encoding of a small vnode (`okSmall`): two length words, a presence word and at
most `2^20` bytes each of id and host. -/
def vnMax : Nat := 24 + 2 ^ 21

theorem encVnode_small (ok : VnodeV → Prop) (hs : okSmall ok) (o : Option VnodeV) (h : optOk ok o) :
    (encVnode o).length ≤ vnMax := by
  cases o with
  | none => simp [encVnode, u64Le_length, vnMax]
  | some v =>
    have := hs v h
    simp only [encVnode, lp, List.length_append, u64Le_length, vnMax]
    omega

/-- A pointer that is nil or `ok` is the decoding of a vnode, nil or `ok`. -/
theorem optPtr_is (ok : VnodeV → Prop) (p : Loc) :
    optVnodePtr (GF := GF) ok p ⊢ ∃ o, vnodeIs o p ∗ ⌜optOk ok o⌝ := by
  unfold optVnodePtr
  iintro (%hp | Hp)
  · iexists none
    unfold vnodeIs
    iframe %hp
    ipureintro; trivial
  · icases vnodePtr_is ok p $$ Hp with ⟨%vv, %id, %Hok, -, #Hi⟩
    iexists some ⟨id, vv.Host'⟩
    iframe Hi
    ipureintro; exact Hok

theorem optPtrs_is (ok : VnodeV → Prop) (ps : List Loc) :
    ([∗list] p ∈ ps, optVnodePtr (GF := GF) ok p) ⊢
      ∃ vs, ([∗list] p; o ∈ ps; vs, vnodeIs (GF := GF) o p) ∗
        ⌜(∀ o ∈ vs, optOk ok o) ∧ vs.length = ps.length⌝ := by
  induction ps with
  | nil =>
    iintro -
    iexists []
    isplitl
    · iapply BigSepL2.bigSepL2_nil.2; iempintro
    · ipureintro; exact ⟨fun o h => by simp at h, rfl⟩
  | cons p ps ih =>
    iintro Hps
    icases BigSepL.bigSepL_cons.1 $$ Hps with ⟨Hp, Hps⟩
    icases optPtr_is ok p $$ Hp with ⟨%o, Ho, %ho⟩
    icases ih $$ Hps with ⟨%vs, Hvs, %hvs, %hlen⟩
    iexists o :: vs
    isplitl [Ho Hvs]
    · iapply BigSepL2.bigSepL2_cons.2
      iframe Ho Hvs
    · ipureintro
      refine ⟨?_, by simp [hlen]⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ho
      · exact hvs x hx

theorem ptrs_is (ok : VnodeV → Prop) (ps : List Loc) :
    ([∗list] p ∈ ps, vnodePtr (GF := GF) ok p) ⊢
      ∃ vs, ([∗list] p; o ∈ ps; vs, vnodeIs (GF := GF) o p) ∗
        ⌜(∀ o ∈ vs, someOk ok o) ∧ vs.length = ps.length⌝ := by
  induction ps with
  | nil =>
    iintro -
    iexists []
    isplitl
    · iapply BigSepL2.bigSepL2_nil.2; iempintro
    · ipureintro; exact ⟨fun o h => by simp at h, rfl⟩
  | cons p ps ih =>
    iintro Hps
    icases BigSepL.bigSepL_cons.1 $$ Hps with ⟨Hp, Hps⟩
    icases vnodePtr_is ok p $$ Hp with ⟨%vv, %id, %Hok, -, #Hi⟩
    icases ih $$ Hps with ⟨%vs, Hvs, %hvs, %hlen⟩
    iexists some ⟨id, vv.Host'⟩ :: vs
    isplitl [Hi Hvs]
    · iapply BigSepL2.bigSepL2_cons.2
      iframe Hi Hvs
    · ipureintro
      refine ⟨?_, by simp [hlen]⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Hok
      · exact hvs x hx


theorem bigSepL_take_of {A : Type} (Φ : A → IProp GF) (l : List A) (n : Nat) :
    ([∗list] x ∈ l, Φ x) ⊢ [∗list] x ∈ l.take n, Φ x :=
  (BigSepL.bigSepL_take_drop (n := n)).1.trans Iris.BI.sep_elim_left

/-- `trimSlice` of a `vnPrefix` list keeps only its non-nil prefix. -/
theorem take_prefix (a b : List Loc) (k : Nat) (hb : ∀ p ∈ b, p = null)
    (hk : k ≤ (a ++ b).length) (hl : 0 < k → (a ++ b)[k - 1]? ≠ some null) : (a ++ b).take k = a.take k := by
  by_cases h : k ≤ a.length
  · rw [List.take_append_of_le_length h]
  · exfalso
    apply hl (by omega)
    rw [List.getElem?_append_right (by omega)]
    have hi : k - 1 - a.length < b.length := by simp at hk; omega
    rw [List.getElem?_eq_getElem hi]
    simp [hb _ (List.getElem_mem hi)]

/-- The registered keys are few (H4): distinct, each the key of an `ok` vnode, all of which are in
`L`. -/
theorem keys_few (ok : VnodeV → Prop) (keys : List GoString) (L : List VnodeV) (hnd : keys.Nodup)
    (hk : ∀ k ∈ keys, ∃ v, ok v ∧ k = vnKey v.id) (hL : ∀ v, ok v → v ∈ L) :
    keys.length ≤ L.length := by
  have h := hnd.length_le_of_subset (l₂ := L.map (fun v => vnKey v.id)) (by
    intro k hk'
    obtain ⟨v, hv, rfl⟩ := hk k hk'
    exact List.mem_map.2 ⟨v, hL v hv, rfl⟩)
  simpa using h

theorem sint_nat_le (n : w64) : sint.nat n ≤ uint.nat n := by
  simp only [sint.nat, uint.nat, BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem someOk_optOk {ok : VnodeV → Prop} {o : Option VnodeV} (h : someOk ok o) : optOk ok o := by
  cases o <;> simp_all [someOk, optOk]

theorem encVnodes_small (ok : VnodeV → Prop) (hs : okSmall ok) (vs : List (Option VnodeV))
    (h : ∀ o ∈ vs, optOk ok o) : (encVnodes vs).length ≤ 8 + vs.length * vnMax := by
  unfold encVnodes
  simp only [List.length_append, u64Le_length, List.length_flatten, List.map_map]
  have : ∀ (l : List (Option VnodeV)), (∀ o ∈ l, optOk ok o) →
      (l.map (List.length ∘ encVnode)).sum ≤ l.length * vnMax := by
    intro l hl
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp]
      have h1 := encVnode_small ok hs x (hl x (by simp))
      have h2 := ih (fun o ho => hl o (by simp [ho]))
      rw [Nat.succ_mul]; omega
  have := this vs h
  omega

end laws

end github_com.armon.go_chord

end Perennial
