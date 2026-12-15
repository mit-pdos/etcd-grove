/- Lean-first (no Rocq counterpart).

**The TCP transport's wire format, as pure values** (`codec.go`, the fork's; phase 2 interface,
`notes/chord-plain-plan.md` §7). A vnode is its id's bytes and its host (`VnodeV`); a request
(`Req`) and a reply (`Rep`) are what `codec.go`'s encoders put in a frame's body (`encReq`,
`encRep`); a frame is its body's length as an 8-byte little-endian word, then the body (`frame`),
and a stream is frames one after the other (`frames`).

What the specs say of the bytes:
* `reqOk ok q`: every vnode the request names is `ok` (or nil);
* `repFor ok q r`: `r` is a reply of `q`'s kind whose vnodes are `ok`: a `tcpListReq`'s and a
  `tcpFindSucReq`'s reply lists hold no nil, and a `tcpFindSucReq`'s holds at most the count the
  request asked for.

`chordId host idx` is the id go-chord gives `host`'s vnode `idx` (`localVnode.genId`): the SHA-1
hash (`crypto.sha1.sha1`, Perennial's FIPS 180 function) of the host's bytes, then `idx` as two
big-endian bytes; `ownVnodes ok host`: every vnode of `host` (`idx < 8`, `NumVnodes`) is `ok`.
-/
module

public import Chord.Proof.github_com.armon.go_chord.Base
public import Perennial.Proof.crypto.sha1.Fips180
public import Chord.Proof.github_com.armon.go_chord.RingOrder

@[expose] public section

noncomputable section

namespace Perennial

namespace github_com.armon.go_chord

/-! ## Vnodes -/

/-- A vnode as the wire and the specs see it: its id's bytes (`Vnode.Id`) and its host
(`Vnode.Host`, the address of its node's transport). -/
structure VnodeV where
  id : List w8
  host : GoString

/-- The id go-chord gives `host`'s vnode `idx` (`localVnode.genId`): SHA-1 of the host's bytes,
then `idx` as two big-endian bytes (`binary.Write(hash, binary.BigEndian, uint16(idx))`). -/
def chordId (host : GoString) (idx : Nat) : List w8 :=
  crypto.sha1.sha1 (host ++ [W8 ((idx / 256 : Nat) : Int), W8 ((idx % 256 : Nat) : Int)])

/-- `host`'s own vnodes, of indexes below `NumVnodes` (8), are all `ok`: what a node needs of the
set of vnodes to run one (`Create.spec`, `Join.spec`). -/
def ownVnodes (ok : VnodeV → Prop) (host : GoString) : Prop :=
  ∀ idx < 8, ok ⟨chordId host idx, host⟩

/-- A vnode pointer's value is `ok`, or the pointer is nil. -/
def optOk (ok : VnodeV → Prop) : Option VnodeV → Prop
  | none => True
  | some v => ok v

/-- A non-nil `ok` vnode. -/
def someOk (ok : VnodeV → Prop) : Option VnodeV → Prop
  | none => False
  | some v => ok v

/-! ## The encodings (`codec.go`) -/

section enc
variable [GooseExts]

/-- `putBytes`/`putString`: the length, then the bytes. -/
def lp (b : List w8) : List w8 := u64Le (W64 (b.length : Int)) ++ b

/-- `putVnode`: a presence word (0 for nil), then the id and the host. -/
def encVnode : Option VnodeV → List w8
  | none => u64Le (W64 0)
  | some v => u64Le (W64 1) ++ lp v.id ++ lp v.host

/-- `putVnodes`: the length, then each vnode. -/
def encVnodes (vs : List (Option VnodeV)) : List w8 :=
  u64Le (W64 (vs.length : Int)) ++ (vs.map encVnode).flatten

/-- `putError`: a presence word (0 for nil), then the message. -/
def encErr : Option GoString → List w8
  | none => u64Le (W64 0)
  | some m => u64Le (W64 1) ++ lp m

/-- A request (`net.go`'s `tcpPing` ... `tcpSkipSucReq`, in that order: the request types 0 to 6)
with its arguments. -/
inductive Req where
  | ping (vn : Option VnodeV)
  | list (host : GoString)
  | getPred (vn : Option VnodeV)
  | notify (target self : Option VnodeV)
  | findSuc (target : Option VnodeV) (n : w64) (key : List w8)
  | clearPred (target self : Option VnodeV)
  | skipSuc (target self : Option VnodeV)

/-- A request's body: its type, then its arguments (`TCPTransport`'s `Ping` ... `SkipSuccessor`). -/
def encReq : Req → List w8
  | .ping vn => u64Le (W64 0) ++ encVnode vn
  | .list h => u64Le (W64 1) ++ lp h
  | .getPred vn => u64Le (W64 2) ++ encVnode vn
  | .notify t s => u64Le (W64 3) ++ encVnode t ++ encVnode s
  | .findSuc t n k => u64Le (W64 4) ++ encVnode t ++ u64Le n ++ lp k
  | .clearPred t s => u64Le (W64 5) ++ encVnode t ++ encVnode s
  | .skipSuc t s => u64Le (W64 6) ++ encVnode t ++ encVnode s

/-- A reply: its results, then an error (as its message): a `tcpPing`'s a boolean, a
`tcpGetPredReq`'s a vnode, a `tcpListReq`'s, `tcpNotifyReq`'s and `tcpFindSucReq`'s a list of
vnodes, a `tcpClearPredReq`'s and `tcpSkipSucReq`'s nothing. -/
inductive Rep where
  | bool (b : Bool) (err : Option GoString)
  | vnode (vn : Option VnodeV) (err : Option GoString)
  | vnodes (vs : List (Option VnodeV)) (err : Option GoString)
  | none (err : Option GoString)

/-- A reply's body (`handleConn`'s `resp`). -/
def encRep : Rep → List w8
  | .bool b e => u64Le (if b then W64 1 else W64 0) ++ encErr e
  | .vnode v e => encVnode v ++ encErr e
  | .vnodes vs e => encVnodes vs ++ encErr e
  | .none e => encErr e

/-- `frameMax`: the longest body (Go's `maxFrame`) a frame carries (`writeFrame` refuses a longer one). -/
def frameMax : Nat := 2 ^ 20

/-- A frame (`writeFrame`): the body's length as an 8-byte little-endian word, then the body. -/
def frame (body : List w8) : List w8 := u64Le (W64 (body.length : Int)) ++ body

/-- A stream of whole frames. -/
def frames (bodies : List (List w8)) : List w8 := (bodies.map frame).flatten

end enc

/-! ## What the bytes may say -/

/-- The vnodes a request names. -/
def Req.vnodes : Req → List (Option VnodeV)
  | .ping vn => [vn]
  | .list _ => []
  | .getPred vn => [vn]
  | .notify t s => [t, s]
  | .findSuc t _ _ => [t]
  | .clearPred t s => [t, s]
  | .skipSuc t s => [t, s]

/-- Every vnode the request `q` names is `ok`, or nil. -/
def reqOk (ok : VnodeV → Prop) (q : Req) : Prop := ∀ o ∈ q.vnodes, optOk ok o

/-- **`r` answers `q`**: a reply of `q`'s kind, whose vnodes are `ok`: no nil in a `tcpListReq`'s
or a `tcpFindSucReq`'s list, and at most the count a `tcpFindSucReq` asked for (`uint.nat n`; the
server answers only a count of 1 to `NumSuccessors` with vnodes, and none with an error). -/
def repFor (ok : VnodeV → Prop) : Req → Rep → Prop
  | .ping _, .bool _ _ => True
  | .list _, .vnodes vs _ => ∀ o ∈ vs, someOk ok o
  | .getPred _, .vnode o _ => optOk ok o
  | .notify _ _, .vnodes vs _ => ∀ o ∈ vs, optOk ok o
  | .findSuc _ n k, .vnodes vs _ => (∀ o ∈ vs, someOk ok o) ∧ vs.length ≤ uint.nat n ∧
      ringSorted k ((vs.filterMap id).map (·.id))
  | .clearPred _ _, .none _ => True
  | .skipSuc _ _, .none _ => True
  | _, _ => False

/-! ## Parsing (the go-chord prover's; `repProto`'s pairing rests on these)

A frame's header and every length word inside a body are 8-byte words, which wrap at `2^64`: the
laws take their messages bounded (a frame's body at most `frameMax`, a body's total length below
`2^64`), as `reqProto`, `repProto` and `readFrame` have them. -/

section parse
variable [GooseExts]

set_option linter.unusedSectionVars false

set_option hygiene false in
/-- Length arithmetic over the encoders' pieces. -/
local macro "len_tac" : tactic =>
  `(tactic| (simp (config := { failIfUnchanged := false }) only
    [List.length_append, u64Le_length, lp_length, List.length_nil, List.append_nil] at *; omega))

theorem W64_nat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : W64 (a : Int) = W64 (b : Int)) : a = b := by
  have h2 := congrArg BitVec.toNat h
  simp at h2
  omega

theorem frameMax_lt : frameMax < 2 ^ 64 := by unfold frameMax; decide

/-- Splitting at a leading word. -/
theorem word_app_inj {a b : w64} {x y : List w8} (h : u64Le a ++ x = u64Le b ++ y) :
    a = b ∧ x = y := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [u64Le_length])
  exact ⟨u64Le_inj h1, h2⟩

theorem lp_length (a : List w8) : (lp a).length = 8 + a.length := by
  simp [lp, u64Le_length]

/-- Splitting at a leading length-prefixed string. -/
theorem lp_app_inj {a b x y : List w8} (h : lp a ++ x = lp b ++ y)
    (hl : (lp a ++ x).length < 2 ^ 64) : a = b ∧ x = y := by
  have hl' : (lp b ++ y).length < 2 ^ 64 := h ▸ hl
  simp only [List.length_append, lp_length] at hl hl'
  unfold lp at h
  simp only [List.append_assoc] at h
  obtain ⟨hw, h⟩ := word_app_inj h
  have hlen : a.length = b.length := W64_nat_inj (by omega) (by omega) hw
  exact List.append_inj h hlen

theorem W64_0_ne_1 : W64 0 ≠ W64 1 := by decide

theorem encVnode_length_ge (o : Option VnodeV) : 8 ≤ (encVnode o).length := by
  cases o <;> simp [encVnode, u64Le_length]

/-- Splitting at a leading vnode. -/
theorem encVnode_app_inj {o o' : Option VnodeV} {x y : List w8}
    (h : encVnode o ++ x = encVnode o' ++ y) (hl : (encVnode o ++ x).length < 2 ^ 64) :
    o = o' ∧ x = y := by
  cases o with
  | none =>
    cases o' with
    | none => exact ⟨rfl, (word_app_inj h).2⟩
    | some v' =>
      simp only [encVnode, List.append_assoc] at h
      exact absurd (word_app_inj h).1 W64_0_ne_1
  | some v =>
    cases o' with
    | none =>
      simp only [encVnode, List.append_assoc] at h
      exact absurd (word_app_inj h).1 (Ne.symm W64_0_ne_1)
    | some v' =>
      simp only [encVnode, List.append_assoc] at h hl
      obtain ⟨-, h1⟩ := word_app_inj h
      obtain ⟨hid, h2⟩ := lp_app_inj h1 (by len_tac)
      obtain ⟨hh, h3⟩ := lp_app_inj h2 (by len_tac)
      refine ⟨?_, h3⟩
      cases v; cases v'
      simp only at hid hh
      rw [hid, hh]

theorem encVnodes_flat_length_ge (vs : List (Option VnodeV)) :
    vs.length ≤ (vs.map encVnode).flatten.length := by
  induction vs with
  | nil => simp
  | cons o vs ih =>
    have := encVnode_length_ge o
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    omega

theorem vnodesFlat_app_inj {vs vs' : List (Option VnodeV)} {x y : List w8}
    (hn : vs.length = vs'.length)
    (h : (vs.map encVnode).flatten ++ x = (vs'.map encVnode).flatten ++ y)
    (hl : ((vs.map encVnode).flatten ++ x).length < 2 ^ 64) : vs = vs' ∧ x = y := by
  induction vs generalizing vs' with
  | nil =>
    cases vs' with
    | nil => exact ⟨rfl, by simpa using h⟩
    | cons => simp at hn
  | cons o vs ih =>
    cases vs' with
    | nil => simp at hn
    | cons o' vs' =>
      simp only [List.map_cons, List.flatten_cons, List.append_assoc] at h hl
      obtain ⟨ho, h⟩ := encVnode_app_inj h hl
      obtain ⟨hvs, hxy⟩ := ih (by simpa using hn) h (by len_tac)
      exact ⟨by rw [ho, hvs], hxy⟩

/-- Splitting at a leading list of vnodes. -/
theorem encVnodes_app_inj {vs vs' : List (Option VnodeV)} {x y : List w8}
    (h : encVnodes vs ++ x = encVnodes vs' ++ y) (hl : (encVnodes vs ++ x).length < 2 ^ 64) :
    vs = vs' ∧ x = y := by
  have hl' : (encVnodes vs' ++ y).length < 2 ^ 64 := h ▸ hl
  have h1 := encVnodes_flat_length_ge vs
  have h2 := encVnodes_flat_length_ge vs'
  simp only [encVnodes, List.append_assoc] at h hl hl'
  obtain ⟨hw, h⟩ := word_app_inj h
  simp only [List.length_append, u64Le_length] at hl hl'
  have hn : vs.length = vs'.length := W64_nat_inj (by omega) (by omega) hw
  exact vnodesFlat_app_inj hn h (by len_tac)

/-- Splitting at a leading error. -/
theorem encErr_app_inj {e e' : Option GoString} {x y : List w8}
    (h : encErr e ++ x = encErr e' ++ y) (hl : (encErr e ++ x).length < 2 ^ 64) :
    e = e' ∧ x = y := by
  cases e with
  | none =>
    cases e' with
    | none => exact ⟨rfl, (word_app_inj h).2⟩
    | some m' =>
      simp only [encErr, List.append_assoc] at h
      exact absurd (word_app_inj h).1 W64_0_ne_1
  | some m =>
    cases e' with
    | none =>
      simp only [encErr, List.append_assoc] at h
      exact absurd (word_app_inj h).1 (Ne.symm W64_0_ne_1)
    | some m' =>
      simp only [encErr, List.append_assoc] at h hl
      obtain ⟨-, h1⟩ := word_app_inj h
      obtain ⟨hm, h2⟩ := lp_app_inj h1 (by len_tac)
      exact ⟨by rw [hm], h2⟩

/-- Splitting at a leading request. -/
theorem encReq_app_inj {q q' : Req} {x y : List w8} (h : encReq q ++ x = encReq q' ++ y)
    (hl : (encReq q ++ x).length < 2 ^ 64) : q = q' ∧ x = y := by
  cases q <;> cases q' <;> simp only [encReq, List.append_assoc] at h hl <;>
    obtain ⟨htag, h⟩ := word_app_inj h <;>
    first
    | exact absurd htag (by decide)
    | skip
  · obtain ⟨h1, h2⟩ := encVnode_app_inj h (by len_tac)
    exact ⟨by rw [h1], h2⟩
  · obtain ⟨h1, h2⟩ := lp_app_inj h (by len_tac)
    exact ⟨by rw [h1], h2⟩
  · obtain ⟨h1, h2⟩ := encVnode_app_inj h (by len_tac)
    exact ⟨by rw [h1], h2⟩
  · rename_i t s t' s'
    obtain ⟨h1, h2⟩ := encVnode_app_inj h (by len_tac)
    obtain ⟨h3, h4⟩ := encVnode_app_inj h2 (by len_tac)
    exact ⟨by rw [h1, h3], h4⟩
  · rename_i t n k t' n' k'
    obtain ⟨h1, h2⟩ := encVnode_app_inj h (by len_tac)
    obtain ⟨h3, h4⟩ := word_app_inj h2
    obtain ⟨h5, h6⟩ := lp_app_inj h4 (by len_tac)
    exact ⟨by rw [h1, h3, h5], h6⟩
  · rename_i t s t' s'
    obtain ⟨h1, h2⟩ := encVnode_app_inj h (by len_tac)
    obtain ⟨h3, h4⟩ := encVnode_app_inj h2 (by len_tac)
    exact ⟨by rw [h1, h3], h4⟩
  · rename_i t s t' s'
    obtain ⟨h1, h2⟩ := encVnode_app_inj h (by len_tac)
    obtain ⟨h3, h4⟩ := encVnode_app_inj h2 (by len_tac)
    exact ⟨by rw [h1, h3], h4⟩

/-- **`encReq` is injective on bounded requests** (`repProto`'s pairing: the requests the acceptor
answered are the dialer's own). -/
theorem encReq_inj {q q' : Req} (h : encReq q = encReq q') (hl : (encReq q).length < 2 ^ 64) :
    q = q' := by
  have := encReq_app_inj (x := []) (y := []) (by simpa using h) (by simpa using hl)
  exact this.1

/-- The kind of a reply (`Rep`'s constructor): the bodies of two kinds can agree byte for byte
(`.none (some "")` and `.bool true none`), so a reply is read at the kind of its request. -/
def Rep.kind : Rep → Nat
  | .bool _ _ => 0
  | .vnode _ _ => 1
  | .vnodes _ _ => 2
  | .none _ => 3

/-- **`encRep` is injective on bounded replies of one kind** (across kinds it is not: see
`Rep.kind`). -/
theorem encRep_inj {r r' : Rep} (hk : r.kind = r'.kind) (h : encRep r = encRep r')
    (hl : (encRep r).length < 2 ^ 64) : r = r' := by
  cases r <;> cases r' <;> simp only [Rep.kind] at hk <;> try omega
  all_goals simp only [encRep] at h hl
  · rename_i b e b' e'
    obtain ⟨hb, h1⟩ := word_app_inj h
    obtain ⟨he, -⟩ := encErr_app_inj (x := []) (y := []) (by simpa using h1) (by len_tac)
    have : b = b' := by
      cases b <;> cases b' <;> first | rfl | exact absurd hb (by decide)
    rw [this, he]
  · rename_i v e v' e'
    obtain ⟨hv, h⟩ := encVnode_app_inj h hl
    obtain ⟨he, -⟩ := encErr_app_inj (x := []) (y := []) (by simpa using h)
      (by have := encVnode_length_ge v; len_tac)
    rw [hv, he]
  · rename_i vs e vs' e'
    obtain ⟨hv, h⟩ := encVnodes_app_inj h hl
    obtain ⟨he, -⟩ := encErr_app_inj (x := []) (y := []) (by simpa using h) (by len_tac)
    rw [hv, he]
  · rename_i e e'
    obtain ⟨he, -⟩ := encErr_app_inj (x := []) (y := []) (by simpa using h) (by simpa using hl)
    rw [he]

theorem frame_length (b : List w8) : (frame b).length = 8 + b.length := by
  simp [frame, u64Le_length]

theorem frames_append (A B : List (List w8)) : frames (A ++ B) = frames A ++ frames B := by
  simp [frames]

theorem frames_cons (b : List w8) (B : List (List w8)) : frames (b :: B) = frame b ++ frames B := by
  simp [frames]

theorem frames_nil : frames [] = [] := by simp [frames]

/-- A frame's header and body, against another frame's, both bodies below `2^64`. -/
theorem frame_app_prefix {a b x y : List w8} (ha : a.length < 2 ^ 64) (hb : b.length < 2 ^ 64)
    (h : frame a ++ x <+: frame b ++ y) : a = b ∧ x <+: y := by
  obtain ⟨t, ht⟩ := h
  unfold frame at ht
  simp only [List.append_assoc] at ht
  obtain ⟨hw, ht⟩ := word_app_inj ht
  have hlen : a.length = b.length := W64_nat_inj ha hb hw
  obtain ⟨he, ht⟩ := List.append_inj ht hlen
  exact ⟨he, ⟨t, by rw [ht]⟩⟩

/-- **A prefix of frames of bounded bodies is frames of a prefix of the bodies.** -/
theorem frames_prefix_inv {A B : List (List w8)} (hA : ∀ a ∈ A, a.length ≤ frameMax)
    (hB : ∀ b ∈ B, b.length ≤ frameMax) (h : frames A <+: frames B) : A <+: B := by
  have hM := frameMax_lt
  induction A generalizing B with
  | nil => exact List.nil_prefix
  | cons a A ih =>
    cases B with
    | nil =>
      have := h.length_le
      simp [frames_cons, frames_nil, frame_length] at this
    | cons b B =>
      rw [frames_cons, frames_cons] at h
      obtain ⟨rfl, h'⟩ := frame_app_prefix (by have := hA a (by simp); omega)
        (by have := hB b (by simp); omega) h
      have := ih (fun x hx => hA x (by simp [hx])) (fun x hx => hB x (by simp [hx])) h'
      exact List.cons_prefix_cons.2 ⟨rfl, this⟩

/-- A whole frame of `body` (below `2^64`) after whole frames of `A`, a prefix of frames of `B`
(all bounded): `body` is the next of `B`. -/
theorem frames_frame_prefix {A B : List (List w8)} {body x : List w8}
    (hA : ∀ a ∈ A, a.length ≤ frameMax) (hB : ∀ b ∈ B, b.length ≤ frameMax)
    (hbl : body.length < 2 ^ 64) (h : frames A ++ (frame body ++ x) <+: frames B) :
    A ++ [body] <+: B := by
  have hM := frameMax_lt
  induction A generalizing B with
  | nil =>
    cases B with
    | nil =>
      have := h.length_le
      simp [frames_nil, frame_length] at this
    | cons b B =>
      rw [frames_nil, List.nil_append, frames_cons] at h
      obtain ⟨rfl, -⟩ := frame_app_prefix hbl (by have := hB b (by simp); omega) h
      simp
  | cons a A ih =>
    cases B with
    | nil =>
      have := h.length_le
      simp [frames_cons, frames_nil, frame_length] at this
    | cons b B =>
      rw [frames_cons, frames_cons, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := frame_app_prefix (by have := hA a (by simp); omega)
        (by have := hB b (by simp); omega) h
      have := ih (fun x hx => hA x (by simp [hx])) (fun x hx => hB x (by simp [hx])) h'
      exact List.cons_prefix_cons.2 ⟨rfl, this⟩

/-- **A reader's view**: whole frames of the bodies `A` then one more frame (an 8-byte length `n`
then `n` bytes), a prefix of frames of the bounded bodies `B`, is frames of a prefix of `B` that
ends with that body. -/
theorem frames_snoc_prefix_inv {A B : List (List w8)} {n : w64} {body : List w8}
    (hA : ∀ a ∈ A, a.length ≤ frameMax) (hB : ∀ b ∈ B, b.length ≤ frameMax)
    (hn : uint.nat n = body.length) (h : frames A ++ (u64Le n ++ body) <+: frames B) :
    A ++ [body] <+: B := by
  have hbl : body.length < 2 ^ 64 := by rw [← hn]; exact BitVec.isLt n
  have hn' : n = W64 (body.length : Int) := by word
  have hf : u64Le n ++ body = frame body ++ [] := by rw [frame, hn', List.append_nil]
  rw [hf] at h
  exact frames_frame_prefix hA hB hbl h

end parse

end github_com.armon.go_chord

end Perennial
