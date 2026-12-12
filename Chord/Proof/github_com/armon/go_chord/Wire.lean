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
  | .findSuc _ n _, .vnodes vs _ => (∀ o ∈ vs, someOk ok o) ∧ vs.length ≤ uint.nat n
  | .clearPred _ _, .none _ => True
  | .skipSuc _ _, .none _ => True
  | _, _ => False

end github_com.armon.go_chord

end Perennial
