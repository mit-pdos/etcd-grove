/-
**The streams' protocol** (rafthttp stage 5a, D38d; `notes/rafthttp-plan.md`). Lean-first.

A stream is pulled: the reader B sends `GET /raft/stream/{msgapp|message}/<B>` to the writer A,
whose handler hands the response writer to A's stream writer, which writes the frames of many
messages into the one response. A message's one-shot part cannot cross the wire, and the
pipeline's deposit per ticket (`Pipe.lean`) does not do for many messages, so:

* **Tokens.** B owns the authority of a ghost map `γw` from frame indices; it withdraws the `i`-th
  frame's deposit (`streamDeposit`: `inv (O st ∨ i ↪[γw] ())`) with the token `i ↪[γw] ()`, which
  it inserts once (B reads the frames in order: `streamRd`).
* **The registry.** A must deposit for B's `γw`, and B must know that A's deposits are: the
  request's ticket names the connection (`streamReg`: `γk ↪□ (γw, type, B)` in `Rh.γreg`, its
  authority in an invariant). B registers when it allocates the ticket, fresh for the registry's
  finite domain (`stream_ticket_alloc`), so an entry has one value and both sides agree on it.
* **Chains.** What A writes is a prefix of a chain of frames of the stream's codec
  (`StreamCodec`: msgappv2's `V2Frame A B`, or the message codec's `msgFrame`) from the codec's
  initial state, each frame a link heartbeat or a message to B with `□ P` and its deposit
  (`frameDep`, `streamSent`). Frames are self-delimiting (`StreamCodec.uniq`), so two chains whose
  bytes extend one another are prefixes of one another (`Chain.agree`): the reader's `i`-th
  decoded frame is the writer's `i`-th (`streamSent_frame`), and what it reads next is compatible
  with a frame (`streamSent_compat`, the msgappv2 decoder's premise).

`streamResp` is a `200` response's protocol for a stream request; `raftProto` (`Pipe.lean`) takes
it for every `GET` (rafthttp's other `GET`, the prober's, is not translated).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Pipe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.MsgAppV2
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.MembersElems
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.IDStr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequest
public import Net.Proof.models_lab.jsoncodec.Scan.Def
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveRequestWire
public import Proof.go_etcd_io.etcd.server.v3.lease.RealTimeReached

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

/-! ## Codecs and chains (pure) -/

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-- **A stream's codec** (pure): its state, initial state, and frames (`F s w bs s'`: from `s`, the
bytes `bs` carry the wire content `w` and lead to `s'`), self-delimiting and non-empty. -/
structure StreamCodec where
  S : Type
  init : S
  F : S → MsgWire → List w8 → S → Prop
  uniq : ∀ {s : S} {w1 w2 : MsgWire} {b1 b2 x y : List w8} {s1 s2 : S},
    F s w1 b1 s1 → F s w2 b2 s2 → b1 ++ x = b2 ++ y → w1 = w2 ∧ b1 = b2 ∧ s1 = s2 ∧ x = y
  nonempty : ∀ {s : S} {w : MsgWire} {b : List w8} {s' : S}, F s w b s' → b ≠ []

/-- The message codec's frame (`messageEncoder`'s): an encoding of a message of the content,
below `2^63` bytes, after its length. -/
def MsgFrameOf (w : MsgWire) (bs : List w8) : Prop :=
  ∃ (st : MsgSt) (mbs : List w8), wireOf st = w ∧ MsgWireOk st mbs ∧ MsgEnc st mbs ∧
    mbs.length < 2 ^ 63 ∧ bs = msgFrame mbs

theorem MsgFrameOf.uniq {w1 w2 : MsgWire} {b1 b2 x y : List w8} (h1 : MsgFrameOf w1 b1)
    (h2 : MsgFrameOf w2 b2) (h : b1 ++ x = b2 ++ y) : w1 = w2 ∧ b1 = b2 ∧ x = y := by
  obtain ⟨s1, m1, rfl, hm1, -, hl1, rfl⟩ := h1
  obtain ⟨s2, m2, rfl, hm2, -, hl2, rfl⟩ := h2
  obtain ⟨rfl, rfl⟩ := chunk_eq hl1 hl2 (by simpa only [msgFrame, List.append_assoc] using h)
  exact ⟨Option.some.inj (hm1.2.symm.trans hm2.2), rfl, rfl⟩

/-- The message encoder's frame, and the decoder's, is the message codec's. -/
theorem MsgFrameOf.of_wire {st : MsgSt} {bs : List w8} (h : MsgWireOk st bs) (he : MsgEnc st bs)
    (hl : bs.length < 2 ^ 63) : MsgFrameOf (wireOf st) (msgFrame bs) :=
  ⟨st, bs, rfl, h, he, hl, rfl⟩

/-- **The message stream's codec** (`messageEncoder`/`messageDecoder`): no state. -/
def msgCodec : StreamCodec where
  S := Unit
  init := ()
  F _ w bs _ := MsgFrameOf w bs
  uniq h1 h2 h := by
    obtain ⟨hw, hb, hx⟩ := MsgFrameOf.uniq h1 h2 h
    exact ⟨hw, hb, rfl, hx⟩
  nonempty h := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h
    intro he
    have hl := congrArg List.length he
    simp [msgFrame, u64Be_length] at hl

/-- **The msgappv2 stream's codec** on the connection from `frm` to `to`: from the zero state
(`newMsgAppV2Encoder`'s and `newMsgAppV2Decoder`'s); (raft-entsize §4, 2026-11-10) its frames'
encodings of bounded size when `Sz` (`V2Frame`). -/
def v2Codec (Sz : Prop) (frm to : w64) : StreamCodec where
  S := V2St
  init := ⟨W64 0, W64 0⟩
  F := V2Frame Sz frm to
  uniq h1 h2 h := V2Frame.unique h1 h2 h
  nonempty h := by
    rcases h with ⟨-, rfl, -⟩ | ⟨_, -, -, -, rfl, -⟩ | ⟨_, _, -, -, -, -, rfl, -⟩ <;> simp

/-- **A chain of frames** from `s` to `s'`: each frame from the state the previous one leads to. -/
inductive Chain (C : StreamCodec) : C.S → List (MsgWire × List w8) → C.S → Prop
  | nil (s : C.S) : Chain C s [] s
  | cons {s : C.S} {w : MsgWire} {b : List w8} {s' : C.S} {fs : List (MsgWire × List w8)}
      {s'' : C.S} : C.F s w b s' → Chain C s' fs s'' → Chain C s ((w, b) :: fs) s''

/-- A chain's bytes. -/
def chainBytes (fs : List (MsgWire × List w8)) : List w8 := (fs.map Prod.snd).flatten

@[simp] theorem chainBytes_nil : chainBytes [] = [] := rfl

@[simp] theorem chainBytes_cons (f : MsgWire × List w8) (fs : List (MsgWire × List w8)) :
    chainBytes (f :: fs) = f.2 ++ chainBytes fs := rfl

theorem chainBytes_append (fs gs : List (MsgWire × List w8)) :
    chainBytes (fs ++ gs) = chainBytes fs ++ chainBytes gs := by
  simp [chainBytes]

theorem Chain.append {C : StreamCodec} {s s' s'' : C.S} {fs gs : List (MsgWire × List w8)}
    (h1 : Chain C s fs s') (h2 : Chain C s' gs s'') : Chain C s (fs ++ gs) s'' := by
  induction h1 with
  | nil => exact h2
  | cons hf _ ih => exact Chain.cons hf (ih h2)

/-- A frame added at a chain's end. -/
theorem Chain.snoc {C : StreamCodec} {s s' s'' : C.S} {fs : List (MsgWire × List w8)}
    {w : MsgWire} {b : List w8} (h : Chain C s fs s') (hf : C.F s' w b s'') :
    Chain C s (fs ++ [(w, b)]) s'' :=
  h.append (Chain.cons hf (Chain.nil _))

/-- **Two chains from one state whose bytes extend one another are prefixes of one another.** -/
theorem Chain.agree {C : StreamCodec} {s s1 s2 : C.S} {f1 f2 : List (MsgWire × List w8)}
    {x y : List w8} (h1 : Chain C s f1 s1) (h2 : Chain C s f2 s2)
    (h : chainBytes f1 ++ x = chainBytes f2 ++ y) :
    (∃ g, f2 = f1 ++ g ∧ Chain C s1 g s2 ∧ x = chainBytes g ++ y) ∨
    (∃ g, f1 = f2 ++ g ∧ Chain C s2 g s1 ∧ y = chainBytes g ++ x) := by
  induction h1 generalizing f2 x y with
  | nil s =>
    left
    exact ⟨f2, rfl, h2, by simpa using h⟩
  | @cons s w b s' fs s'' hf hfs ih =>
    cases h2 with
    | nil =>
      right
      exact ⟨(w, b) :: fs, rfl, Chain.cons hf hfs, by simpa using h.symm⟩
    | @cons _ w2 b2 s'2 fs2 _ hf2 hfs2 =>
      simp only [chainBytes_cons, List.append_assoc] at h
      obtain ⟨rfl, rfl, rfl, hr⟩ := C.uniq hf hf2 h
      rcases ih hfs2 hr with ⟨g, rfl, hg, hx⟩ | ⟨g, rfl, hg, hy⟩
      · exact Or.inl ⟨g, rfl, hg, hx⟩
      · exact Or.inr ⟨g, rfl, hg, hy⟩

/-- The states a chain leads to from one state over the same frames agree. -/
theorem Chain.det {C : StreamCodec} {s s1 s2 : C.S} {fs : List (MsgWire × List w8)}
    (h1 : Chain C s fs s1) (h2 : Chain C s fs s2) : s1 = s2 := by
  induction h1 with
  | nil => cases h2; rfl
  | cons hf _ ih =>
    cases h2 with
    | cons hf2 hfs2 =>
      obtain ⟨-, -, rfl, -⟩ := C.uniq hf hf2 (x := []) (y := []) rfl
      exact ih hfs2

/-- A chain's bytes are empty only for the empty chain. -/
theorem Chain.bytes_nil {C : StreamCodec} {s s' : C.S} {g : List (MsgWire × List w8)}
    (h : Chain C s g s') (hb : chainBytes g = []) : g = [] := by
  cases h with
  | nil => rfl
  | cons hf _ =>
    simp only [chainBytes_cons, List.append_eq_nil_iff] at hb
    exact absurd hb.1 (C.nonempty hf)

/-- **The reader's next frame** (pure): a reader having decoded the chain `fr` (to `s`), knowing
that what it has read and some `ys` more are a prefix of the bytes of some chain `fr'` from the
same state, knows `ys` is empty or compatible with a frame from `s`. -/
theorem Chain.compat {C : StreamCodec} {s0 s s' : C.S} {fr fr' : List (MsgWire × List w8)}
    {ys z : List w8} (h : Chain C s0 fr s) (h' : Chain C s0 fr' s')
    (hp : chainBytes fr ++ ys ++ z = chainBytes fr') :
    ys = [] ∨ ∃ (w : MsgWire) (bs : List w8) (s1 : C.S) (z1 z2 : List w8),
      C.F s w bs s1 ∧ ys ++ z1 = bs ++ z2 := by
  rcases h.agree h' (x := ys ++ z) (y := []) (by simpa [List.append_assoc] using hp) with
    ⟨g, rfl, hg, hx⟩ | ⟨g, rfl, hg, hy⟩
  · cases hg with
    | nil =>
      left
      simp at hx
      exact hx.1
    | @cons _ w b s1 _ _ hf _ =>
      right
      exact ⟨w, b, s1, z, chainBytes _, hf, by simpa using hx⟩
  · left
    have hl := congrArg List.length hy
    simp at hl
    have : ys.length = 0 := by omega
    exact List.length_eq_zero_iff.mp this

/-- **The reader's decoded frame is the chain's** (pure): a reader having decoded the chain `fr`
(to `s`) and then a frame `(w, bs)` from `s`, knowing that the bytes so far are a prefix of the
bytes of some chain `fr'` from the same state, finds that frame at `fr'`'s index `fr.length`. -/
theorem Chain.frame {C : StreamCodec} {s0 s s1 s' : C.S} {fr fr' : List (MsgWire × List w8)}
    {w : MsgWire} {bs z : List w8} (h : Chain C s0 fr s) (hf : C.F s w bs s1)
    (h' : Chain C s0 fr' s') (hp : chainBytes fr ++ bs ++ z = chainBytes fr') :
    fr'[fr.length]? = some (w, bs) := by
  have hc := h.snoc hf
  rcases hc.agree h' (x := z) (y := []) (by simpa [chainBytes_append] using hp) with
    ⟨g, rfl, -, -⟩ | ⟨g, hg, hgc, hy⟩
  · simp
  · -- `fr'` is no longer: then `g`'s bytes are empty, so `g` is
    have hl := congrArg List.length hy
    simp at hl
    have hgb : chainBytes g = [] := List.length_eq_zero_iff.mp (by omega)
    have := hgc.bytes_nil hgb
    subst this
    simp only [List.append_nil] at hg
    rw [← hg]
    simp

end pure

/-! ## The registry, the deposits, the protocol -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

def streamN : Namespace := nroot.@"rafthttp_stream"

/-- A stream type's endpoint (`streamType.endpoint`: `path.Join(RaftStreamPrefix, ...)`). -/
def StreamTy.endpoint : StreamTy → GoString
  | .msgAppV2 => go!"/raft/stream/msgapp"
  | .message => go!"/raft/stream/message"

/-- The codec of a stream of type `t` from `frm` to `to` (raft-entsize §4: the msgappv2 frames'
encodings of bounded size when `Sz`). -/
def StreamTy.codec (Sz : Prop) : StreamTy → w64 → w64 → StreamCodec
  | .msgAppV2, frm, to => v2Codec Sz frm to
  | .message, _, _ => msgCodec

/-- The path of the stream of type `t` read by `rid` (`streamReader.dial`'s
`path.Join(t.endpoint(), rid.String())`, `streamPath_join`). -/
def streamPath (t : StreamTy) (rid : w64) : GoString := t.endpoint ++ go!"/" ++ types.idStr rid

/-- The prober's path (`ProbingPrefix`'s value, `"/raft/probing"`; rafthttp stage 6c). -/
def probingPath : GoString := go!"/raft/probing"

/-- The stream handler's mux pattern (`RaftStreamPrefix + "/"`, `transport.go:164`): the requests
under it are the stream handler's (http-boundary-fix, independent review, 2026-11-14). -/
def streamPfx : GoString := go!"/raft/stream/"

/-- A path under the stream prefix is not the prober's. -/
theorem streamPfx_ne_probing (p : GoString) (h : streamPfx <+: p) : p ≠ probingPath := by
  intro hp; subst hp; revert h; decide

/-- A stream endpoint's segments. -/
def StreamTy.segs : StreamTy → List (List w8)
  | .msgAppV2 => [go!"raft", go!"stream", go!"msgapp"]
  | .message => [go!"raft", go!"stream", go!"message"]

theorem StreamTy.segs_plain (t : StreamTy) : ∀ s ∈ t.segs, path.plainSeg s := by
  cases t <;> decide

theorem StreamTy.endpoint_segs (t : StreamTy) : t.endpoint = path.segsPath t.segs := by
  cases t <;> decide

/-- `RaftStreamPrefix = path.Join(RaftPrefix, "stream")` (`http.go`). -/
theorem raftStreamPrefix_join : path.joinModel [go!"/raft", go!"stream"] = go!"/raft/stream" := by
  decide

/-- `t.endpoint() = path.Join(RaftStreamPrefix, ...)` (`stream.go`). -/
theorem StreamTy.endpoint_join (t : StreamTy) :
    path.joinModel [go!"/raft/stream", (t.segs.getLast? ).getD []] = t.endpoint := by
  cases t <;> decide

/-- **The stream's path**: `path.Join(t.endpoint(), rid.String())`, of the segments
`/raft/stream/<type>/<rid>`. -/
theorem streamPath_segs (t : StreamTy) (rid : w64) :
    streamPath t rid = path.segsPath (t.segs ++ [types.idStr rid]) := by
  rw [streamPath, path.segsPath_snoc, StreamTy.endpoint_segs]; rfl

theorem streamPath_join (t : StreamTy) (rid : w64) :
    path.joinModel [t.endpoint, types.idStr rid] = streamPath t rid := by
  rw [StreamTy.endpoint_segs, streamPath_segs]
  exact path.joinModel_segs _ _ (by cases t <;> simp [StreamTy.segs]) t.segs_plain
    (types.idStr_plain rid)

/-- **The stream handler's reading of the path**: its `Base` is the reader's id string. -/
theorem streamPath_base (t : StreamTy) (rid : w64) :
    path.baseModel (streamPath t rid) = types.idStr rid := by
  show path.baseModel (t.endpoint ++ [path.slash] ++ types.idStr rid) = _
  exact path.baseModel_seg _ _ (types.idStr_plain rid)

/-- **The stream handler's reading of the path**: its `Dir` is the endpoint. -/
theorem streamPath_dir (t : StreamTy) (rid : w64) :
    path.dirModel (streamPath t rid) = t.endpoint := by
  show path.dirModel (t.endpoint ++ [path.slash] ++ types.idStr rid) = _
  rw [StreamTy.endpoint_segs]
  exact path.dirModel_segs _ _ (by cases t <;> simp [StreamTy.segs]) t.segs_plain
    (types.idStr_plain rid)

end defs

section defsG1
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The registry** (an invariant): its authority. -/
def streamRegInv (Rh : RaftHttp GF) : IProp GF :=
  inv streamRegN iprop(∃ m : GMap GName StreamKey, ghostMapAuth Rh.γreg 1 m)

instance streamRegInv_persistent (Rh : RaftHttp GF) : Persistent (streamRegInv Rh) := by
  unfold streamRegInv; infer_instance

end defsG1

/-! ## `/members` answers (pure; #84 O-2, 2026-12-04) -/

section members

/-- The path of etcd's peer members handler (`etcdhttp.peerMembersPath`, `"/members"`), which `bootstrap`'s
`getClusterFromRemotePeers` asks of every other member (`GET <peer>/members`, `cluster_util.go:76-123`). -/
def membersPath : GoString := go!"/members"

/-- **One step of a JSON lexer that tracks nesting** (pure): the state is the nesting depth (`[`, `{` open one level,
`]`, `}` close one), whether the byte is inside a string, and whether the previous byte was a string's `\`. On a valid
JSON text (the only texts `json.Unmarshal` decodes) the depth after a byte outside every string is the number of
containers open there. -/
def jsonLexStep : Nat × Bool × Bool → w8 → Nat × Bool × Bool
  | (d, true, true), _ => (d, true, false)
  | (d, true, false), c =>
    if c = 92#8 then (d, true, true) else if c = 34#8 then (d, false, false) else (d, true, false)
  | (d, false, _), c =>
    if c = 34#8 then (d, true, false)
    else if c = 91#8 ∨ c = 123#8 then (d + 1, false, false)
    else if c = 93#8 ∨ c = 125#8 then (d - 1, false, false)
    else (d, false, false)

/-- The lexer's state after the bytes `bs`, from the start of a text. -/
def jsonLex (bs : List w8) : Nat × Bool × Bool := bs.foldl jsonLexStep (0, false, false)

/-- **A JSON array one of whose elements is `null`** (pure, lexical): after JSON whitespace (the encoding/json
model's `JsonScan.spB`: space, tab, LF, CR) the text starts with `[`, and some `[` or `,` outside every string
leaves the lexer at depth 1 (it is the top array's opening bracket or one of its separators) and is followed, after
whitespace, by `null`. On a valid JSON text this is exactly "the top-level value is an array with a `null`
element": what Go's `json.Unmarshal` into `[]*membership.Member` turns into a nil element (a `null` element is a
nil pointer; any other element is an object, a non-nil `*Member`, or a type error, which `Unmarshal` returns). -/
def membersNullElem (w : List w8) : Prop :=
  (w.dropWhile JsonScan.spB).head? = some 91#8 ∧
    ∃ i : Nat, (w[i]? = some 91#8 ∨ w[i]? = some 44#8) ∧ jsonLex (w.take (i + 1)) = (1, false, false) ∧
      go!"null" <+: (w.drop (i + 1)).dropWhile JsonScan.spB

/-- **A `/members` answer `bootstrap` cannot crash on** (pure, a definition over JSON's syntax; #84 O-2, Upamanyu's
decision #84 7396694380: until then the answers at a peer address were only etcd's by the opaque `httpPeerSvc`):
the body does not decode as a JSON `[]*membership.Member` holding `nil`. Either it does not decode as that type, or
it decodes to a list with no nil entry: it is not a JSON array with a `null` element (`membersNullElem`).
`getClusterFromRemotePeers` never reads the status, and `membership.NewClusterFromMembers` dereferences every element
(`nonissues/etcd-bootstrap-members-null-panic.md`). etcd's members handler meets it (`json.NewEncoder(w).Encode` of
`cluster.Members()`, whose elements are clones, never nil: a list of objects, or `null`), and so do Go's mux bodies
(`membersBodyOk_notFound`, `membersBodyOk_redir`). -/
def membersBodyOk (w : List w8) : Prop := ¬ membersNullElem w

end members

/-! ## `/leases/internal` answers (pure; #89 Q1, 2026-12-04) -/

section leaseInternal

/-- The path of etcd's peer lease handler's time-to-live endpoint (`leasehttp.LeaseInternalPrefix`,
`"/leases/internal"`), which a member's `leaseTimeToLive` asks of the leader (`leasehttp.TimeToLiveHTTP`,
`POST <leader>/leases/internal`). -/
def leaseInternalPath : GoString := go!"/leases/internal"

/-- **A `/leases/internal` answer a forwarding member can use** (pure; #89 Q1, #85 7420890644): the body is
protobuf-go's encoding of a `leasepb.LeaseInternalResponse` (`EtcdPb.leaseIntRespEnc`, which is
`pbEncC pbLeaseIntRespC`) whose `LeaseTimeToLiveResponse` and its `Header` are set, so `TimeToLiveHTTP`'s
`proto.Unmarshal` gives a response it can dereference. etcd's lease handler meets it on its `200`
(`proto.Marshal` of `&leasepb.LeaseInternalResponse{LeaseTimeToLiveResponse: {Header: {}, ...}}`). (T5(b),
2026-12-05, ledger) Its unknown fields valid at every level (`leaseIntRespUfValid`, what `proto.Marshal`'s `roC`
gives), so that `proto.Unmarshal` of `w` gives `c` back (`UnmarshalPb`'s uniqueness clause) and the set
`LeaseTimeToLiveResponse` is what the client dereferences. -/
def leaseTTLBodyOk (w : List w8) : Prop :=
  ∃ c : EtcdPb.LeaseIntRespC, w = EtcdPb.leaseIntRespEnc c ∧ EtcdPb.leaseIntRespUfValid c ∧
    ∃ t h, c.ttlResp = some t ∧ t.header = some h

/-- **A `/leases` answer a forwarding member can use** (pure; #90 R2 (D)(a), coordinator-E #84 7643037197, on
`leaseTTLBodyOk`'s pattern): the body is protobuf-go's encoding of a `LeaseKeepAliveResponse` `c` whose unknown fields
are valid (`leaseKeepAliveRespUfValid`, what `proto.Marshal`'s `roC` gives), so that `RenewHTTP`'s `proto.Unmarshal`
gives `c` back (`UnmarshalPb`'s uniqueness clause) and never fails. etcd's lease handler meets it on its `200`
(`proto.Marshal` of `&pb.LeaseKeepAliveResponse{ID: ..., TTL: ...}`). -/
def leaseKABodyOk (w : List w8) : Prop :=
  ∃ c : EtcdPb.LeaseKeepAliveRespC, w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c

end leaseInternal

section pureWand
variable {GF : BundledGFunctors}

/-- A wand from a pure premise to a persistent proposition is persistent (by cases on the premise; as
`srvNet_pureWand_persistent`): `raftProto.req`'s grant-witness clause (#90 R2 (A)). -/
theorem raftProto_pureWand_persistent (φ : Prop) (P : IProp GF) [Persistent P] :
    Persistent iprop(⌜φ⌝ -∗ P) := by
  constructor
  by_cases h : φ
  · iintro H
    ihave #HP := H $$ %h
    imodintro
    iintro %_
    iexact HP
  · iintro -
    imodintro
    iintro %h'
    exact absurd h' h

end pureWand

attribute [local instance] raftProto_pureWand_persistent

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]


/-- The network's registry (`netNames_alloc`'s) is `netRh`'s. -/
theorem streamRegInv_netRh (γn : NetNames GF) :
    inv streamRegN iprop(∃ m : GMap GName StreamKey, ghostMapAuth γn.reg 1 m) ⊢
      streamRegInv (netRh γn) := by
  iintro H
  unfold streamRegInv netRh
  iexact H

/-- **The ticket `γk`'s connection is `c`** (persistent). -/
def streamReg (Rh : RaftHttp GF) (γk : GName) (c : StreamKey) : IProp GF :=
  ghostMapElem Rh.γreg γk DFrac.discard c

instance streamReg_persistent (Rh : RaftHttp GF) (γk : GName) (c : StreamKey) :
    Persistent (streamReg Rh γk c) := by
  unfold streamReg; infer_instance

/-! ### The renewal registry (`leasehttp`'s names; #90 R2, moved from `leasehttp/RenewProto.lean`, session 5,
2026-12-12, texts unchanged): a forwarded renewal's send time `oτ0`, bound to its request's ticket, for
`raftProto`'s `/leases` clauses (ledger "2026-12-11 R2", text 3). -/

namespace leasehttp

/-- **The ticket `γk`'s renewal was sent at `oτ0`, by a member that has seen the grant of `og`** (persistent): the
registry `γr`'s entry (#90 R2 (A), E #84 7679383217: `og`, the id whose grant's witness the request carries). -/
def renewSentG (γr γk : GName) (oτ0 : Option Nat) (og : Option w64) : IProp GF :=
  ghostMapElem γr γk DFrac.discard (oτ0, og)

instance renewSentG_persistent (γr γk : GName) (oτ0 : Option Nat) (og : Option w64) :
    Persistent (renewSentG (GF := GF) γr γk oτ0 og) := by
  unfold renewSentG; infer_instance

/-- **The ticket `γk`'s renewal was sent at `oτ0`** (persistent): the registry `γr`'s entry, of any grant witness. -/
def renewSent (γr γk : GName) (oτ0 : Option Nat) : IProp GF :=
  iprop(∃ og : Option w64, renewSentG γr γk oτ0 og)

instance renewSent_persistent (γr γk : GName) (oτ0 : Option Nat) :
    Persistent (renewSent (GF := GF) γr γk oτ0) := by
  unfold renewSent; infer_instance

theorem renewSent_of_G (γr γk : GName) (oτ0 : Option Nat) (og : Option w64) :
    renewSentG (GF := GF) γr γk oτ0 og ⊢ renewSent γr γk oτ0 := by
  iintro H; unfold renewSent; iexists og; iexact H

/-- **One registration per ticket.** -/
theorem renewSentG_agree (γr γk : GName) (o o' : Option Nat) (g g' : Option w64) :
    ⊢ renewSentG (GF := GF) γr γk o g -∗ renewSentG γr γk o' g' -∗ ⌜o = o' ∧ g = g'⌝ := by
  unfold renewSentG
  iintro H1 H2
  ihave %h := ghostMapElem_agree $$ H1 H2
  ipureintro; exact Prod.mk.inj h

/-- **Allocate a renewal's ticket**, registered at the send time `oτ0`. -/
theorem renew_ticket_alloc (γr : GName) (oτ0 : Option Nat) (og : Option w64) (E : CoPset) (HE : ↑renewRegN ⊆ E) :
    ⊢ renewRegInv (GF := GF) γr ={E}=∗ ∃ γk, http.reqTicket γk ∗ renewSentG γr γk oτ0 og ∗ renewSent γr γk oτ0 := by
  iintro #Hinv
  unfold renewRegInv
  iinv Hinv with ⟨%m, >Ha⟩ Hclose
  obtain ⟨l, hl⟩ := m.finite
  imod dghostVar_alloc_strong (GF := GF) () (· ∉ l) (pred_infinite_not_mem l) with ⟨%γk, %Hγk, Ht⟩
  have Hm : m.lookup γk = none := by
    cases h : m.lookup γk with
    | none => rfl
    | some _ => exact absurd (hl γk (by simp [h])) Hγk
  imod ghost_map_insert_persist γk (oτ0, og) Hm $$ Ha with ⟨Ha, #Hr⟩
  imod Hclose $$ [Ha] with -
  · inext; iexists _; iexact Ha
  imodintro
  iexists γk
  isplitl [Ht]
  · unfold http.reqTicket; iexact Ht
  · isplitr
    · unfold renewSentG; iexact Hr
    · iapply renewSent_of_G γr γk oτ0 og; unfold renewSentG; iexact Hr

/-- **One send time per ticket**: two registrations of a ticket agree. -/
theorem renewSent_agree (γr γk : GName) (o o' : Option Nat) :
    ⊢ renewSent (GF := GF) γr γk o -∗ renewSent γr γk o' -∗ ⌜o = o'⌝ := by
  unfold renewSent
  iintro ⟨%g, H1⟩ ⟨%g', H2⟩
  ihave %h := renewSentG_agree γr γk o o' g g' $$ H1 H2
  ipureintro; exact h.1

end leasehttp

/-- **The `i`-th frame's deposit** for the reader of tokens `γw` (persistent): the message's
one-shot part, until the reader takes it with its token `i`. -/
def streamDeposit (N : NetPayload GF) (γw : GName) (i : Nat) (st : MsgSt) : IProp GF :=
  inv streamN iprop(N.O st ∨ ghostMapElem γw i (DFrac.own 1) ())

instance streamDeposit_persistent (N : NetPayload GF) (γw : GName) (i : Nat) (st : MsgSt) :
    Persistent (streamDeposit N γw i st) := by
  unfold streamDeposit; infer_instance

/-- **What the `i`-th frame of content `w` carries** (persistent): nothing for a link heartbeat
(the reader drops it), else a message of that content to `rid`, not a snapshot, without
responses, with `□ P` and its deposit. -/
def frameDep (N : NetPayload GF) (γw : GName) (rid : w64) (i : Nat) (w : MsgWire) : IProp GF :=
  iprop(⌜isHB w.msg⌝ ∨ ∃ st : MsgSt, ⌜wireOf st = w ∧ st.msg.To' = rid ∧
    st.msg.Type' ≠ MsgSnap ∧ st.resps = []⌝ ∗ □ N.P st ∗ streamDeposit N γw i st)

instance frameDep_persistent (N : NetPayload GF) (γw : GName) (rid : w64) (i : Nat)
    (w : MsgWire) : Persistent (frameDep N γw rid i w) := by
  unfold frameDep; infer_instance

/-- **The bytes `w` of a stream** of codec `C` to `rid` with the tokens `γw` (persistent): a
prefix of a chain from the initial state, each frame carrying its `frameDep`. -/
def streamSent (C : StreamCodec) (N : NetPayload GF) (γw : GName) (rid : w64) (w : List w8) :
    IProp GF :=
  iprop(∃ (fr : List (MsgWire × List w8)) (s : C.S), ⌜Chain C C.init fr s ∧ w <+: chainBytes fr⌝ ∗
    [∗list] i ↦ f ∈ fr, frameDep N γw rid i f.1)

instance streamSent_persistent (C : StreamCodec) (N : NetPayload GF) (γw : GName) (rid : w64)
    (w : List w8) : Persistent (streamSent C N γw rid w) := by
  unfold streamSent; infer_instance

/-- **A stream request of ticket `γk`** (persistent): its connection registered, its path the
stream's, (stage 6d) its reader a member other than the one owning the request's host, (D22
J-T, W8) its `X-PeerURLs` header the reader's peer URLs (the stream handler passes them to
`AddRemote` when the reader is no peer). -/
def streamReq (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) : IProp GF :=
  iprop(∃ c : StreamKey, streamReg Rh γk c ∗ ⌜R.path = streamPath c.2.1 c.2.2 ∧
    Rh.member c.2.2 ∧ c.2.2 ≠ Rh.owner R.host ∧ peerURLsHdrOk Rh c.2.2 R.hdr⌝)

instance streamReq_persistent (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) :
    Persistent (streamReq Rh R γk) := by
  unfold streamReq; infer_instance

/-- **A stream response's protocol** (persistent): a `200`'s bytes are those of the stream of the
request's registered connection, from the member owning the request's host to its reader. -/
def streamResp (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (st : w64) (w : List w8) :
    IProp GF :=
  iprop(⌜st = W64 200⌝ → ∃ c : StreamKey, streamReg Rh γk c ∗
    streamSent (c.2.1.codec True (Rh.owner R.host) c.2.2) Rh.γn.N c.1 c.2.2 w)

instance streamResp_persistent (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (st : w64)
    (w : List w8) : Persistent (streamResp Rh R γk st w) := by
  unfold streamResp; infer_instance

/-- **A raft member's response headers** (2026-10-23, rafthttp stage 5e): `X-Server-Version` unset
or a version that parses (the stream reader's `serverVersion` parses it with `semver.MustParse`;
the handlers set it to `version.Version` or not at all). -/
def verHdrOk (hs : List (GoString × GoString)) : Prop :=
  http.hdrGet hs go!"X-Server-Version" = "" ∨ apply.semverValid (http.hdrGet hs go!"X-Server-Version")

theorem verHdrOk_nil : verHdrOk [] := Or.inl rfl

/-- The empty Go string (as a Lean literal, `""`) is the empty byte list. -/
theorem goString_empty : (("" : String) : GoString) = [] := by
  simp [stringToGoString]

/-- Setting another header keeps `X-Server-Version`. -/
theorem verHdrOk_set (hs : List (GoString × GoString)) (k v : GoString)
    (hk : http.canonKey k ≠ http.canonKey go!"X-Server-Version") (h : verHdrOk hs) :
    verHdrOk (http.hdrSet hs k v) := by
  unfold verHdrOk at *
  rw [http.hdrGet_hdrSet_ne _ _ _ _ hk]
  exact h

/-- `Set` of one of the raft handlers' response headers (a fixed token key) to a value Go carries
unchanged keeps `respHdrsOk`. -/
theorem respHdrsOk_set_raft (hs : List (GoString × GoString)) (k v : GoString)
    (hk : k = go!"X-Etcd-Cluster-ID" ∨ k = go!"Allow" ∨ k = go!"X-Server-Version")
    (h : http.respHdrsOk hs) (hv : http.hdrValOk v) : http.respHdrsOk (http.hdrSet hs k v) := by
  apply http.respHdrsOk_hdrSet _ _ _ h _ hv
  rcases hk with rfl | rfl | rfl <;> decide

/-- The snapshot handler's path (`RaftSnapshotPrefix`'s value, `"/raft/snapshot"`; rafthttp stage
6c). -/
def snapPath : GoString := go!"/raft/snapshot"

/-- (renewhttp-fix, 2026-12-03) **A request carrying a cluster id** (`X-Etcd-Cluster-ID` set): what
rafthttp's senders always set (`createPostRequest`, the stream reader's `dial`) and its pipeline, stream and
snapshot handlers check first (`checkClusterCompatibilityFromHeader`: a `412` without the cluster's id), and
what etcd's names-only peer clients never set (`http.namesOnlyReq`). -/
def clusterHdrOk (hs : List (GoString × GoString)) : Prop :=
  http.hdrGet hs go!"X-Etcd-Cluster-ID" ≠ ""

/-- The handlers' check passed (`X-Etcd-Cluster-ID` the cluster's id, as the handler sees it): the
client's headers carry a cluster id. -/
theorem clusterHdrOk_of_check {hc hs : List (GoString × GoString)} {cid : w64}
    (hv : http.reqHdrView hc hs) (h : http.hdrGet hs go!"X-Etcd-Cluster-ID" = types.idStr cid) :
    clusterHdrOk hc := by
  intro he
  have hk : http.canonKey go!"X-Etcd-Cluster-ID" ∉ http.reqTpKeys := by decide
  have h2 := hv _ hk
  rw [he, h] at h2
  have h3 : types.idStr cid = [] := by
    rw [h2]; simp [http.owsTrim, stringToGoString]
  unfold types.idStr at h3
  exact types.hexNatF_ne_nil _ _ (by omega) h3

/-- A request whose `X-Etcd-Cluster-ID` is a member id's string carries a cluster id. -/
theorem clusterHdrOk_of_idStr {hs : List (GoString × GoString)} {cid : w64}
    (h : http.hdrGet hs go!"X-Etcd-Cluster-ID" = types.idStr cid) : clusterHdrOk hs := by
  intro he
  rw [he] at h
  have h3 : types.idStr cid = [] := by
    rw [← h]; simp [stringToGoString]
  unfold types.idStr at h3
  exact types.hexNatF_ne_nil _ _ (by omega) h3

/-- A names-only client's request carries no cluster id. -/
theorem not_clusterHdrOk_namesOnly {R : http.HReq} (h : http.namesOnlyReq R) : ¬ clusterHdrOk R.hdr := by
  intro hc
  apply hc
  apply http.hdrGet_of_keys _ _ _ h.2.1
  decide

/-- **A snapshot request** (rafthttp stage 6c; defined 2026-10-24, stage 7b, D42, was opaque): a
`POST` to the snapshot path from another member (`fromOkAt`, as a pipeline request's), with a
streamed body (`snapStreamed`), whose contract is `snapSReq`'s; (http-boundary-fix, 2026-11-14)
without an idempotency key (`http.noIdemKey`, as a pipeline request's). -/
def snapReq (Rh : RaftHttp GF) (R : http.HReq) (_γk : GName) : IProp GF :=
  iprop(⌜fromOkAt Rh (Rh.owner R.host) R.hdr ∧ http.noIdemKey R.hdr⌝)

instance snapReq_persistent (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) :
    Persistent (snapReq Rh R γk) := by
  unfold snapReq; infer_instance

/-- **The raft protocol's streamed requests** (D42): the snapshot's `POST`s, (renewhttp-fix,
2026-12-03) carrying a cluster id (`clusterHdrOk`: a names-only client's `POST` there has a fixed body). -/
def snapStreamed (R : http.HReq) : Prop :=
  R.meth = go!"POST" ∧ R.path = snapPath ∧ clusterHdrOk R.hdr

/-- **A snapshot request's body** (persistent; D42, stage 7b): every prefix of its stream is
comparable with the frame of an encoding `bs` of a message `st` (`Pre`), and every complete stream
is that frame followed by a bbolt image of some `D` (`Φ`), `st` a `MsgSnap` of a snapshot of index
`i` for the member owning the request's host, without responses; with `□ N.P st`, the deposit of
its one-shot part under the request's ticket (`pipeDeposit`, as a pipeline request's: the handler
withdraws it once) and the image's certificate `□ N.img i D`. The sender's body is
`io.MultiReader` of the envelope's buffer and the merged message's reader (`readerStreams`), whose
stream contract is this one; what the handler decodes of the prefix is `st`, and what
`SaveDBFrom` saves of the rest an image of `D`.

(#88, the fix of `SaveDBFrom`'s receipt, coordinator-E 7453319411) **The images' txid is at most `T`,
with `⧖ T`**: every complete stream's image has its txid at most `T` (`boltImageLe t T`, beside
`boltImage t D` in `Φ`'s clause), and `⧖ T` is the time receipt of the sender's read transaction
(bbolt's `boltTx_le`, carried by the proved sender chain: `Tx.WriteTo`, `snapshot.WriteTo`,
`newSnapshotReaderCloser`, `createMergedSnapshotMessage`, `netSnapBundle`, `snapBundleTo`,
`Transport.SendSnapshot`, `snapshotSender.send`). The receiver's `SaveDBFrom` takes the two for the
saved file's receipt. Sound because a time receipt is a fact of the run, not of a machine
(`notes/axiom-review/savedbfrom-rcpt.md`, "Fix"; the non-author review of receipts' globality), under
these conditions:
1. **One distributed adequacy.** Every machine of the theorem using the transfer is proved under one
   `GooseGlobalGS` (Perennial's `goose_dist_*`/`dist_soundness`, or one process): the receipts are its
   one counter of the steps of all machines, whose bound `receiptBound GF` is one number. Composing
   per-machine adequacy results would make a transferred `⧖` meaningless.
2. **Only counted steps mint `⧖`.** `T`'s receipt comes from bbolt's invariant (every commit a
   counted step); no axiom (the http boundary, `SaveDBFrom`) produces `⧖ T` or `boltImageRcpt` from
   data or on receipt of a message: `SaveDBFrom` only consumes `⧖ T`.
3. **`T` is tied to the bytes by the sender** (the condition that matters most): `T` is bound in the
   same existential as `Φ`'s clause, `Φ` fixed by the sender with `T` (the pipe's reader's contract
   is made with `T` before the write); never a free-standing `∃ T, ⧖ T` with the txid relation supplied
   elsewhere, which would let a receipt of a small `T` vouch for a stream of another origin.
4. **The receiver keeps it persistently** (`boltImageRcpt`, `fileRcpt`: "txid ≤ c with `⧖ c`"): a `⧖`
   may be duplicated on any number of machines; nothing converts it to `⧗`.
5. **A lower bound only**: `⧖ T` says the run's step count reached `T` (`T < receiptBound GF`); the
   receiver may not read it as a bound on its own steps or on the time since its restart. -/
def snapSReq (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (Pre Φ : List w8 → Prop) :
    IProp GF :=
  iprop(∃ (st : MsgSt) (bs : List w8) (sn : SnapshotM) (D : backend.Data) (T : Nat),
    ⌜MsgWireOk st bs ∧ MsgEnc st bs ∧ bs.length < 2 ^ 63 ∧ st.msg.To' = Rh.owner R.host ∧
      st.msg.Type' = MsgSnap ∧ st.snap = some sn ∧ st.resps = [] ∧
      (∀ x, Pre x → x <+: msgFrame bs ∨ msgFrame bs <+: x) ∧
      (∀ x, Φ x → ∃ t, x = msgFrame bs ++ t ∧ backend.boltImage t D ∧ backend.boltImageLe t T)⌝ ∗
    ⧖ T ∗ □ Rh.γn.N.P st ∗ pipeDeposit Rh.γn.N γk st ∗ □ Rh.γn.N.img sn.Metadata'.Index' D)

instance snapSReq_persistent (Rh : RaftHttp GF) (R : http.HReq) (γk : GName)
    (Pre Φ : List w8 → Prop) : Persistent (snapSReq Rh R γk Pre Φ) := by
  unfold snapSReq; infer_instance

/-- **What a raft member's protocol asks of a request, purely** (lease 7(b) Phase A, 2026-12-09, coordinator-E #84
7554378994): a `POST` to the lease handler's time-to-live path (`leaseInternalPath`) carries a `LeaseInternalRequest`
with its `LeaseTimeToLiveRequest` set (`leaseTTLReqOk`), which the handler dereferences
(`nonissues/etcd-leasehttp-internal-nil-ttlreq-panic.md`). Its senders: `TimeToLiveHTTP` (whose body always has it,
also as a names-only request, `http.namesOnlyReq`). -/
abbrev raftLeaseReqOk (R : http.HReq) : Prop :=
  R.meth = go!"POST" ∧ R.path = leaseInternalPath → leaseTTLReqOk R.body

/-- **What a raft member's answer claims, purely** (`raftProto.resp`'s pure part; #89 Q1, 2026-12-04, gathered in
one definition so that a new clause edits only this file): a `/raft` or snapshot answer is not a `403`, no answer is
a `410`, a `GET /members` answer of any status is `membersBodyOk` and (P1 of #85) `membersElemsOk`, and a `200`
to a `POST /leases/internal` is `leaseTTLBodyOk`; (#90 R2 (D)(a), 2026-12-12) a `200` to a `POST /leases` is
`leaseKABodyOk`. -/
abbrev raftRespOk (R : http.HReq) (st : w64) (w : List w8) : Prop :=
  (R.path = go!"/raft" ∨ R.path = snapPath → st ≠ W64 403) ∧ st ≠ W64 410 ∧
    (R.meth = go!"GET" ∧ R.path = membersPath → membersBodyOk w ∧ membersElemsOk w) ∧
    (R.meth = go!"POST" ∧ R.path = leaseInternalPath ∧ st = W64 200 → leaseTTLBodyOk w) ∧
    (R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 200 → leaseKABodyOk w)

/-- **A raft member's address's protocol** (stage 4: the pipeline's part; stage 5a: the streams';
stage 6c: the prober's): a `POST` to `/raft` is a pipeline request, a `GET` of another path than
the prober's (`probingPath`) a stream request; a `/raft` response is not a `403` (the status
`errMemberRemoved` is reported for, which no member of a static cluster answers; 2026-10-24,
stage 7d: nor a snapshot response, whose handler's statuses are `204`, `400`, `405`, `412`, `500`
and a `writerToResponse`'s, none here), and a `200` of
a `GET` under the stream handler's pattern (`streamPfx`) is a stream's (`streamResp`; was: of any
path but the prober's, which etcd's other peer handlers' `200`s, `/members`, `/version`, the
leasehttp handlers', did not meet: #84 O-4, 2026-12-04), a
`POST` to the snapshot path a snapshot sender's (`snapReq`), (D42) with a streamed body
(`snapStreamed`, its contract `snapSReq`); its response headers are `verHdrOk`. The prober's `GET`s (`addPeerToProber`'s axiom) and their
answers (`probing.NewHandler`'s) are anything else. (http-boundary-fix, independent review,
2026-11-14) A `GET` is a stream request only under the stream handler's pattern (`streamPfx`; was:
any path but the prober's), so etcd's own names-only `GET`s of `/version` and `/members` (the
version monitor, bootstrap) are in the protocol with no premise, as the prober's are; the mux
answers them `404`. (renewhttp-fix, 2026-12-03) Each of the three premises, and `streamed`, is of a
request carrying a cluster id (`clusterHdrOk`), which the handlers check before they use the premise: so
etcd's names-only peer clients' requests (`leasehttp.RenewHTTP`'s `POST`, at any path) are in the
protocol with no premise and none is streamed (`raftProto_namesOnlyOk`, which `http.reserve` asks). (#84 O-2,
2026-12-04, Upamanyu's decision #84 7396694380) An answer to a `GET` of the members handler's path (`membersPath`),
of any status, the server's own answers included (#85 T4, 2026-12-04: until then only of a status the server stack
does not make itself, `http.srvStatuses`; their bodies, `http.srvAnswers`, are not JSON arrays,
`membersBodyOk_srvAnswers`), has a body `bootstrap` cannot crash on (`membersBodyOk`) and (P1 of #85, 2026-12-04, coordinator-E 7421090032)
whose elements the encoding/json model decodes without getting stuck (`membersElemsOk`,
`notes/axiom-review/raftproto-members-elemsok.md`): keyed on the path and the
method, not the status, since `getClusterFromRemotePeers` never reads the status (`raftProto_resp_members`, the
client's law). (#89 Q1, 2026-12-04) A `200` to a `POST` of the lease
handler's time-to-live path (`leaseInternalPath`) is `leaseTTLBodyOk`, what `leaseTimeToLive` decodes
(`raftProto_resp_leaseInternal`, the client's law). The pure clauses are `raftRespOk`. -/
def raftProto (Rh : RaftHttp GF) : http.Proto GF where
  req R γk := iprop((⌜R.meth = go!"POST" ∧ R.path = go!"/raft" ∧ clusterHdrOk R.hdr⌝ → pipeReq Rh R γk) ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path ∧ clusterHdrOk R.hdr⌝ → streamReq Rh R γk) ∗
    (⌜R.meth = go!"POST" ∧ R.path = snapPath ∧ clusterHdrOk R.hdr⌝ → snapReq Rh R γk) ∗
    ⌜raftLeaseReqOk R⌝ ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases"⌝ →
      ∃ (oτ0 : Option Nat) (og : Option w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 og ∗ lease.realTimeLbX oτ0 ∗
        ⌜∀ i, og = some i → R.body = EtcdPb.leaseKeepAliveReqEnc ⟨i, []⟩⌝ ∗
        (∀ i : w64, ⌜og = some i⌝ -∗ Rh.γn.N.grantW i)))
  req_pers R γk := by
    haveI : ∀ i, Persistent (Rh.γn.N.grantW i) := Rh.γn.N.grantW_pers
    infer_instance
  resp R γk st w := iprop(⌜raftRespOk R st w⌝ ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk st w) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 200⌝ →
      □ ∀ (c : EtcdPb.LeaseKeepAliveRespC) (oτ0 : Option Nat),
        ⌜w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝ -∗
        leasehttp.renewSent Rh.γn.rnw γk oτ0 -∗
        ⌜0 < sint.Z c.ttl⌝ ∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ Rh.γn.N.renewP c.id (τ0 : Rat) c.ttl) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 404⌝ →
      □ ∀ (oτ0 : Option Nat) (i : w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 (some i) -∗ Rh.γn.N.nfP i))
  resp_pers R γk st w := by infer_instance
  rhdr _ hs := verHdrOk hs
  streamed R := snapStreamed R
  sreq R γk Pre Φ := snapSReq Rh R γk Pre Φ
  sreq_pers R γk Pre Φ := by infer_instance

/-- (renewhttp-fix, 2026-12-03) **The raft protocol admits etcd's names-only clients' requests**
(`http.Proto.namesOnlyOk`, which `http.reserve` asks): such a request carries no cluster id
(`not_clusterHdrOk_namesOnly`), so no premise of `req` and not `streamed` applies to it. -/
theorem raftProto_namesOnlyOk (Rh : RaftHttp GF) : (raftProto Rh).namesOnlyOk := by
  intro R hR
  have hc := not_clusterHdrOk_namesOnly hR
  refine ⟨fun h => hc (show snapStreamed R from h).2.2, fun γk => ?_⟩
  show ⊢ iprop((⌜R.meth = go!"POST" ∧ R.path = go!"/raft" ∧ clusterHdrOk R.hdr⌝ → pipeReq Rh R γk) ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path ∧ clusterHdrOk R.hdr⌝ → streamReq Rh R γk) ∗
    (⌜R.meth = go!"POST" ∧ R.path = snapPath ∧ clusterHdrOk R.hdr⌝ → snapReq Rh R γk) ∗
    ⌜raftLeaseReqOk R⌝ ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases"⌝ →
      ∃ (oτ0 : Option Nat) (og : Option w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 og ∗ lease.realTimeLbX oτ0 ∗
        ⌜∀ i, og = some i → R.body = EtcdPb.leaseKeepAliveReqEnc ⟨i, []⟩⌝ ∗
        (∀ i : w64, ⌜og = some i⌝ -∗ Rh.γn.N.grantW i)))
  iintro
  isplitr
  · iintro %h; exact absurd h.2.2 hc
  isplitr
  · iintro %h; exact absurd h.2.2 hc
  isplitr
  · iintro %h; exact absurd h.2.2 hc
  isplitr
  · ipureintro; exact fun h => hR.2.2.1 h
  · iintro %h; exact absurd h hR.2.2.2

/-- The raft network's HTTP network: every address's protocol is a raft member's. -/
def raftHttpNet (Rh : RaftHttp GF) : http.HttpNet GF := ⟨fun _ => raftProto Rh⟩

/-- (#90 R2 (iv-b)) **The network's not-found evidence is vacuous** (every `nfP i` holds): a network whose peer
addresses do not route `/leases` to the lease handler (`srvNet_nfP_vac`, `γ.lr = false`), so that a `404` to a
`POST /leases` (a mux's own) is in `raftProto`. -/
def raftNfVac (Rh : RaftHttp GF) : Prop := ∀ i : w64, ⊢ Rh.γn.N.nfP i

/-- **The reader's tokens** (exclusive): the authority of `γw`, holding indices below `n` only
(the frames read so far). -/
def streamRd (γw : GName) (n : Nat) : IProp GF :=
  iprop(∃ m : GMap Nat Unit, ghostMapAuth γw 1 m ∗ ⌜∀ j, (m.lookup j).isSome → j < n⌝)

end defs

/-! ## `/members` answers: lemmas (pure) -/

section membersLemmas

/-- A body whose first non-whitespace byte is not `[` is not a members list with a `null` element. -/
theorem membersBodyOk_of_head (w : List w8) (h : (w.dropWhile JsonScan.spB).head? ≠ some 91#8) :
    membersBodyOk w := fun hn => h hn.1

/-- A body starting with a byte that is neither JSON whitespace nor `[`. -/
theorem membersBodyOk_of_cons (c : w8) (t : List w8) (hs : JsonScan.spB c = false) (hc : c ≠ 91#8) :
    membersBodyOk (c :: t) := by
  apply membersBodyOk_of_head
  rw [List.dropWhile_cons_of_neg (by simp [hs])]
  simpa using hc

/-- The empty body. -/
theorem membersBodyOk_nil : membersBodyOk [] := membersBodyOk_of_head _ (by simp)

/-- **Go's `404` body** (`http.NotFound`'s, `"404 page not found\n"`) is not a members list with a `null` element:
it does not parse as JSON. -/
theorem membersBodyOk_notFound : membersBodyOk http.notFoundBody :=
  membersBodyOk_of_cons _ _ (by decide) (by decide)

/-- **Go's redirect bodies** (`http.Redirect`'s: empty, or an HTML anchor) are not members lists with a `null`
element. -/
theorem membersBodyOk_redir (w : List w8) (h : http.muxRedirBody w) : membersBodyOk w := by
  rcases h with rfl | ⟨t, rfl⟩
  · exact membersBodyOk_nil
  · exact membersBodyOk_of_cons _ _ (by decide) (by decide)

/-- The pipeline's path is not the members handler's. -/
theorem raft_ne_members : go!"/raft" ≠ membersPath := by decide

/-- The snapshot handler's path is not the members handler's. -/
theorem snapPath_ne_members : snapPath ≠ membersPath := by decide

/-- The prober's path is not the members handler's. -/
theorem probingPath_ne_members : probingPath ≠ membersPath := by decide

/-- A path under the stream prefix is not the members handler's. -/
theorem streamPfx_ne_members (p : GoString) (h : streamPfx <+: p) : p ≠ membersPath := by
  intro hp; subst hp; revert h; decide

/-- Every answer Go's server makes itself (`http.srvAnswers`, #85 T4) has a body `bootstrap` cannot crash on: none
starts with `[` (after blanks). -/
theorem membersBodyOk_srvAnswers : ∀ p ∈ http.srvAnswers, membersBodyOk p.2 := by
  intro p hp
  apply membersBodyOk_of_head
  revert p; decide

/-- (P1 of #85) Every answer Go's server makes itself is not a JSON array: its elements meet `membersElemsOk`. -/
theorem membersElemsOk_srvAnswers [GooseExts] : ∀ p ∈ http.srvAnswers, membersElemsOk p.2 := by
  intro p hp
  apply membersElemsOk_of_head
  revert p; decide

/-- (P1 of #85) A body starting with a byte that is neither JSON whitespace nor `[` is not a JSON array. -/
theorem membersElemsOk_of_cons [GooseExts] (c : w8) (t : List w8) (hs : JsonScan.spB c = false)
    (hc : c ≠ 91#8) : membersElemsOk (c :: t) := by
  apply membersElemsOk_of_head
  rw [List.dropWhile_cons_of_neg (by simp [hs])]
  simpa using hc

/-- (P1 of #85) Go's `404` body is not a JSON array. -/
theorem membersElemsOk_notFound [GooseExts] : membersElemsOk http.notFoundBody :=
  membersElemsOk_of_cons _ _ (by decide) (by decide)

/-- (P1 of #85) Go's redirect bodies are not JSON arrays. -/
theorem membersElemsOk_redir [GooseExts] (w : List w8) (h : http.muxRedirBody w) : membersElemsOk w := by
  rcases h with rfl | ⟨t, rfl⟩
  · exact membersElemsOk_of_head _ (by simp)
  · exact membersElemsOk_of_cons _ _ (by decide) (by decide)

/-- The prober's path is not the lease handler's keep-alive path (#90 R2 (D)(a)). -/
theorem probingPath_ne_leases : probingPath ≠ go!"/leases" := by decide

/-- The prober's path is not the lease handler's time-to-live path. -/
theorem probingPath_ne_leaseInternal : probingPath ≠ leaseInternalPath := by decide

end membersLemmas

/-! ## Lemmas -/

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- (http-boundary-fix, 2026-11-14; #85 T4, 2026-12-04: over `http.srvAnswers`) **The raft protocol admits the
server's own answers** (`http.Proto.srvOk`, which `http.reserve` asks): none is `200`, `403` or `410`, and none
has a body starting with `[` (`membersBodyOk_srvAnswers`). -/
theorem raftProto_srvOk (Rh : RaftHttp GF) : (raftProto Rh).srvOk := by
  refine ⟨fun R γk st w hsw => ?_, fun _ => verHdrOk_nil⟩
  have hst := http.srvAnswers_statuses _ hsw
  simp only at hst
  have h200 : st ≠ W64 200 := by
    intro h; subst h; simp [http.srvStatuses] at hst
  have h403 : st ≠ W64 403 := by
    intro h; subst h; simp [http.srvStatuses] at hst
  have h410 : st ≠ W64 410 := by
    intro h; subst h; simp [http.srvStatuses] at hst
  have h404 : st ≠ W64 404 := by
    intro h; subst h; simp [http.srvStatuses] at hst
  have hm : membersBodyOk w := membersBodyOk_srvAnswers _ hsw
  have he : membersElemsOk w := membersElemsOk_srvAnswers _ hsw
  show ⊢ iprop(⌜raftRespOk R st w⌝ ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk st w) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 200⌝ →
      □ ∀ (c : EtcdPb.LeaseKeepAliveRespC) (oτ0 : Option Nat),
        ⌜w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝ -∗
        leasehttp.renewSent Rh.γn.rnw γk oτ0 -∗
        ⌜0 < sint.Z c.ttl⌝ ∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ Rh.γn.N.renewP c.id (τ0 : Rat) c.ttl) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 404⌝ →
      □ ∀ (oτ0 : Option Nat) (i : w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 (some i) -∗ Rh.γn.N.nfP i))
  iintro
  isplitr
  · ipureintro; exact ⟨fun _ => h403, h410, fun _ => ⟨hm, he⟩, fun h => absurd h.2.2 h200, fun h => absurd h.2.2 h200⟩
  isplitr
  · iintro %_
    unfold streamResp
    iintro %h
    exfalso; exact h200 h
  isplitr
  · iintro %h; exact absurd h.2.2 h200
  · iintro %h; exact absurd h.2.2 h404

/-- A response other than a `200` carries nothing of a stream. -/
theorem streamResp_not200 (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (st : w64)
    (w : List w8) (h : st ≠ W64 200) : ⊢ streamResp Rh R γk st w := by
  unfold streamResp
  iintro %h'
  exact absurd h' h

/-- **A member's response of a status other than `403`, `200` and `410`** is in its protocol, of a body
`bootstrap` cannot crash on if it answers its `GET /members` (#84 O-2). -/
theorem raftProto_resp_of_nf' (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (st : w64)
    (w : List w8) (h403 : st ≠ W64 403) (h200 : st ≠ W64 200) (h410 : st ≠ W64 410)
    (hm : R.meth = go!"GET" ∧ R.path = membersPath → membersBodyOk w ∧ membersElemsOk w)
    (hnf : R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 404 → raftNfVac Rh) :
    ⊢ (raftProto Rh).resp R γk st w := by
  show ⊢ iprop(⌜raftRespOk R st w⌝ ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk st w) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 200⌝ →
      □ ∀ (c : EtcdPb.LeaseKeepAliveRespC) (oτ0 : Option Nat),
        ⌜w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝ -∗
        leasehttp.renewSent Rh.γn.rnw γk oτ0 -∗
        ⌜0 < sint.Z c.ttl⌝ ∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ Rh.γn.N.renewP c.id (τ0 : Rat) c.ttl) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 404⌝ →
      □ ∀ (oτ0 : Option Nat) (i : w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 (some i) -∗ Rh.γn.N.nfP i))
  isplitr
  · ipureintro; exact ⟨fun _ => h403, h410, hm, fun h => absurd h.2.2 h200, fun h => absurd h.2.2 h200⟩
  isplitr
  · iintro -; iapply streamResp_not200 Rh R γk st w h200
  isplitr
  · iintro %h; exact absurd h.2.2 h200
  · iintro %h
    imodintro
    iintro %oτ0 %i -
    iapply hnf h i

/-- **A member's response of a status other than `403`, `200`, `410` and `404`** is in its protocol, of a body
`bootstrap` cannot crash on if it answers its `GET /members` (#84 O-2). -/
theorem raftProto_resp_of' (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (st : w64)
    (w : List w8) (h403 : st ≠ W64 403) (h200 : st ≠ W64 200) (h410 : st ≠ W64 410)
    (hm : R.meth = go!"GET" ∧ R.path = membersPath → membersBodyOk w ∧ membersElemsOk w)
    (h404 : st ≠ W64 404) :
    ⊢ (raftProto Rh).resp R γk st w :=
  raftProto_resp_of_nf' Rh R γk st w h403 h200 h410 hm (fun h => absurd h.2.2 h404)

/-- **A member's response of a status other than `403`, `200` and `410`, to a request of another path than the
members handler's** (the raft handlers' answers: their paths are routed away from `/members`), is in its
protocol. -/
theorem raftProto_resp_of (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (st : w64)
    (w : List w8) (h403 : st ≠ W64 403) (h200 : st ≠ W64 200) (h410 : st ≠ W64 410)
    (hp : R.path ≠ membersPath) (h404 : st ≠ W64 404) :
    ⊢ (raftProto Rh).resp R γk st w :=
  raftProto_resp_of' Rh R γk st w h403 h200 h410 (fun h => absurd h.2 hp) h404

/-- (#90 R2 text 3) **A member's response other than a `200` to a `POST /leases`**: in its protocol when its pure
clauses and its stream clause hold (the renewal clause is vacuous). -/
theorem raftProto_resp_intro (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (st : w64) (w : List w8)
    (hn : ¬ (R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ (st = W64 200 ∨ st = W64 404)))
    (H : ⊢ iprop(⌜raftRespOk R st w⌝ ∗
      (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk st w))) :
    ⊢ (raftProto Rh).resp R γk st w := by
  refine BIBase.Entails.trans H ?_
  show iprop(⌜raftRespOk R st w⌝ ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk st w)) ⊢ iprop(⌜raftRespOk R st w⌝ ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk st w) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 200⌝ →
      □ ∀ (c : EtcdPb.LeaseKeepAliveRespC) (oτ0 : Option Nat),
        ⌜w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝ -∗
        leasehttp.renewSent Rh.γn.rnw γk oτ0 -∗
        ⌜0 < sint.Z c.ttl⌝ ∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ Rh.γn.N.renewP c.id (τ0 : Rat) c.ttl) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 404⌝ →
      □ ∀ (oτ0 : Option Nat) (i : w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 (some i) -∗ Rh.γn.N.nfP i))
  iintro ⟨%h, Hs⟩
  isplitr
  · ipureintro; exact h
  isplitl [Hs]
  · iexact Hs
  isplitr
  · iintro %h'
    exact absurd ⟨h'.1, h'.2.1, Or.inl h'.2.2⟩ hn
  · iintro %h'
    exact absurd ⟨h'.1, h'.2.1, Or.inr h'.2.2⟩ hn

/-- **What a client learns of a `GET /members` answer** (#84 O-2; the law `bootstrap`'s client proof uses, #85): a
response of any status (#85 T4, 2026-12-04: until then of a status the server stack does not make itself) has a body
that does not decode as a members list with a `null` element (`membersBodyOk`), so
`membership.NewClusterFromMembers` gets no nil member from it. -/
theorem raftProto_resp_members (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (st : w64) (w : List w8)
    (hm : R.meth = go!"GET") (hp : R.path = membersPath) :
    (raftProto Rh).resp R γk st w ⊢ ⌜membersBodyOk w⌝ := by
  show iprop(⌜raftRespOk R st w⌝ ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk st w) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 200⌝ →
      □ ∀ (c : EtcdPb.LeaseKeepAliveRespC) (oτ0 : Option Nat),
        ⌜w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝ -∗
        leasehttp.renewSent Rh.γn.rnw γk oτ0 -∗
        ⌜0 < sint.Z c.ttl⌝ ∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ Rh.γn.N.renewP c.id (τ0 : Rat) c.ttl) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 404⌝ →
      □ ∀ (oτ0 : Option Nat) (i : w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 (some i) -∗ Rh.γn.N.nfP i)) ⊢ _
  iintro ⟨%h, -, -⟩
  ipureintro; exact (h.2.2.1 ⟨hm, hp⟩).1

/-- (P1 of #85) **What a client learns of a `GET /members` answer's elements**: the encoding/json model decodes each
non-`null` one without getting stuck (`membersElemsOk`), which `UnmarshalMembers.spec` asks. -/
theorem raftProto_resp_membersElems (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (st : w64) (w : List w8)
    (hm : R.meth = go!"GET") (hp : R.path = membersPath) :
    (raftProto Rh).resp R γk st w ⊢ ⌜membersElemsOk w⌝ := by
  show iprop(⌜raftRespOk R st w⌝ ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk st w) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 200⌝ →
      □ ∀ (c : EtcdPb.LeaseKeepAliveRespC) (oτ0 : Option Nat),
        ⌜w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝ -∗
        leasehttp.renewSent Rh.γn.rnw γk oτ0 -∗
        ⌜0 < sint.Z c.ttl⌝ ∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ Rh.γn.N.renewP c.id (τ0 : Rat) c.ttl) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 404⌝ →
      □ ∀ (oτ0 : Option Nat) (i : w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 (some i) -∗ Rh.γn.N.nfP i)) ⊢ _
  iintro ⟨%h, -, -⟩
  ipureintro; exact (h.2.2.1 ⟨hm, hp⟩).2

/-- **What a client learns of a `POST /leases/internal` answer's `200`** (#89 Q1; the law `leaseTimeToLive`'s client
proof uses): its body is `leaseTTLBodyOk`. -/
theorem raftProto_resp_leaseInternal (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (w : List w8)
    (hm : R.meth = go!"POST") (hp : R.path = leaseInternalPath) :
    (raftProto Rh).resp R γk (W64 200) w ⊢ ⌜leaseTTLBodyOk w⌝ := by
  show iprop(⌜raftRespOk R (W64 200) w⌝ ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk (W64 200) w) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ (W64 200) = W64 200⌝ →
      □ ∀ (c : EtcdPb.LeaseKeepAliveRespC) (oτ0 : Option Nat),
        ⌜w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝ -∗
        leasehttp.renewSent Rh.γn.rnw γk oτ0 -∗
        ⌜0 < sint.Z c.ttl⌝ ∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ Rh.γn.N.renewP c.id (τ0 : Rat) c.ttl) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ (W64 200) = W64 404⌝ →
      □ ∀ (oτ0 : Option Nat) (i : w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 (some i) -∗ Rh.γn.N.nfP i)) ⊢ _
  iintro ⟨%h, -, -⟩
  ipureintro; exact h.2.2.2.1 ⟨hm, hp, rfl⟩

/-- **What a client learns of a `POST /leases` answer's `200`** (#90 R2 (D)(a); `renewProtoOk`'s fourth law at raft's
protocol): its body is `leaseKABodyOk`. -/
theorem raftProto_resp_leases (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (w : List w8)
    (hm : R.meth = go!"POST") (hp : R.path = go!"/leases") :
    (raftProto Rh).resp R γk (W64 200) w ⊢ ⌜leaseKABodyOk w⌝ := by
  show iprop(⌜raftRespOk R (W64 200) w⌝ ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk (W64 200) w) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ (W64 200) = W64 200⌝ →
      □ ∀ (c : EtcdPb.LeaseKeepAliveRespC) (oτ0 : Option Nat),
        ⌜w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝ -∗
        leasehttp.renewSent Rh.γn.rnw γk oτ0 -∗
        ⌜0 < sint.Z c.ttl⌝ ∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ Rh.γn.N.renewP c.id (τ0 : Rat) c.ttl) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ (W64 200) = W64 404⌝ →
      □ ∀ (oτ0 : Option Nat) (i : w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 (some i) -∗ Rh.γn.N.nfP i)) ⊢ _
  iintro ⟨%h, -, -⟩
  ipureintro; exact h.2.2.2.2 ⟨hm, hp, rfl⟩

/-- Nothing sent is a stream's bytes. -/
theorem streamSent_nil (C : StreamCodec) (N : NetPayload GF) (γw : GName) (rid : w64) :
    ⊢ streamSent C N γw rid [] := by
  unfold streamSent
  iexists [], C.init
  isplitr
  · ipureintro; exact ⟨Chain.nil _, List.nil_prefix⟩
  iapply BigSepL.bigSepL_nil.2
  itrivial

/-- **A stream request's `200`, before any byte** (the stream handler's `WriteHeader(200)`): in the
protocol, for a request registered as a stream's, of a path other than `/raft` and the
snapshot's. -/
theorem raftProto_resp_stream_200 (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (c : StreamKey)
    (hp : R.path ≠ go!"/raft" ∧ R.path ≠ snapPath ∧ R.path ≠ leaseInternalPath ∧ R.path ≠ go!"/leases") :
    ⊢ streamReg Rh γk c -∗ (raftProto Rh).resp R γk (W64 200) [] := by
  iintro #Hreg
  simp only [raftProto]
  isplitr
  · ipureintro
    exact ⟨fun h => h.elim (absurd · hp.1) (absurd · hp.2.1), by decide, fun _ => ⟨membersBodyOk_nil, membersElemsOk_of_head _ (by simp)⟩,
      fun h => absurd h.2.1 hp.2.2.1, fun h => absurd h.2.1 hp.2.2.2⟩
  isplitr
  · iintro -
    unfold streamResp
    iintro -
    iexists c
    iframe #
    iapply streamSent_nil
  isplitr
  · iintro %h; exact absurd h.2.1 hp.2.2.2
  · iintro %h; exact absurd h.2.1 hp.2.2.2

/-- A stream's path is not `/raft`. -/
theorem streamPath_ne_raft (t : StreamTy) (rid : w64) : streamPath t rid ≠ go!"/raft" := by
  intro h
  have := congrArg List.length h
  cases t <;> simp [streamPath, StreamTy.endpoint] at this <;> omega

/-- A stream's path is not the lease handler's time-to-live path. -/
theorem streamPath_ne_leaseInternal (t : StreamTy) (rid : w64) : streamPath t rid ≠ leaseInternalPath := by
  intro h
  have := congrArg (List.take 6) h
  cases t <;> simp [streamPath, StreamTy.endpoint, leaseInternalPath] at this

/-- A stream's path is not the lease handler's keep-alive path (#90 R2 (D)(a)). -/
theorem streamPath_ne_leases (t : StreamTy) (rid : w64) : streamPath t rid ≠ go!"/leases" := by
  intro h
  have := congrArg (List.take 6) h
  cases t <;> simp [streamPath, StreamTy.endpoint] at this

/-- A stream's path is not the snapshot's. -/
theorem streamPath_ne_snap (t : StreamTy) (rid : w64) : streamPath t rid ≠ snapPath := by
  intro h
  have := congrArg (List.take 13) h
  cases t <;> simp [streamPath, StreamTy.endpoint, snapPath] at this

/-- A member's `/raft` or snapshot response is not a `403`. -/
theorem raftProto_resp_403 (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (st : w64)
    (w : List w8) :
    (raftProto Rh).resp R γk st w ⊢ ⌜R.path = go!"/raft" ∨ R.path = snapPath → st ≠ W64 403⌝ := by
  show iprop(⌜raftRespOk R st w⌝ ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk st w) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 200⌝ →
      □ ∀ (c : EtcdPb.LeaseKeepAliveRespC) (oτ0 : Option Nat),
        ⌜w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝ -∗
        leasehttp.renewSent Rh.γn.rnw γk oτ0 -∗
        ⌜0 < sint.Z c.ttl⌝ ∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ Rh.γn.N.renewP c.id (τ0 : Rat) c.ttl) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 404⌝ →
      □ ∀ (oτ0 : Option Nat) (i : w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 (some i) -∗ Rh.γn.N.nfP i)) ⊢ _
  iintro ⟨%h, -, -⟩
  ipureintro; exact h.1

/-- A member's response is never a `410` (2026-10-23, rafthttp stage 6: no member is removed,
`netRaftOk`'s `IsIDRemoved` is `false`, so the stream handler does not answer it). -/
theorem raftProto_resp_410 (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (st : w64)
    (w : List w8) : (raftProto Rh).resp R γk st w ⊢ ⌜st ≠ W64 410⌝ := by
  show iprop(⌜raftRespOk R st w⌝ ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk st w) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 200⌝ →
      □ ∀ (c : EtcdPb.LeaseKeepAliveRespC) (oτ0 : Option Nat),
        ⌜w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝ -∗
        leasehttp.renewSent Rh.γn.rnw γk oτ0 -∗
        ⌜0 < sint.Z c.ttl⌝ ∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ Rh.γn.N.renewP c.id (τ0 : Rat) c.ttl) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ st = W64 404⌝ →
      □ ∀ (oτ0 : Option Nat) (i : w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 (some i) -∗ Rh.γn.N.nfP i)) ⊢ _
  iintro ⟨%h, -, -⟩
  ipureintro; exact h.2.1

/-- A pipeline request is in a member's protocol. -/
theorem raftProto_req_of_pipe (Rh : RaftHttp GF) (R : http.HReq) (γk : GName)
    (h : R.meth = go!"POST") (hp : R.path = go!"/raft") :
    pipeReq Rh R γk ⊢ (raftProto Rh).req R γk := by
  show pipeReq Rh R γk ⊢ iprop((⌜R.meth = go!"POST" ∧ R.path = go!"/raft" ∧ clusterHdrOk R.hdr⌝ → pipeReq Rh R γk) ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path ∧ clusterHdrOk R.hdr⌝ → streamReq Rh R γk) ∗
    (⌜R.meth = go!"POST" ∧ R.path = snapPath ∧ clusterHdrOk R.hdr⌝ → snapReq Rh R γk) ∗
    ⌜raftLeaseReqOk R⌝ ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases"⌝ →
      ∃ (oτ0 : Option Nat) (og : Option w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 og ∗ lease.realTimeLbX oτ0 ∗
        ⌜∀ i, og = some i → R.body = EtcdPb.leaseKeepAliveReqEnc ⟨i, []⟩⌝ ∗
        (∀ i : w64, ⌜og = some i⌝ -∗ Rh.γn.N.grantW i)))
  iintro #Hp
  isplitr
  · iintro -; iexact Hp
  isplitr
  · iintro %hg
    rw [h] at hg
    exact absurd hg.1 (by decide)
  isplitr
  · iintro %hs
    rw [hp] at hs
    exact absurd hs.2.1 (by simp [snapPath])
  isplitr
  · ipureintro; intro hl
    rw [hp] at hl
    exact absurd hl.2 (by simp [leaseInternalPath])
  · iintro %hl
    rw [hp] at hl
    exact absurd hl.2 (by decide)

/-- A snapshot request is in a member's protocol (D42, stage 7d). -/
theorem raftProto_req_of_snap (Rh : RaftHttp GF) (R : http.HReq) (γk : GName)
    (h : R.meth = go!"POST") (hp : R.path = snapPath) :
    snapReq Rh R γk ⊢ (raftProto Rh).req R γk := by
  show snapReq Rh R γk ⊢ iprop((⌜R.meth = go!"POST" ∧ R.path = go!"/raft" ∧ clusterHdrOk R.hdr⌝ → pipeReq Rh R γk) ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path ∧ clusterHdrOk R.hdr⌝ → streamReq Rh R γk) ∗
    (⌜R.meth = go!"POST" ∧ R.path = snapPath ∧ clusterHdrOk R.hdr⌝ → snapReq Rh R γk) ∗
    ⌜raftLeaseReqOk R⌝ ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases"⌝ →
      ∃ (oτ0 : Option Nat) (og : Option w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 og ∗ lease.realTimeLbX oτ0 ∗
        ⌜∀ i, og = some i → R.body = EtcdPb.leaseKeepAliveReqEnc ⟨i, []⟩⌝ ∗
        (∀ i : w64, ⌜og = some i⌝ -∗ Rh.γn.N.grantW i)))
  iintro #Hs
  isplitr
  · iintro %hr
    rw [hp] at hr
    exact absurd hr.2.1 (by simp [snapPath])
  isplitr
  · iintro %hg
    rw [h] at hg
    exact absurd hg.1 (by decide)
  isplitr
  · iintro -; iexact Hs
  isplitr
  · ipureintro; intro hl
    rw [hp] at hl
    exact absurd hl.2 (by simp [snapPath, leaseInternalPath])
  · iintro %hl
    rw [hp] at hl
    exact absurd hl.2 (by simp [snapPath])

/-- A member's protocol of a `POST` to `/raft` carrying a cluster id: a pipeline request. -/
theorem raftProto_req_pipe (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) :
    (raftProto Rh).req R γk ⊢
      ⌜R.meth = go!"POST" ∧ R.path = go!"/raft" ∧ clusterHdrOk R.hdr⌝ → pipeReq Rh R γk := by
  show iprop((⌜R.meth = go!"POST" ∧ R.path = go!"/raft" ∧ clusterHdrOk R.hdr⌝ → pipeReq Rh R γk) ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path ∧ clusterHdrOk R.hdr⌝ → streamReq Rh R γk) ∗
    (⌜R.meth = go!"POST" ∧ R.path = snapPath ∧ clusterHdrOk R.hdr⌝ → snapReq Rh R γk) ∗
    ⌜raftLeaseReqOk R⌝ ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases"⌝ →
      ∃ (oτ0 : Option Nat) (og : Option w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 og ∗ lease.realTimeLbX oτ0 ∗
        ⌜∀ i, og = some i → R.body = EtcdPb.leaseKeepAliveReqEnc ⟨i, []⟩⌝ ∗
        (∀ i : w64, ⌜og = some i⌝ -∗ Rh.γn.N.grantW i))) ⊢ _
  iintro ⟨Hp, -, -, -, -⟩
  iexact Hp

/-- A member's protocol of a `GET` under the stream prefix carrying a cluster id: a stream request. -/
theorem raftProto_req_stream (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) :
    (raftProto Rh).req R γk ⊢
      ⌜R.meth = go!"GET" ∧ streamPfx <+: R.path ∧ clusterHdrOk R.hdr⌝ → streamReq Rh R γk := by
  show iprop((⌜R.meth = go!"POST" ∧ R.path = go!"/raft" ∧ clusterHdrOk R.hdr⌝ → pipeReq Rh R γk) ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path ∧ clusterHdrOk R.hdr⌝ → streamReq Rh R γk) ∗
    (⌜R.meth = go!"POST" ∧ R.path = snapPath ∧ clusterHdrOk R.hdr⌝ → snapReq Rh R γk) ∗
    ⌜raftLeaseReqOk R⌝ ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases"⌝ →
      ∃ (oτ0 : Option Nat) (og : Option w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 og ∗ lease.realTimeLbX oτ0 ∗
        ⌜∀ i, og = some i → R.body = EtcdPb.leaseKeepAliveReqEnc ⟨i, []⟩⌝ ∗
        (∀ i : w64, ⌜og = some i⌝ -∗ Rh.γn.N.grantW i))) ⊢ _
  iintro ⟨-, Hs, -, -, -⟩
  iexact Hs

/-- A stream request is in a member's protocol. -/
theorem raftProto_req_of_stream (Rh : RaftHttp GF) (R : http.HReq) (γk : GName)
    (h : R.meth = go!"GET") : streamReq Rh R γk ⊢ (raftProto Rh).req R γk := by
  show streamReq Rh R γk ⊢ iprop((⌜R.meth = go!"POST" ∧ R.path = go!"/raft" ∧ clusterHdrOk R.hdr⌝ → pipeReq Rh R γk) ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path ∧ clusterHdrOk R.hdr⌝ → streamReq Rh R γk) ∗
    (⌜R.meth = go!"POST" ∧ R.path = snapPath ∧ clusterHdrOk R.hdr⌝ → snapReq Rh R γk) ∗
    ⌜raftLeaseReqOk R⌝ ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases"⌝ →
      ∃ (oτ0 : Option Nat) (og : Option w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 og ∗ lease.realTimeLbX oτ0 ∗
        ⌜∀ i, og = some i → R.body = EtcdPb.leaseKeepAliveReqEnc ⟨i, []⟩⌝ ∗
        (∀ i : w64, ⌜og = some i⌝ -∗ Rh.γn.N.grantW i)))
  iintro #Hs
  isplitr
  · iintro %hp
    rw [h] at hp
    exact absurd hp.1 (by decide)
  isplitr
  · iintro -; iexact Hs
  isplitr
  · iintro %hp
    rw [h] at hp
    exact absurd hp.1 (by decide)
  isplitr
  · ipureintro; intro hl
    rw [h] at hl
    exact absurd hl.1 (by decide)
  · iintro %hl
    rw [h] at hl
    exact absurd hl.1 (by decide)

/-- (lease 7(b)) **A member's protocol of a `POST` to the time-to-live path**: its body has the time-to-live
request set (what the lease handler's `nil`-request arm needs). -/
theorem raftProto_req_leaseInternal (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) :
    (raftProto Rh).req R γk ⊢ ⌜raftLeaseReqOk R⌝ := by
  show iprop((⌜R.meth = go!"POST" ∧ R.path = go!"/raft" ∧ clusterHdrOk R.hdr⌝ → pipeReq Rh R γk) ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path ∧ clusterHdrOk R.hdr⌝ → streamReq Rh R γk) ∗
    (⌜R.meth = go!"POST" ∧ R.path = snapPath ∧ clusterHdrOk R.hdr⌝ → snapReq Rh R γk) ∗
    ⌜raftLeaseReqOk R⌝ ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases"⌝ →
      ∃ (oτ0 : Option Nat) (og : Option w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 og ∗ lease.realTimeLbX oτ0 ∗
        ⌜∀ i, og = some i → R.body = EtcdPb.leaseKeepAliveReqEnc ⟨i, []⟩⌝ ∗
        (∀ i : w64, ⌜og = some i⌝ -∗ Rh.γn.N.grantW i))) ⊢ _
  iintro ⟨-, -, -, %H, -⟩
  ipureintro; exact H

/-- (#90 R2 text 3) **A member's protocol of a `POST /leases`**: the renewal's registration (its send time `oτ0`
in the network's renewal registry, with `realTimeLbX oτ0`). -/
theorem raftProto_req_renew (Rh : RaftHttp GF) (R : http.HReq) (γk : GName)
    (hm : R.meth = go!"POST") (hp : R.path = go!"/leases") :
    (raftProto Rh).req R γk ⊢
      ∃ oτ0 : Option Nat, leasehttp.renewSent Rh.γn.rnw γk oτ0 ∗ lease.realTimeLbX oτ0 := by
  show iprop((⌜R.meth = go!"POST" ∧ R.path = go!"/raft" ∧ clusterHdrOk R.hdr⌝ → pipeReq Rh R γk) ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path ∧ clusterHdrOk R.hdr⌝ → streamReq Rh R γk) ∗
    (⌜R.meth = go!"POST" ∧ R.path = snapPath ∧ clusterHdrOk R.hdr⌝ → snapReq Rh R γk) ∗
    ⌜raftLeaseReqOk R⌝ ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases"⌝ →
      ∃ (oτ0 : Option Nat) (og : Option w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 og ∗ lease.realTimeLbX oτ0 ∗
        ⌜∀ i, og = some i → R.body = EtcdPb.leaseKeepAliveReqEnc ⟨i, []⟩⌝ ∗
        (∀ i : w64, ⌜og = some i⌝ -∗ Rh.γn.N.grantW i))) ⊢ _
  iintro ⟨-, -, -, -, H⟩
  ihave H : iprop(∃ (oτ0 : Option Nat) (og : Option w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 og ∗
      lease.realTimeLbX oτ0 ∗ ⌜∀ i, og = some i → R.body = EtcdPb.leaseKeepAliveReqEnc ⟨i, []⟩⌝ ∗
      (∀ i : w64, ⌜og = some i⌝ -∗ Rh.γn.N.grantW i)) $$ [H]
  · iapply H
    ipureintro; exact ⟨hm, hp⟩
  icases H with ⟨%oτ0, %og, #Hs, #Hk, -, -⟩
  iexists oτ0
  isplitl []
  · iapply leasehttp.renewSent_of_G $$ Hs
  · iexact Hk

/-- (#90 R2 text 3) **A registered renewal's `POST /leases` is in a member's protocol.** -/
theorem raftProto_req_of_renew (Rh : RaftHttp GF) (R : http.HReq) (γk : GName)
    (hm : R.meth = go!"POST") (hp : R.path = go!"/leases") (oτ0 : Option Nat) :
    leasehttp.renewSentG Rh.γn.rnw γk oτ0 none ∗ lease.realTimeLbX oτ0 ⊢ (raftProto Rh).req R γk := by
  show _ ⊢ iprop((⌜R.meth = go!"POST" ∧ R.path = go!"/raft" ∧ clusterHdrOk R.hdr⌝ → pipeReq Rh R γk) ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path ∧ clusterHdrOk R.hdr⌝ → streamReq Rh R γk) ∗
    (⌜R.meth = go!"POST" ∧ R.path = snapPath ∧ clusterHdrOk R.hdr⌝ → snapReq Rh R γk) ∗
    ⌜raftLeaseReqOk R⌝ ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases"⌝ →
      ∃ (oτ0 : Option Nat) (og : Option w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 og ∗ lease.realTimeLbX oτ0 ∗
        ⌜∀ i, og = some i → R.body = EtcdPb.leaseKeepAliveReqEnc ⟨i, []⟩⌝ ∗
        (∀ i : w64, ⌜og = some i⌝ -∗ Rh.γn.N.grantW i)))
  iintro ⟨#Hs, #Hk⟩
  isplitr
  · iintro %hr
    rw [hp] at hr
    exact absurd hr.2.1 (by decide)
  isplitr
  · iintro %hg
    rw [hm] at hg
    exact absurd hg.1 (by decide)
  isplitr
  · iintro %hs
    rw [hp] at hs
    exact absurd hs.2.1 (by decide)
  isplitr
  · ipureintro; intro hl
    rw [hp] at hl
    exact absurd hl.2 (by unfold leaseInternalPath; decide)
  · iintro -
    iexists oτ0, none
    isplitl []
    · iexact Hs
    isplitl []
    · iexact Hk
    isplitr
    · ipureintro; intro i h; cases h
    · iintro %i %h; cases h

/-- (#90 R2 text 3) **What a client learns of a `POST /leases` answer's `200`**: for a decodable body, at the
registered send time, the network's renewal promise. -/
theorem raftProto_resp_renew (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (w : List w8)
    (hm : R.meth = go!"POST") (hp : R.path = go!"/leases") :
    (raftProto Rh).resp R γk (W64 200) w ⊢
      □ ∀ (c : EtcdPb.LeaseKeepAliveRespC) (oτ0 : Option Nat),
        ⌜w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝ -∗
        leasehttp.renewSent Rh.γn.rnw γk oτ0 -∗
        ⌜0 < sint.Z c.ttl⌝ ∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ Rh.γn.N.renewP c.id (τ0 : Rat) c.ttl := by
  show iprop(⌜raftRespOk R (W64 200) w⌝ ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk (W64 200) w) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ (W64 200) = W64 200⌝ →
      □ ∀ (c : EtcdPb.LeaseKeepAliveRespC) (oτ0 : Option Nat),
        ⌜w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝ -∗
        leasehttp.renewSent Rh.γn.rnw γk oτ0 -∗
        ⌜0 < sint.Z c.ttl⌝ ∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ Rh.γn.N.renewP c.id (τ0 : Rat) c.ttl) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ (W64 200) = W64 404⌝ →
      □ ∀ (oτ0 : Option Nat) (i : w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 (some i) -∗ Rh.γn.N.nfP i)) ⊢ _
  iintro ⟨-, -, H, -⟩
  iapply H
  ipureintro; exact ⟨hm, hp, rfl⟩

/-- (#90 R2 text 3) **A member's `200` to a `POST /leases`**, of the encoding of a decodable `c` (its size below
`2^63`, so that the encoding determines `c`), carrying the renewal promise at every registration of the ticket. -/
theorem raftProto_resp_of_renew (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (w : List w8)
    (c : EtcdPb.LeaseKeepAliveRespC) (hm : R.meth = go!"POST") (hp : R.path = go!"/leases")
    (hw : w = EtcdPb.leaseKeepAliveRespEnc c) (hv : EtcdPb.leaseKeepAliveRespUfValid c)
    (hs : EtcdPb.leaseKeepAliveRespSize c < 2 ^ 63) (ht : 0 < sint.Z c.ttl) :
    (□ ∀ oτ0 : Option Nat, leasehttp.renewSent Rh.γn.rnw γk oτ0 -∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗
      Rh.γn.N.renewP c.id (τ0 : Rat) c.ttl) ⊢ (raftProto Rh).resp R γk (W64 200) w := by
  show _ ⊢ iprop(⌜raftRespOk R (W64 200) w⌝ ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk (W64 200) w) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ (W64 200) = W64 200⌝ →
      □ ∀ (c : EtcdPb.LeaseKeepAliveRespC) (oτ0 : Option Nat),
        ⌜w = EtcdPb.leaseKeepAliveRespEnc c ∧ EtcdPb.leaseKeepAliveRespUfValid c⌝ -∗
        leasehttp.renewSent Rh.γn.rnw γk oτ0 -∗
        ⌜0 < sint.Z c.ttl⌝ ∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ Rh.γn.N.renewP c.id (τ0 : Rat) c.ttl) ∗
    (⌜R.meth = go!"POST" ∧ R.path = go!"/leases" ∧ (W64 200) = W64 404⌝ →
      □ ∀ (oτ0 : Option Nat) (i : w64), leasehttp.renewSentG Rh.γn.rnw γk oτ0 (some i) -∗ Rh.γn.N.nfP i))
  iintro #H
  isplitr
  · ipureintro
    exact ⟨fun _ => by decide, by decide, fun h => absurd h.1 (by rw [hm]; decide),
      fun h => absurd (h.2.1.symm.trans hp) (by unfold leaseInternalPath; decide), fun _ => ⟨c, hw, hv⟩⟩
  isplitr
  · iintro %h
    exact absurd h.1 (by rw [hm]; decide)
  isplitr
  · iintro %_
    imodintro
    iintro %c' %oτ0 %hc' #Hs
    have hcc : c' = c := by
      have he : EtcdPb.leaseKeepAliveRespEnc c' = EtcdPb.leaseKeepAliveRespEnc c := hc'.1.symm.trans hw
      have hs' : EtcdPb.leaseKeepAliveRespSize c' < 2 ^ 63 := by
        rw [← EtcdPb.leaseKeepAliveRespEnc_length, he, EtcdPb.leaseKeepAliveRespEnc_length]; exact hs
      have h2 := EtcdPb.leaseKeepAliveRespDecodeC_enc c' hc'.2 hs'
      rw [he, EtcdPb.leaseKeepAliveRespDecodeC_enc c hv hs] at h2
      exact (Option.some.inj h2).symm
    subst hcc
    isplitr
    · ipureintro; exact ht
    iintro %τ0 %hτ
    ispecialize H $$ %oτ0 Hs %τ0 %hτ
    iexact H
  · iintro %h
    exact absurd h.2.2 (by decide)

/-- A stream's path is under the stream handler's pattern. -/
theorem streamPfx_streamPath (t : StreamTy) (rid : w64) : streamPfx <+: streamPath t rid := by
  cases t
  · exact ⟨go!"msgapp/" ++ types.idStr rid, rfl⟩
  · exact ⟨go!"message/" ++ types.idStr rid, rfl⟩

/-- A stream's path is not the prober's. -/
theorem streamPath_ne_probing (t : StreamTy) (rid : w64) : streamPath t rid ≠ probingPath := by
  intro h
  have := congrArg List.length h
  cases t <;> simp [streamPath, StreamTy.endpoint, probingPath] at this <;> omega

/-- **A response to the prober's path** of a status other than `410`: in a member's protocol. -/
theorem raftProto_resp_probing (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (st : w64)
    (w : List w8) (hp : R.path = probingPath) (h410 : st ≠ W64 410) :
    ⊢ (raftProto Rh).resp R γk st w := by
  simp only [raftProto]
  isplitr
  · ipureintro
    refine ⟨fun h => ?_, h410, fun h => absurd (by rw [← hp]; exact h.2) probingPath_ne_members,
      fun h => absurd (by rw [← hp]; exact h.2.1) probingPath_ne_leaseInternal,
      fun h => absurd (by rw [← hp]; exact h.2.1) probingPath_ne_leases⟩
    rw [hp] at h
    exact absurd h (by simp [probingPath, snapPath])
  isplitr
  · iintro %h
    exact absurd hp (streamPfx_ne_probing _ h.2)
  isplitr
  · iintro %h
    exact absurd (by rw [← hp]; exact h.2.1) probingPath_ne_leases
  · iintro %h
    exact absurd (by rw [← hp]; exact h.2.1) probingPath_ne_leases

/-- **Allocate a stream request's ticket**, registered with the connection of a fresh `γw`, of
type `t` and reader `rid`; the reader's tokens at `0`. -/
theorem stream_ticket_alloc (Rh : RaftHttp GF) (t : StreamTy) (rid : w64) (E : CoPset)
    (HE : ↑streamRegN ⊆ E) :
    ⊢ streamRegInv Rh ={E}=∗ ∃ γk γw, http.reqTicket γk ∗ streamReg Rh γk (γw, t, rid) ∗
      streamRd γw 0 := by
  iintro #Hinv
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Unit) with ⟨%γw, Hw⟩
  unfold streamRegInv
  iinv Hinv with ⟨%m, >Ha⟩ Hclose
  obtain ⟨l, hl⟩ := m.finite
  imod dghostVar_alloc_strong (GF := GF) () (· ∉ l) (pred_infinite_not_mem l) with ⟨%γk, %Hγk, Ht⟩
  have Hm : m.lookup γk = none := by
    cases h : m.lookup γk with
    | none => rfl
    | some _ => exact absurd (hl γk (by simp [h])) Hγk
  imod ghost_map_insert_persist γk (γw, t, rid) Hm $$ Ha with ⟨Ha, #Hr⟩
  imod Hclose $$ [Ha] with -
  · inext; iexists _; iexact Ha
  imodintro
  iexists γk, γw
  isplitl [Ht]
  · unfold http.reqTicket; iexact Ht
  isplitr
  · unfold streamReg; iexact Hr
  · unfold streamRd
    iexists ∅
    isplitl [Hw]
    · iexact Hw
    · ipureintro; intro j hj; simp at hj

/-- **One connection per ticket**: two registrations of a ticket agree. -/
theorem streamReg_agree (Rh : RaftHttp GF) (γk : GName) (c c' : StreamKey) :
    ⊢ streamReg Rh γk c -∗ streamReg Rh γk c' -∗ ⌜c = c'⌝ := by
  unfold streamReg
  iintro H1 H2
  iapply ghostMapElem_agree $$ H1 H2

/-- **Deposit** a message's one-shot part as the `i`-th frame's. -/
theorem stream_deposit (N : NetPayload GF) (γw : GName) (i : Nat) (st : MsgSt) (E : CoPset) :
    ⊢ N.O st ={E}=∗ streamDeposit N γw i st := by
  iintro HO
  unfold streamDeposit
  iapply inv_alloc
  inext
  ileft; iexact HO

/-- **Withdraw** the `n`-th frame's deposit with the reader's tokens at `n` (and a later credit):
the one-shot part, the tokens at `n + 1`. -/
theorem stream_withdraw (N : NetPayload GF) (γw : GName) (n : Nat) (st : MsgSt) (E : CoPset)
    (HE : ↑streamN ⊆ E) :
    ⊢ streamDeposit N γw n st -∗ streamRd γw n -∗ £ 1 ={E}=∗ N.O st ∗ streamRd γw (n + 1) := by
  iintro #Hd Hrd Hlc
  unfold streamRd
  icases Hrd with ⟨%m, Ha, %Hm⟩
  have Hn : m.lookup n = none := by
    cases h : m.lookup n with
    | none => rfl
    | some _ => exact absurd (Hm n (by simp [h])) (Nat.lt_irrefl n)
  imod ghost_map_insert n () Hn $$ Ha with ⟨Ha, Htok⟩
  unfold streamDeposit
  iinv Hd with Hc Hclose
  imod lc_fupd_elim_later $$ Hlc Hc with Hc
  icases Hc with (HO | Htok')
  · imod Hclose $$ [Htok] with -
    · inext; iright; iexact Htok
    imodintro
    isplitl [HO]
    · iexact HO
    · iexists _
      isplitl [Ha]
      · iexact Ha
      · ipureintro
        intro j hj
        by_cases hjn : j = n
        · omega
        · have : (m.insert n ()).lookup j = m.lookup j := GMap.lookup_insert_ne m () (Ne.symm hjn)
          rw [this] at hj
          have := Hm j hj
          omega
  · ihave %Hbad := ghostMapElem_valid_2 n γw _ _ () () $$ Htok Htok'
    exfalso
    exact absurd (DFrac.valid_own_op Hbad.1) (by decide)

/-- The reader's tokens move past a frame it does not withdraw (a heartbeat, a dropped one). -/
theorem streamRd_skip (γw : GName) (n : Nat) : ⊢ streamRd (GF := GF) γw n -∗ streamRd γw (n + 1) := by
  unfold streamRd
  iintro ⟨%m, Ha, %Hm⟩
  iexists m
  isplitl [Ha]
  · iexact Ha
  · ipureintro; intro j hj; have := Hm j hj; omega

/-- **The writer's next frame**: having written the chain `fr` (with its frames' facts), any prefix
of `fr` and one more frame carrying its `frameDep` is a stream's bytes. -/
theorem streamSent_extend (C : StreamCodec) (N : NetPayload GF) (γw : GName) (rid : w64)
    (fr : List (MsgWire × List w8)) (s s' : C.S) (w : MsgWire) (b : List w8) (k : Nat)
    (Hfr : Chain C C.init fr s) (Hf : C.F s w b s') :
    ⊢ ([∗list] i ↦ f ∈ fr, frameDep N γw rid i f.1) -∗ frameDep N γw rid fr.length w -∗
      streamSent C N γw rid (chainBytes fr ++ b.take k) := by
  iintro #Hfs #Hd
  unfold streamSent
  iexists fr ++ [(w, b)], s'
  isplitr
  · ipureintro
    refine ⟨Hfr.snoc Hf, ?_⟩
    rw [chainBytes_append]
    exact List.prefix_append_right_inj _ |>.mpr (by simpa using List.take_prefix k b)
  · iapply (BigSepL.bigSepL_snoc (Φ := fun i (f : MsgWire × List w8) => frameDep N γw rid i f.1)).2
    isplitl
    · iexact Hfs
    · iexact Hd

/-- **The written chain's bytes are a stream's.** -/
theorem streamSent_chain (C : StreamCodec) (N : NetPayload GF) (γw : GName) (rid : w64)
    (fr : List (MsgWire × List w8)) (s : C.S) (Hfr : Chain C C.init fr s) :
    ⊢ ([∗list] i ↦ f ∈ fr, frameDep N γw rid i f.1) -∗ streamSent C N γw rid (chainBytes fr) := by
  iintro #Hfs
  unfold streamSent
  iexists fr, s
  isplitr
  · ipureintro; exact ⟨Hfr, List.prefix_refl _⟩
  · iexact Hfs

/-- **What the reader knows of its next bytes**: having decoded the chain `fr` (to `s`), any `ys`
it may read next, if a stream's bytes, are empty or compatible with a frame from `s`. -/
theorem streamSent_compat (C : StreamCodec) (N : NetPayload GF) (γw : GName) (rid : w64)
    (fr : List (MsgWire × List w8)) (s : C.S) (ys : List w8) (Hfr : Chain C C.init fr s) :
    ⊢ streamSent C N γw rid (chainBytes fr ++ ys) -∗
      ⌜ys = [] ∨ ∃ (w : MsgWire) (bs : List w8) (s1 : C.S) (z1 z2 : List w8),
        C.F s w bs s1 ∧ ys ++ z1 = bs ++ z2⌝ := by
  unfold streamSent
  iintro ⟨%fr', %s', %Hc, -⟩
  ipureintro
  obtain ⟨Hc', z, hz⟩ := Hc
  exact Hfr.compat Hc' hz

/-- **The msgappv2 decoder's premise** from a stream's bytes. -/
theorem streamSent_v2Compat (Sz : Prop) (N : NetPayload GF) (γw : GName) (frm to : w64)
    (fr : List (MsgWire × List w8)) (s : V2St) (ys : List w8)
    (Hfr : Chain (v2Codec Sz frm to) (v2Codec Sz frm to).init fr s) :
    ⊢ streamSent (v2Codec Sz frm to) N γw to (chainBytes fr ++ ys) -∗
      ⌜V2Compat Sz frm to s ys⌝ := by
  iintro Hs
  ihave %H := streamSent_compat _ N γw to fr s ys Hfr $$ Hs
  ipureintro
  rcases H with rfl | ⟨w, bs, s1, z1, z2, hf, he⟩
  · exact ⟨hbWire, [W8 0], s, [W8 0], [], Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩
  · exact ⟨w, bs, s1, z1, z2, hf, he⟩

/-- **The reader's decoded frame carries its `frameDep`**: having decoded the chain `fr` (to `s`)
and then a frame `(w, bs)` from `s`, if its bytes so far are a stream's, the frame's facts at
index `fr.length`. -/
theorem streamSent_frame (C : StreamCodec) (N : NetPayload GF) (γw : GName) (rid : w64)
    (fr : List (MsgWire × List w8)) (s s1 : C.S) (w : MsgWire) (bs : List w8)
    (Hfr : Chain C C.init fr s) (Hf : C.F s w bs s1) :
    ⊢ streamSent C N γw rid (chainBytes fr ++ bs) -∗ frameDep N γw rid fr.length w := by
  unfold streamSent
  iintro ⟨%fr', %s', %Hc, #Hfs⟩
  obtain ⟨Hc', z, hz⟩ := Hc
  have Hi := Hfr.frame Hf Hc' (by simpa [List.append_assoc] using hz)
  obtain ⟨hlt, Heq⟩ := List.getElem?_eq_some_iff.mp Hi
  ihave Hd := BigSepL.bigSepL_lookup (Φ := fun i f => frameDep N γw rid i f.1) Hi $$ Hfs
  simp only
  iexact Hd

end lemmas

end EtcdGrove
end Perennial
