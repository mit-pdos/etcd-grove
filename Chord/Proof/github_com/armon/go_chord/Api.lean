/- Lean-first (no Rocq counterpart).

**go-chord's API: the vocabulary of its cross-package specs** (phase 2 interface,
`notes/chord-plain-plan.md` §7). What `chordnet` (the workload) and the top-level proof see of
go-chord; the specs themselves are in `Chord/Spec/github_com/armon/go_chord/`.

Every spec is over a set `ok` of vnodes (a pure predicate on `VnodeV`, `Wire.lean`), the one
cross-package parameter: the deployment chooses it (the deployment's vnodes, `chordnet`'s
`isDeplVnode`), and go-chord promises that every vnode it hands out (a lookup's answer, a
successor, a finger, a predecessor) is in it, if the vnodes it starts with are.

**The cross-package invariant: the wire.** Every address a vnode of `ok` names has the protocols
`reqProto ok` (what a dialer writes) and `repProto ok` (what the acceptor writes):
* a dialer writes whole frames of requests, each naming only `ok` vnodes (`reqOk`) and fitting
  a frame (`frameMax`);
* an acceptor writes whole frames of replies, the `j`-th answering (`repFor`) the `j`-th request
  of the connection, which the dialer has written (`sentLb cn false`: replies follow the
  requests they answer, as `handleConn` does, one at a time), the requests fitting a frame.
A dialer that sends one request at a time on a connection (`TCPTransport.call`: a pooled
connection is used by one call until its reply is read) so reads, as the `j`-th reply, an answer
of the kind it asked for, with `ok` vnodes only. Every fact here is pure, so the deployment's
start sets the protocols once, and a node that crashes and restarts finds them set.

* `chordAddr ok a` (persistent): the address `a` has those protocols.
* `chordNet ok` (persistent): every `ok` vnode's host is such an address, and the `ok` vnodes are
  small (`okSmall`: H2) and few (`okFew`: H4), both approved by the user 2026-12-12.
* `vnodePtr ok p` (persistent): `p` is a non-nil `*Vnode`, read-only for good, whose id and host
  form an `ok` vnode.
* `cfgOk cv`: the configuration `cv` is go-chord's default but for its stabilization interval
  (`DefaultConfig`, then `chordnet.Config`'s two stores).

**Sealed slots** (go-chord's own; their bodies are the go-chord prover's to write, in full, before any
proof relies on them (`LIFECYCLE.md`: the shared objects' lifecycle first), and to change; the specs
naming them fixed; persistent, by the laws below). What their bodies must cover (review,
`notes/review/chord-interface.md`, finding 2):
Layered so that no slot is recursive (the check of the repairs, (c)); Löb induction is needed only
for the methods' specs (a vnode's method calls its ring's `LocalTransport`, which may call a sibling's
method or the TCP transport, whose server dispatches to a vnode's method):
* `isTCPOut ok t` (part of `isTCP`): `t`'s fields read-only, but `shutdown` (atomic); `poolLock`
  guarding `pool`, every pooled `*tcpOutConn` owned with its fields, its `sock` the dialer's end of a
  connection to an address `chordAddr ok` with its send and receive tokens, at a request boundary:
  both directions whole frames of bounded messages (`frameMax`), as many replies read as requests
  written; `chordNet ok`. Its methods (`call` and the RPCs) never read `local`.
* `isVnodeCore ok lv`: the vnode's own `Vnode` read-only and `ok` (`vnodePtr ok`); `vn.ring` read-only,
  pointing to a ring with `isRingShared ok`; its lock `mu` guarding `successors` (8 entries, each nil or
  `vnodePtr ok`; once the first is not nil, no nil before a non-nil), `finger` (160 entries, each nil or
  `vnodePtr ok`), `last_finger` (below 160: `fixFingerTable` indexes `finger` with it), `predecessor`
  (nil or `vnodePtr ok`), `stabilized`, `timer`. It assumes no complete or stabilizing ring: a vnode is
  registered with every successor nil, a failed `Join` leaves its vnodes registered, with some
  successors or none and no timer, and `Leave` deregisters nothing; chordnet joins again, with the same
  ids, which replaces the transport's entries.
* `isRingShared ok r`: what a vnode's methods read through `vn.ring`, on timer and handler threads: the
  ring's `config` read-only (`cfgOk`, `hashBits` 160), `ring.mu` guarding `shutdown` (the channel
  `stopVnodes` makes: its receiving end `Leave`'s, its sending ends the vnodes' stabilizations'), and
  its `transport`, a `LocalTransport` whose `lock` (an `RWMutex`) guards `host` and `local` (every entry
  a `*Vnode` `vnodePtr ok` and a vnode core of the same ring) and whose `remote` is a TCP transport
  `isTCPOut ok`. Each ring has its own `LocalTransport` (`Ring.init`).
* `isTCP ok t` = `isTCPOut ok t` and the dispatch: `lock` (an `RWMutex`) guarding `local` (every entry a
  `*Vnode` `vnodePtr ok` and a vnode core `isVnodeCore ok`) and `inbound`.
* `isRing ok r` = `isRingShared ok r`, its `vnodes` (8) each a vnode core, and its transport's `remote`
  `isTCP ok`.
Until the go-chord prover writes them their bodies are `chordNet ok` only, which no proof may rely on.
-/
module

public import Chord.Proof.github_com.armon.go_chord.Wire
public import GooseLang.Ext.Net.Proto
public import Perennial.Proof.sync.RWMutexThreads
public import Perennial.Ghost.DGhostVar
public import Perennial.Proof.fmt.OutLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace github_com.armon.go_chord

attribute [local instance] GooseGlobalGS.gooseInvGS

section protos
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [Gg : GooseGlobalGS hlc GF]
variable [π : NetProtoGS]

/-- **What a dialer writes**: whole frames of requests naming only `ok` vnodes. -/
def reqProto (ok : VnodeV → Prop) : Proto GF := fun _ bs =>
  iprop(⌜∃ qs : List Req, bs = frames (qs.map encReq) ∧
    ∀ q ∈ qs, reqOk ok q ∧ (encReq q).length ≤ frameMax⌝)

/-- **What an acceptor writes**: whole frames of replies, the `j`-th answering (`repFor ok`) the
`j`-th request of the connection `cn`, which the dialer wrote (`sentLb cn false`). The requests fit
a frame (`frameMax`, as `reqProto` and `readFrame` have it): without the bound two streams of
requests could share their frames' headers (the length word wraps at `2^64`), and a dialer could
not tell which of its requests a reply pairs with. -/
def repProto (ok : VnodeV → Prop) : Proto GF := fun cn bs =>
  iprop(∃ (qs : List Req) (rs : List Rep),
    sentLb (Gg := Gg) cn false (frames (qs.map encReq)) ∗
    ⌜bs = frames (rs.map encRep) ∧ List.Forall₂ (repFor ok) (qs.take rs.length) rs ∧
      (∀ q ∈ qs, (encReq q).length ≤ frameMax) ∧ ∀ r ∈ rs, (encRep r).length ≤ frameMax⌝)

instance reqProto_persistent (ok : VnodeV → Prop) cn bs :
    Persistent (reqProto (GF := GF) ok cn bs) := by
  unfold reqProto; infer_instance

instance repProto_persistent (ok : VnodeV → Prop) cn bs :
    Persistent (repProto (Gg := Gg) ok cn bs) := by
  unfold repProto; infer_instance

/-- **The address `a` speaks go-chord's wire** with the vnodes `ok` (persistent). -/
def chordAddr (ok : VnodeV → Prop) (a : GoString) : IProp GF :=
  addrProto (Gg := Gg) a (reqProto ok) (repProto ok)

instance chordAddr_persistent (ok : VnodeV → Prop) a :
    Persistent (chordAddr (Gg := Gg) ok a) := by
  unfold chordAddr; infer_instance

/-- **The `ok` vnodes are small** (H2, `notes/hub-requests.md`; carried by `chordNet`, approved by the user 2026-12-12): their ids and hosts at most `2^20`
bytes, so that a request naming them fits the encoder's bounds (`marshal`'s writes take a buffer
below `2^62` bytes). -/
def okSmall (ok : VnodeV → Prop) : Prop :=
  ∀ v, ok v → v.id.length ≤ 2 ^ 20 ∧ v.host.length ≤ 2 ^ 20

/-- **The `ok` vnodes are few** (H4, `notes/hub-requests.md`; approved by the user 2026-12-12): at
most `2^32` of them, so that the transport's registered vnodes (a map keyed by vnode) are, and a
reply listing them fits the encoder's bounds. -/
def okFew (ok : VnodeV → Prop) : Prop :=
  ∃ l : List VnodeV, l.length ≤ 2 ^ 32 ∧ ∀ v, ok v → v ∈ l

/-- **Every `ok` vnode's host speaks the wire** (persistent): what a node needs to dial any vnode
it learns of. -/
def chordNet (ok : VnodeV → Prop) : IProp GF :=
  iprop((□ ∀ v : VnodeV, ⌜ok v⌝ -∗ chordAddr (Gg := Gg) ok v.host) ∗ ⌜okSmall ok⌝ ∗ ⌜okFew ok⌝)

instance chordNet_persistent (ok : VnodeV → Prop) : Persistent (chordNet (Gg := Gg) ok) := by
  unfold chordNet; infer_instance

theorem chordNet_addr (ok : VnodeV → Prop) (v : VnodeV) (h : ok v) :
    chordNet (Gg := Gg) ok ⊢ chordAddr ok v.host := by
  unfold chordNet
  iintro ⟨#H, -⟩
  iapply H
  ipureintro; exact h

/-- The `ok` vnodes are small (H2). -/
theorem chordNet_small (ok : VnodeV → Prop) : chordNet (Gg := Gg) ok ⊢ ⌜okSmall ok⌝ := by
  unfold chordNet
  iintro ⟨-, %h, -⟩
  ipureintro; exact h

/-- The `ok` vnodes are few (H4). -/
theorem chordNet_few (ok : VnodeV → Prop) : chordNet (Gg := Gg) ok ⊢ ⌜okFew ok⌝ := by
  unfold chordNet
  iintro ⟨-, -, %h⟩
  ipureintro; exact h

/-- **The start's law**: setting every address of `addrs` to go-chord's wire, where every `ok`
vnode's host is one of them, gives `chordNet ok` (the deployment's start, `chord_dist.chord_start`). -/
theorem chordNet_start (ok : VnodeV → Prop) (addrs : List GoString)
    (h : ∀ v, ok v → v.host ∈ addrs) (hs : okSmall ok) (hf : okFew ok) :
    ⊢ regCtx (Gg := Gg) -∗ ([∗list] a ∈ addrs, addrUnset (Gg := Gg) a) ={⊤}=∗
      chordNet (Gg := Gg) ok := by
  iintro #Hreg Hs
  imod addrs_set_proto (Gg := Gg) ⊤ (fun _ => reqProto (GF := GF) ok)
    (fun _ => repProto (Gg := Gg) ok) addrs $$ Hreg Hs with #Hps
  imodintro
  unfold chordNet
  isplitl []
  imodintro
  iintro %v %hv
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (h v hv)
  unfold chordAddr
  iapply (BigSepL.bigSepL_lookup (Φ := fun _ a => addrProto (Gg := Gg) a
    (reqProto (GF := GF) ok) (repProto (Gg := Gg) ok)) hk) $$ Hps
  isplitl []
  · ipureintro; exact hs
  ipureintro; exact hf

end protos

section cfg
variable [GooseExts] [go_gctx : GoGlobalContext] [GoSemanticsFunctions]

/-- **The configuration `cv` is go-chord's default** but for its stabilization interval:
`NumVnodes` and `NumSuccessors` 8, SHA-1 ids (`HashFunc` is `sha1.New`), no delegate. -/
def cfgOk (cv : github_com.armon.go_chord.Config) : Prop :=
  cv.NumVnodes' = W64 8 ∧ cv.NumSuccessors' = W64 8 ∧
    cv.HashFunc' = functions crypto.sha1.New [] ∧ cv.Delegate' = interface.nil

end cfg

section vocab
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- **`p` is an `ok` vnode** (persistent): a non-nil `*Vnode`, read-only for good, with its id's
bytes read-only, whose id and host form an `ok` vnode. -/
def vnodePtr (ok : VnodeV → Prop) (p : Loc) : IProp GF :=
  iprop(∃ (v : github_com.armon.go_chord.Vnode) (id : List w8),
    ⌜p ≠ null⌝ ∗ p ↦□ v ∗ v.Id' ↦*□ id ∗ ⌜ok ⟨id, v.Host'⟩⌝)

instance vnodePtr_persistent (ok : VnodeV → Prop) (p : Loc) :
    Persistent (vnodePtr (GF := GF) ok p) := by
  unfold vnodePtr; infer_instance

/-- The `Transport` interface value of the `*TCPTransport` `t` (how `chordnet` passes it). -/
def tcpTransportVal (t : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType github_com.armon.go_chord.TCPTransport.ty) #t

/-! ### The slots' bodies (the go-chord prover's; `notes/chord-gochord-notes.md`, §1)

Layered so that no definition is recursive: a vnode's own part (`vnLocal`) names its ring but not
the ring's predicate; the ring's shared part (`isRingShared`) holds its `LocalTransport`, whose
entries are `vnLocal`s of the same ring; a vnode core (`isVnodeCore`) is a `vnLocal` with its ring's
shared part. The TCP transport's outbound part (`isTCPOut`: the pool) names no vnode; its dispatch
part (`isTCPIn`) holds vnode cores. -/

/-- A pointer field's value: nil, or an `ok` vnode (persistent). -/
def optVnodePtr (ok : VnodeV → Prop) (p : Loc) : IProp GF :=
  iprop(⌜p = null⌝ ∨ vnodePtr ok p)

instance optVnodePtr_persistent (ok : VnodeV → Prop) (p : Loc) :
    Persistent (optVnodePtr (GF := GF) ok p) := by
  unfold optVnodePtr; infer_instance

/-- **`p`'s vnode has the id `id`** (persistent): `p` points, read-only for good, to a `Vnode`
whose id's bytes are `id`, read-only for good. -/
def vnodeId (p : Loc) (id : List w8) : IProp GF :=
  iprop(∃ v : github_com.armon.go_chord.Vnode, p ↦□ v ∗ v.Id' ↦*□ id)

instance vnodeId_persistent (p : Loc) (id : List w8) : Persistent (vnodeId (GF := GF) p id) := by
  unfold vnodeId; infer_instance

/-- **The non-nil pointers of `ps` have ids sorted clockwise from `h`** (persistent), strictly
(`ringSorted`: so no vnode twice). What a lookup for the key with hash `h` answers. -/
def ptrsSorted (h : List w8) (ps : List Loc) : IProp GF :=
  iprop(∃ ids : List (List w8), ⌜ringSorted h ids⌝ ∗
    [∗list] p;id ∈ ps.filter (fun p => decide (p ≠ null));ids, vnodeId p id)

instance ptrsSorted_persistent (h : List w8) (ps : List Loc) :
    Persistent (ptrsSorted (GF := GF) h ps) := by
  unfold ptrsSorted; infer_instance

/-- **The successors' shape**: the first is nil, or the list is non-nils then nils. A nil first
successor is absorbing (no writer but the creator makes the first one non-nil), and with a non-nil
first one this is what makes `FindSuccessors`' answers free of nil once their trailing nils are
trimmed. -/
def succShape (ps : List Loc) : Prop :=
  ps.head? = some null ∨ ∃ a b, ps = a ++ b ∧ (∀ p ∈ a, p ≠ null) ∧ (∀ p ∈ b, p = null)

/-- **A local vnode's successors** (persistent): an ordered set, as the location table of MIT's
Chord: the first `ids.length` are non-nil `ok` vnodes whose ids `ids` are sorted clockwise from the
vnode's own id `myId`, strictly and past it (`ringSorted myId (myId :: ids)`: none is the vnode
itself, none repeats), the rest are nil. -/
def succList (ok : VnodeV → Prop) (lv : Loc) (succs : List Loc) : IProp GF :=
  iprop(∃ (myId : List w8) (ids : List (List w8)),
    vnodeId (lv.[localVnode, go!"Vnode"]) myId ∗
    ⌜ids.length ≤ succs.length ∧ (∀ p ∈ succs.drop ids.length, p = null) ∧
      ringSorted myId (myId :: ids)⌝ ∗
    [∗list] p;id ∈ succs.take ids.length;ids, vnodePtr ok p ∗ vnodeId p id)

instance succList_persistent (ok : VnodeV → Prop) (lv : Loc) (succs : List Loc) :
    Persistent (succList (GF := GF) ok lv succs) := by
  unfold succList; infer_instance

/-- **A local vnode's lock invariant** (`lv.mu`): its successors (8, an ordered set `succList`, each
nil or `ok`, in the shape `succShape`), its fingers (160, each nil or `ok`), `last_finger` (below 160: `fixFingerTable`
indexes `finger` with it), its predecessor (nil or `ok`), `stabilized` and `timer`; and half of
the ghost flag `γ` (`started`), the other half the creator's: before the creator's first write of
the successors, every one is nil. The flag is monotone: once `true` the invariant's part is
persistent (`DFrac.discard`), so a reader of `true` keeps a witness against a later `false`. -/
def vnLockInv (ok : VnodeV → Prop) (lv : Loc) (γ : GName) : IProp GF :=
  iprop(∃ (succS fingS : GoSlice) (succs fings : List Loc) (lastf : w64) (pred : Loc)
      (stab : time.Time) (tmr : Loc) (started : Bool),
    lv.[localVnode, go!"successors"] ↦ succS ∗ succS ↦* succs ∗
    lv.[localVnode, go!"finger"] ↦ fingS ∗ fingS ↦* fings ∗
    lv.[localVnode, go!"last_finger"] ↦ lastf ∗
    lv.[localVnode, go!"predecessor"] ↦ pred ∗
    lv.[localVnode, go!"stabilized"] ↦ stab ∗
    lv.[localVnode, go!"timer"] ↦ tmr ∗
    dghostVar γ (if started then DFrac.discard else DFrac.own ((1 : Qp).half)) started ∗
    ⌜succs.length = 8 ∧ fings.length = 160 ∧ 0 ≤ sint.Z lastf ∧ sint.Z lastf < 160 ∧
      succShape succs ∧ (started = false → ∀ p ∈ succs, p = null)⌝ ∗
    succList ok lv succs ∗ ([∗list] p ∈ fings, optVnodePtr ok p) ∗
    optVnodePtr ok pred)

/-- **A local vnode of the ring `r`**, its own part, with its ghost flag `γ` (persistent): its
embedded `Vnode` is an `ok` vnode (`&lv.Vnode`, what it registers and hands out), its `ring` field
is `r` for good, and its lock `mu` has the invariant `vnLockInv` with the ghost flag `γ`. -/
def vnLocalG (ok : VnodeV → Prop) (r lv : Loc) (γ : GName) : IProp GF :=
  iprop(vnodePtr ok (lv.[localVnode, go!"Vnode"]) ∗
    lv.[localVnode, go!"ring"] ↦□ r ∗
    (∃ γm, sync.isMutex γm (lv.[localVnode, go!"mu"]) (vnLockInv ok lv γ)))

instance vnLocalG_persistent (ok : VnodeV → Prop) (r lv : Loc) (γ : GName) :
    Persistent (vnLocalG (GF := GF) ok r lv γ) := by
  unfold vnLocalG; infer_instance

/-- **A local vnode of the ring `r`**, its own part (persistent): `vnLocalG` with some flag. -/
def vnLocal (ok : VnodeV → Prop) (r lv : Loc) : IProp GF :=
  iprop(∃ γ : GName, vnLocalG ok r lv γ)

instance vnLocal_persistent (ok : VnodeV → Prop) (r lv : Loc) :
    Persistent (vnLocal (GF := GF) ok r lv) := by
  unfold vnLocal; infer_instance

/-- The `VnodeRPC` interface value of the local vnode `lv` (what `init` registers). -/
def vnodeRPCVal (lv : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType localVnode.ty) #lv

/-- A registered `*localRPC` (read-only for good): the vnode `&lv.Vnode` and the object `lv`,
which satisfies `P`. -/
def rpcEntry (P : Loc → IProp GF) (rpc : Loc) : IProp GF :=
  iprop(∃ lv : Loc, rpc ↦□ localRPC.mk (lv.[localVnode, go!"Vnode"]) (vnodeRPCVal lv) ∗ P lv)

instance rpcEntry_persistent (P : Loc → IProp GF) [∀ lv, Persistent (P lv)] (rpc : Loc) :
    Persistent (rpcEntry (GF := GF) P rpc) := by
  unfold rpcEntry; infer_instance

/-- The bag-of-booleans channel `sd` (no content; never closed): what `stopVnodes` makes and the
stabilizations send on. (`isChanBag γ sd (fun _ => True)`'s body, at any `HasLC`.) -/
def shutChOk (sd : Loc) : IProp GF :=
  iprop(∃ γ : ChanNames, isChan sd γ Bool ∗
    inv nroot iprop(∃ (s : ChanState Bool), "Hch" ∷ ownChan γ Bool s ∗
      (match s with
       | .Idle => iprop(True)
       | .SndPending _ => iprop(True)
       | .SndCommit _ => iprop(True)
       | .Buffered vs => iprop([∗list] _v ∈ vs, True)
       | .Closed _ => iprop(False)
       | _ => iprop(True))))

instance shutChOk_persistent (sd : Loc) : Persistent (shutChOk (GF := GF) sd) := by
  unfold shutChOk; infer_instance

/-- **`ring.mu`'s invariant**: `shutdown` is nil, or `stopVnodes`' channel. -/
def ringMuInv (r : Loc) : IProp GF :=
  iprop(∃ sd : Loc, r.[Ring, go!"shutdown"] ↦ sd ∗ (⌜sd = null⌝ ∨ shutChOk sd))

/-- A pooled connection to `host` at a request boundary: the `*tcpOutConn` `o` (owned), its socket
the dialer's end of a connection `cn` dialed to `host`, with its send token (it wrote the frames of
the requests `qs`, each `reqOk` and fitting a frame) and its receive token (it read the frames of
the replies `rs`, each fitting a frame), as many replies read as requests written. -/
def pooledConn (ok : VnodeV → Prop) (host : GoString) (o : Loc) : IProp GF :=
  iprop(∃ (sock : Loc) (used : time.Time) (cn : Nat) (la ra : GoInterface) (qs : List Req)
      (rs : List Rep),
    o ↦ tcpOutConn.mk host sock used ∗ net.connAt sock cn false host la ra ∗
    sendTok (Gg := hG.goose_globalGS) cn false (reqProto ok) (frames (qs.map encReq)) ∗
    recvTok (Gg := hG.goose_globalGS) cn false (repProto ok) (frames (rs.map encRep)) ∗
    ⌜qs.length = rs.length ∧ (∀ q ∈ qs, reqOk ok q ∧ (encReq q).length ≤ frameMax) ∧
      ∀ r ∈ rs, (encRep r).length ≤ frameMax⌝)

/-- **`poolLock`'s invariant**: the `pool` field and its map, each host's slice (with its
capacity: `getConn` pops, `returnConn` appends) of pooled connections to that host. -/
def poolInv (ok : VnodeV → Prop) (t : Loc) : IProp GF :=
  iprop(∃ (pm : Loc) (mv : GMap GoString GoSlice),
    t.[TCPTransport, go!"pool"] ↦ pm ∗ pm ↦$ mv ∗
    [∗map] host ↦ sl ∈ mv, ∃ cs : List Loc, sl ↦* cs ∗ ownSliceCap Loc sl (DFrac.own 1) ∗
      [∗list] o ∈ cs, pooledConn ok host o)

/-- The namespace of the TCP transport's `shutdown` word. -/
def tcpShutN : Namespace := nroot.@"chord_tcp_shutdown"

/-- **`t`'s outbound part** (persistent): its fields read-only but `shutdown` (atomic, in an
invariant) and `pool` (under `poolLock`); `poolLock`'s invariant; every `ok` vnode's host speaks the
wire. What `call` and the RPCs need; they never read `local`. -/
@[no_expose] def isTCPOut (ok : VnodeV → Prop) (t : Loc) : IProp GF :=
  iprop(∃ (sock : Loc) (tmo maxIdle : time.Duration),
    t.[TCPTransport, go!"sock"] ↦□ sock ∗ t.[TCPTransport, go!"timeout"] ↦□ tmo ∗
    t.[TCPTransport, go!"maxIdle"] ↦□ maxIdle ∗
    inv tcpShutN iprop(∃ x : w32, t.[TCPTransport, go!"shutdown"] ↦ x) ∗
    (∃ γm, sync.isMutex γm (t.[TCPTransport, go!"poolLock"]) (poolInv ok t)) ∗
    chordNet (Gg := hG.goose_globalGS) ok ∗ ⌜okSmall ok⌝)

instance isTCPOut_persistent (ok : VnodeV → Prop) (t : Loc) :
    Persistent (isTCPOut (GF := GF) ok t) := by
  unfold isTCPOut; infer_instance

/-- The namespaces of the two transports' reader pools. -/
def ltPoolN : Namespace := nroot.@"chord_lt_rpool"
def tcpPoolN : Namespace := nroot.@"chord_tcp_rpool"

/-- **An `RWMutex` whose reader tokens are paid for by thread tokens** (persistent; H1, decided by
the user 2026-12-12): the guard (for the writers) and a thread pool (`threadPool.isThreadPool`) of
its reader tokens, which a reader borrows with its `threadTok` for one critical section
(`RWMutexThreads.lean`). -/
def rwPool (N : Namespace) (rw : Loc) (P : Qp → IProp GF) : IProp GF :=
  iprop(sync.isRWMutexGuard rw P ∗ ∃ γp : GName, threadPool.isThreadPool N γp (sync.ownRWMutex rw P))

instance rwPool_persistent (N : Namespace) (rw : Loc) (P : Qp → IProp GF) :
    Persistent (rwPool (GF := GF) N rw P) := by
  unfold rwPool; infer_instance

/-- **The ring `r`'s `LocalTransport` `lt`'s lock resource** (fractional): `host`, the map
`local` (`lm`), every entry a registered vnode of `r`. -/
def ltLockP (ok : VnodeV → Prop) (r lt lm : Loc) (q : Qp) : IProp GF :=
  iprop(∃ (host : GoString) (mv : GMap GoString Loc),
    lt.[LocalTransport, go!"host"] ↦{DFrac.own q} host ∗ lm ↦${DFrac.own q} mv ∗
    [∗map] _k ↦ rpc ∈ mv, rpcEntry (vnLocal ok r) rpc)

/-- **The ring `r`'s `LocalTransport` `lt` over the TCP transport `t`** (persistent): `remote`
(`t`, its outbound part) and `local` read-only, `lock` guarding `ltLockP`. -/
def isLocalTr (ok : VnodeV → Prop) (r lt t : Loc) : IProp GF :=
  iprop(∃ lm : Loc, lt.[LocalTransport, go!"remote"] ↦□ tcpTransportVal t ∗
    lt.[LocalTransport, go!"local"] ↦□ lm ∗ isTCPOut ok t ∗
    rwPool ltPoolN (lt.[LocalTransport, go!"lock"]) (ltLockP ok r lt lm))

instance isLocalTr_persistent (ok : VnodeV → Prop) (r lt t : Loc) :
    Persistent (isLocalTr (GF := GF) ok r lt t) := by
  unfold isLocalTr; infer_instance

/-- **What a vnode's methods read through `vn.ring`** (persistent), with its `LocalTransport`
`lt` over the TCP transport `t`: `config` (`cfgOk`, `hashBits` 160), `transport`, `ring.mu`. -/
def isRingSharedAt (ok : VnodeV → Prop) (r lt t : Loc) : IProp GF :=
  iprop(∃ (cfg : Loc) (cv : github_com.armon.go_chord.Config),
    r.[Ring, go!"config"] ↦□ cfg ∗ cfg ↦□ cv ∗ ⌜cfgOk cv ∧ cv.hashBits' = W64 160⌝ ∗
    r.[Ring, go!"transport"] ↦□ interface.mkOk (go.GoType.PointerType LocalTransport.ty) #lt ∗
    (∃ γm, sync.isMutex γm (r.[Ring, go!"mu"]) (ringMuInv r)) ∗ isLocalTr ok r lt t)

instance isRingSharedAt_persistent (ok : VnodeV → Prop) (r lt t : Loc) :
    Persistent (isRingSharedAt (GF := GF) ok r lt t) := by
  unfold isRingSharedAt; infer_instance

/-- **The ring `r`'s shared part** (persistent; sealed). -/
@[no_expose] def isRingShared (ok : VnodeV → Prop) (r : Loc) : IProp GF :=
  iprop(∃ lt t : Loc, isRingSharedAt ok r lt t)

instance isRingShared_persistent (ok : VnodeV → Prop) (r : Loc) :
    Persistent (isRingShared (GF := GF) ok r) := by
  unfold isRingShared; infer_instance

/-- **A vnode core** (persistent; sealed): a local vnode of some ring, with the ring's shared part. -/
@[no_expose] def isVnodeCore (ok : VnodeV → Prop) (lv : Loc) : IProp GF :=
  iprop(∃ r : Loc, vnLocal ok r lv ∗ isRingShared ok r)

instance isVnodeCore_persistent (ok : VnodeV → Prop) (lv : Loc) :
    Persistent (isVnodeCore (GF := GF) ok lv) := by
  unfold isVnodeCore; infer_instance

/-- The key under which a vnode is registered (`Vnode.String`: `fmt.Sprintf("%x", vn.Id)`). -/
def vnKey (id : List w8) : GoString := fmt.render [.dir none fmt.verb_x] [.bytes id DFrac.discard]

/-- **The TCP transport's dispatch lock resource** (fractional): the maps `local` (`lm`: every entry
a registered vnode core) and `inbound` (`im`: the inbound connections, no content). -/
def tcpLockP (ok : VnodeV → Prop) (lm im : Loc) (q : Qp) : IProp GF :=
  iprop(∃ (mv : GMap GoString Loc) (iv : GMap Loc Unit),
    lm ↦${DFrac.own q} mv ∗ im ↦${DFrac.own q} iv ∗ ([∗map] _k ↦ rpc ∈ mv, rpcEntry (isVnodeCore ok) rpc) ∗
    ⌜∀ k, (mv !! k).isSome → ∃ v, ok v ∧ k = vnKey v.id⌝)

/-- **`t`'s dispatch part** (persistent): `local` and `inbound` read-only, `lock` guarding them. -/
def isTCPIn (ok : VnodeV → Prop) (t : Loc) : IProp GF :=
  iprop(∃ lm im : Loc, t.[TCPTransport, go!"local"] ↦□ lm ∗ t.[TCPTransport, go!"inbound"] ↦□ im ∗
    rwPool tcpPoolN (t.[TCPTransport, go!"lock"]) (tcpLockP ok lm im))

instance isTCPIn_persistent (ok : VnodeV → Prop) (t : Loc) :
    Persistent (isTCPIn (GF := GF) ok t) := by
  unfold isTCPIn; infer_instance

/-! ### The sealed slots -/

/-- **`t` is go-chord's TCP transport over the vnodes `ok`** (sealed): its outbound part (the pool)
and its dispatch part (the registered vnode cores). -/
@[no_expose] def isTCP (ok : VnodeV → Prop) (t : Loc) : IProp GF :=
  iprop(isTCPOut ok t ∗ isTCPIn ok t)

instance isTCP_persistent (ok : VnodeV → Prop) (t : Loc) : Persistent (isTCP (GF := GF) ok t) := by
  unfold isTCP; infer_instance

/-- **`r` is a ring whose vnodes are `ok`** (sealed): its shared part (with its `LocalTransport` over
the TCP transport `t`), its 8 vnodes read-only (`vnodes`, sorted by `init`) each a local vnode of
`r`, and `t`'s dispatch part. -/
@[no_expose] def isRing (ok : VnodeV → Prop) (r : Loc) : IProp GF :=
  iprop(∃ (lt t : Loc) (vsl : GoSlice) (lvs : List Loc),
    isRingSharedAt ok r lt t ∗ isTCPIn ok t ∗
    r.[Ring, go!"vnodes"] ↦□ vsl ∗ vsl ↦*□ lvs ∗ ⌜lvs.length = 8⌝ ∗
    [∗list] lv ∈ lvs, vnLocal ok r lv)

instance isRing_persistent (ok : VnodeV → Prop) (r : Loc) : Persistent (isRing (GF := GF) ok r) := by
  unfold isRing; infer_instance


end vocab

end github_com.armon.go_chord

end Perennial
