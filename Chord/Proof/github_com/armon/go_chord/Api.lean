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
* `chordNet ok` (persistent): every `ok` vnode's host is such an address.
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

/-- **Every `ok` vnode's host speaks the wire** (persistent): what a node needs to dial any vnode
it learns of. -/
def chordNet (ok : VnodeV → Prop) : IProp GF :=
  iprop(□ ∀ v : VnodeV, ⌜ok v⌝ -∗ chordAddr (Gg := Gg) ok v.host)

instance chordNet_persistent (ok : VnodeV → Prop) : Persistent (chordNet (Gg := Gg) ok) := by
  unfold chordNet; infer_instance

theorem chordNet_addr (ok : VnodeV → Prop) (v : VnodeV) (h : ok v) :
    chordNet (Gg := Gg) ok ⊢ chordAddr ok v.host := by
  unfold chordNet
  iintro #H
  iapply H
  ipureintro; exact h

/-- **The start's law**: setting every address of `addrs` to go-chord's wire, where every `ok`
vnode's host is one of them, gives `chordNet ok` (the deployment's start, `chord_dist.chord_start`). -/
theorem chordNet_start (ok : VnodeV → Prop) (addrs : List GoString)
    (h : ∀ v, ok v → v.host ∈ addrs) :
    ⊢ regCtx (Gg := Gg) -∗ ([∗list] a ∈ addrs, addrUnset (Gg := Gg) a) ={⊤}=∗
      chordNet (Gg := Gg) ok := by
  iintro #Hreg Hs
  imod addrs_set_proto (Gg := Gg) ⊤ (fun _ => reqProto (GF := GF) ok)
    (fun _ => repProto (Gg := Gg) ok) addrs $$ Hreg Hs with #Hps
  imodintro
  unfold chordNet
  imodintro
  iintro %v %hv
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (h v hv)
  unfold chordAddr
  iapply (BigSepL.bigSepL_lookup (Φ := fun _ a => addrProto (Gg := Gg) a
    (reqProto (GF := GF) ok) (repProto (Gg := Gg) ok)) hk) $$ Hps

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

/-! ### The sealed slots -/

/-- **`t` is go-chord's TCP transport over the vnodes `ok`** (sealed; see the file header for its
intended body, the go-chord prover's). -/
@[no_expose] def isTCP (ok : VnodeV → Prop) (_t : Loc) : IProp GF :=
  iprop(chordNet (Gg := hG.goose_globalGS) ok)

instance isTCP_persistent (ok : VnodeV → Prop) (t : Loc) : Persistent (isTCP (GF := GF) ok t) := by
  unfold isTCP; infer_instance

/-- **`r` is a ring whose vnodes are `ok`** (sealed; see the file header for its intended body,
the go-chord prover's). -/
@[no_expose] def isRing (ok : VnodeV → Prop) (_r : Loc) : IProp GF :=
  iprop(chordNet (Gg := hG.goose_globalGS) ok)

instance isRing_persistent (ok : VnodeV → Prop) (r : Loc) : Persistent (isRing (GF := GF) ok r) := by
  unfold isRing; infer_instance

/-- The `Transport` interface value of the `*TCPTransport` `t` (how `chordnet` passes it). -/
def tcpTransportVal (t : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType github_com.armon.go_chord.TCPTransport.ty) #t

end vocab

end github_com.armon.go_chord

end Perennial
