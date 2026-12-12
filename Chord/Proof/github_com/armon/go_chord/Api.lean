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
  of the connection, which the dialer has written (`sentLb cn false R`: replies follow the
  requests they answer, as `handleConn` does, one at a time).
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

**Sealed slots** (go-chord's own; their bodies are the go-chord prover's to write and change, the
specs naming them fixed; persistent, by the laws below):
* `isTCP ok t`: `t` is a `*TCPTransport` (`InitTCPTransport`'s), listening at an address of
  protocols `chordAddr ok`, whose registered vnodes are `ok` local vnodes. Intended body: its
  fields read-only; its `lock` (`RWMutex`) guarding `local` (every entry an `ok` vnode and a
  local vnode, `isLocalVnode`), `inbound`; its `poolLock` guarding `pool` (every pooled
  connection the dialer's end of a connection to an address `chordAddr ok`, with its send and
  receive tokens, at a request boundary: as many replies read as requests written);
  `chordNet ok`.
* `isRing ok r`: `r` is a ring (`Create`'s or `Join`'s) whose vnodes are `ok` local vnodes. Intended
  body: its `config` read-only (`cfgOk`, `hashBits` 160), its transport a `LocalTransport` over a
  `TCPTransport` `isTCP ok`, its vnodes (8, sorted) each `isLocalVnode ok`: a lock (`mu`) whose
  invariant holds the vnode's `successors` (8 entries, each nil or `vnodePtr ok`; when the first is
  not nil, no nil before a non-nil, `notes/chord-plain-plan.md` §7), `finger` (160 entries, each
  nil or `vnodePtr ok`), `predecessor` (nil or `vnodePtr ok`), `last_finger`, `stabilized`,
  `timer`; its own `Vnode` read-only and `ok`; `ring.mu` guarding `shutdown`.
Until the go-chord prover writes them, their bodies are `chordNet ok` only (the debt is theirs:
no proof may rely on the placeholder).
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
`j`-th request of the connection `cn`, which the dialer wrote (`sentLb cn false R`). -/
def repProto (ok : VnodeV → Prop) : Proto GF := fun cn bs =>
  iprop(∃ (R : List w8) (qs : List Req) (rs : List Rep),
    sentLb (Gg := Gg) cn false R ∗
    ⌜frames (qs.map encReq) <+: R ∧ bs = frames (rs.map encRep) ∧ rs.length ≤ qs.length ∧
      List.Forall₂ (repFor ok) (qs.take rs.length) rs ∧
      ∀ r ∈ rs, (encRep r).length ≤ frameMax⌝)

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
