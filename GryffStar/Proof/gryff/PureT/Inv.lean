/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/PureT/Inv.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).
gryff-star (G1.2, notes/epaxos-optimized-quorum-plan.md §14): the part's own. Changes from `Gryff/`'s:
the leader's own-copy facts (`own`, `OwnOK`) and the messages' `PropC`/`ExecC` facts are gone (no handler
of gryff-star's model needs them: a reply finds its copy or returns); new are `wr` (the waiting
recoveries have copies), `pq` (unit P's conservation of `ProposeChan`, so that `handlePropose`'s length
guard is refuted in the same pass), `LBok`'s RecoverOKs and set I, and the three new message kinds.

Unit A2 (totality): the invariant of reachable configurations.

* `SI P r s`: replica `r`'s state `s` (its id, the budget, the instance space's bounds and copies'
  shapes, the conflict table, `CommittedUpTo`, the coordinator's records, the waiting recoveries,
  `ProposeChan`'s conservation), where `P q` bounds the instance numbers of row `q` (in a
  configuration, `Pf st q`: the number of instances replica `q` created, `crtInstance[q]` at `q`).
* `MInv P st r m`: a message `m` in flight to `r` (its fields' shape; an EPaxos message's facts are
  state-free, `MInvE`; the coordinator's messages read its records).
* `Mono r s s'`: what a step of replica `r` keeps (the facts messages rely on).
-/
module

public import GryffStar.Proof.gryff.PureT.Basic

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.pure.tot

open model kahn

variable [GrN]

/-- The number of instances replica `q` created (`crtInstance[q]` at `q`). -/
def Pf (st : Fin nR → RState) (q : Fin nR) : Nat := ((st q).crt (rid32 q)).toNat

/-- `(q, i)` is an instance some replica created: `q` a row, `i` below its count. -/
def InstB (P : Fin nR → Nat) (q i : w32) : Prop := ∃ q' : Fin nR, q = rid32 q' ∧ i.toNat < P q'

/-- The entries of a set I (`(replica, instance, status)`) are in the instance space. -/
def InvOk (l : List (w32 × w32 × w32)) : Prop := ∀ e ∈ l, inBox e.1 e.2.1 = true

/-- A RecoverOK's shape: commands of the system's shape, from a replica. -/
def RepOk (x : PrepareReplyM) : Prop := cmdsOk x.cmds = true ∧ ∃ L : Fin nR, x.acceptorId = rid32 L

/-- Bookkeeping's shape. -/
structure LBok (lb : LB) : Prop where
  props : ∀ p ∈ lb.clientProposals, p.cmd.ok = true
  cmds : cmdsOk lb.cmds = true
  reps : ∀ x ∈ lb.prepareReplies, RepOk x
  inv : InvOk lb.inv

/-- A copy of instance `(q, i)`. -/
structure CopyOK (q i : w32) (c : Copy) : Prop where
  cmds : cmdsOk c.cmds = true
  leader : c.leader = q
  slot : c.slot = i
  lb : ∀ lb, c.lb = some lb → LBok lb

/-- A read record (every read completes at its first `Read1Reply`). -/
def FreshR (rop : ReadOp) : Prop :=
  rop.maxValTag = none ∧ rop.numRead1Replies = 1 ∧ rop.readsWithMaxTag = 0 ∧
    rop.determinedReadVal = false

/-- The coordinator's records (`maxN`, `OngoingReqs`, `wops`, `rops`; the keys used): reads' and
writes' entries are distinct, every write has its entry, every read record is fresh. -/
structure CoordOK (mx : w32) (oq : AMap 32 OngoingOp) (ws : AMap 64 WriteOp) (rs : AMap 64 ReadOp)
    (used : List (w32 × w32)) : Prop where
  oreq : ∀ k o, oq.get? k = some o → k.toNat ≤ mx.toNat ∧
    ∀ k' ∈ o.shortReads, k'.toNat ≤ mx.toNat ∧ ∀ o', oq.get? k' = some o' → o'.isRead = true
  wops : ∀ e ∈ ws, e.2.n.toNat ≤ mx.toNat ∧ (∃ o, oq.get? e.2.n = some o ∧ o.isRead = false) ∧
    e.2.maxValTag.v = -1 ∧ e.2.numWrite1Applies = 0 ∧ e.1 = shiftInts e.2.requestId e.2.clientId ∧
    (e.2.clientId, e.2.requestId) ∈ used
  wopsN : ∀ e1 ∈ ws, ∀ e2 ∈ ws, e1.2.n = e2.2.n → e1.1 = e2.1
  rops : ∀ id rop, rs.get? id = some rop → FreshR rop ∧ rop.n.toNat ≤ mx.toNat ∧
    ∀ o, oq.get? rop.n = some o → o.isRead = true

/-! ## `ProposeChan`'s conservation (unit P's `PropQ`, here part of `SI`) -/

/-- The number of proposals in a copy's bookkeeping. -/
def pl : Option Copy → Nat
  | some c => match c.lb with
    | some lb => lb.clientProposals.length
    | none => 0
  | none => 0

/-- The proposals of the copies in `L`. -/
def SumOn (L : List (w32 × w32)) (s : RState) : Nat := (L.map fun x => pl (s.inst x.1 x.2)).sum

/-- `L` lists every copy with proposals, once. -/
def CovL (L : List (w32 × w32)) (s : RState) : Prop :=
  L.Nodup ∧ ∀ x : w32 × w32, x ∉ L → pl (s.inst x.1 x.2) = 0

/-- The conservation: the proposals in `ProposeChan` and in the copies' bookkeeping number at most
the client requests handled. -/
def PQ (s : RState) : Prop := ∃ L, CovL L s ∧ s.proposeQ.length + SumOn L s ≤ s.nReqs

/-- Replica `r`'s state. -/
structure SI (P : Fin nR → Nat) (r : Fin nR) (s : RState) : Prop where
  id : s.id = rid32 r
  lcrt : s.crtInstance.length = nR
  lcut : s.committedUpTo.length = 5
  lconf : s.conf.length = nR
  nreq : s.nReqs ≤ 1048576
  budget : s.maxN.toNat + (s.crt (rid32 r)).toNat ≤ s.nReqs
  crt : ∀ q : Fin nR, (s.crt (rid32 q)).toNat ≤ P q
  inst : ∀ q i c, s.inst q i = some c → InstB P q i ∧ CopyOK q i c
  cut : ∀ q : Fin nR, s.cut (rid32 q) = -1 ∨ (s.cut (rid32 q)).toNat < 1048576
  conf : ∀ q : Fin nR, ∀ hi, s.confAt q.val = some hi → (s.inst (rid32 q) hi).isSome
  propQ : ∀ p ∈ s.proposeQ, p.cmd.ok = true
  usedPos : ∀ p ∈ s.used, 0 ≤ p.1.toInt
  coord : CoordOK s.maxN s.ongoingReqs s.wops s.rops s.used
  /-- every waiting recovery has its copy -/
  wr : ∀ e ∈ s.waitingRecoveries, (s.inst e.1 e.2).isSome
  /-- `ProposeChan`'s conservation -/
  pq : PQ s

/-- The coordinator `q`'s write with key `(cid, rid)`: the key is used, and its record (if any)
has its tag. -/
def WK (st : Fin nR → RState) (q : Fin nR) (rid cid : w32) : Prop :=
  0 ≤ cid.toInt ∧ (cid, rid) ∈ (st q).used ∧
    ∀ w, (st q).wops.get? (shiftInts rid cid) = some w → w.writeTag ≠ none

/-- `l` is the id of a replica other than `r` (a request's sender). -/
def LPeer (r : Fin nR) (l : w32) : Prop := ∃ L : Fin nR, L ≠ r ∧ l = rid32 L

/-- A ValidateOK's set I (its three lists, zipped as `handleValidateOK` reads them) is in the box. -/
def ZipOk (m : ValidateOKM) : Prop := InvOk (m.iReplica.zip (m.iInstance.zip m.iStatus))

/-- An EPaxos message in flight to `r` (state-free). -/
def MInvE (P : Fin nR → Nat) (r : Fin nR) : Msg → Prop
  | .preAccept m => LPeer r m.leaderId ∧ InstB P m.replica m.inst ∧ cmdsOk m.cmds = true
  | .preAcceptReply m => InstB P m.replica m.inst
  | .accept m => LPeer r m.leaderId ∧ InstB P m.replica m.inst ∧ cmdsOk m.cmds = true
  | .acceptReply m => InstB P m.replica m.inst
  | .commit m => InstB P m.replica m.inst ∧ cmdsOk m.cmds = true
  | .prepare m => LPeer r m.leaderId ∧ InstB P m.replica m.inst
  | .prepareReply m => InstB P m.replica m.inst ∧ RepOk m
  | .validate m => LPeer r m.leaderId ∧ InstB P m.replica m.inst ∧ cmdsOk m.cmds = true
  | .validateOK m => InstB P m.replica m.inst ∧ ZipOk m
  | .waiting m => InstB P m.replica m.inst
  | .executed m => InstB P m.replica m.inst
  | .executeOverwrite m => InstB P m.leader m.slot
  | _ => False

/-- A message in flight to `r`. -/
def MInv (P : Fin nR → Nat) (st : Fin nR → RState) (r : Fin nR) : Msg → Prop
  | .read1 m => m.k = 0 ∧ m.d = dep0 ∧ ∃ q : Fin nR, m.replicaId = rid32 q
  | .read2 _ => False
  | .read1Reply _ => True
  | .read2Reply _ => False
  | .write1 m => m.k = 0 ∧ slt m.d.key 0 = true ∧ m.forceWrite = 1 ∧ ∃ q : Fin nR, m.replicaId = rid32 q
  | .write2 m => m.k = 0 ∧ ∃ q : Fin nR, m.replicaId = rid32 q ∧ WK st q m.requestId m.clientId
  | .write1Reply m => m.vt.v = -1
  | .write2Reply m => WK st r m.requestId m.clientId
  | .preAccept m => MInvE P r (.preAccept m)
  | .preAcceptReply m => MInvE P r (.preAcceptReply m)
  | .accept m => MInvE P r (.accept m)
  | .acceptReply m => MInvE P r (.acceptReply m)
  | .commit m => MInvE P r (.commit m)
  | .prepare m => MInvE P r (.prepare m)
  | .prepareReply m => MInvE P r (.prepareReply m)
  | .validate m => MInvE P r (.validate m)
  | .validateOK m => MInvE P r (.validateOK m)
  | .waiting m => MInvE P r (.waiting m)
  | .executed m => MInvE P r (.executed m)
  | .executeOverwrite m => MInvE P r (.executeOverwrite m)

theorem MInvE.minv {P : Fin nR → Nat} {st : Fin nR → RState} {r : Fin nR} {m : Msg}
    (h : MInvE P r m) : MInv P st r m := by
  cases m <;> first | exact h | exact absurd h id

/-- The invariant of a configuration. -/
def InvC (c : Cfg gNet) : Prop :=
  (∀ r, SI (Pf c.st) r (c.st r)) ∧ ∀ r m, m ∈ c.inflight r → MInv (Pf c.st) c.st r m

/-- What a step of replica `r` from `s` to `s'` keeps. -/
structure Mono (r : Fin nR) (s s' : RState) : Prop where
  id : s'.id = s.id
  used : ∀ p ∈ s.used, p ∈ s'.used
  crt : (s.crt (rid32 r)).toNat ≤ (s'.crt (rid32 r)).toNat
  inst : ∀ q i, (s.inst q i).isSome → (s'.inst q i).isSome
  wt : ∀ rid cid, (cid, rid) ∈ s.used →
    (∀ w, s.wops.get? (shiftInts rid cid) = some w → w.writeTag ≠ none) →
    (∀ w, s'.wops.get? (shiftInts rid cid) = some w → w.writeTag ≠ none)

/-- The configuration's states after replica `r` steps to `s'`. -/
def upd (st : Fin nR → RState) (r : Fin nR) (s' : RState) : Fin nR → RState :=
  fun j => if j = r then s' else st j

/-- An output's obligation. -/
def OutOk (P : Fin nR → Nat) (st : Fin nR → RState) : Out → Prop
  | .send d m => MInv P st d m
  | .ext _ => True

/-- An EPaxos output's obligation (state-free). -/
def OutE (P : Fin nR → Nat) : Out → Prop
  | .send d m => MInvE P d m
  | .ext _ => True

theorem OutE.ok {P : Fin nR → Nat} {st : Fin nR → RState} {x : Out} (h : OutE P x) : OutOk P st x := by
  cases x with
  | send d m => exact MInvE.minv h
  | ext _ => trivial

/-- The postcondition of a step of replica `r` (states `st`) with result `(s', o)`. -/
def Post (st : Fin nR → RState) (r : Fin nR) (res : RState × List Out) : Prop :=
  Mono r (st r) res.1 ∧ SI (Pf (upd st r res.1)) r res.1 ∧
    ∀ x ∈ res.2, OutOk (Pf (upd st r res.1)) (upd st r res.1) x

end Perennial.gryff.pure.tot
