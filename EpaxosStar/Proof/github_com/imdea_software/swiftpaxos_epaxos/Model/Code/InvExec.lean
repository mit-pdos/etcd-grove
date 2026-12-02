/-
The execution invariant of the code-level system (`InvExec`, notes/epaxos-optimized-quorum-plan.md
§12.4), and `CInv S := Inv S.core ∧ InvExec S`.

The conjuncts are `Epaxos/`'s (`Model/InvDefs.lean`: `Inv.execClosed`, `execCursor`, `execPrefix`,
`slots`, `clientOps`, `InvExec`, `ExecLo`, and the parts of `Inv.wf` the executor and the proposals
read), restated over `CSys`: a decided value is `committedVal` (a Commit sent, or a replica's commit:
`commitIssued` of the protocol's history), "executed at `r`" is `∈ execLog r`, the deps are the
model's `Int` vectors read by `inDeps`. Their preservation uses, of the protocol, only Agreement and
Visibility (M2's theorems) and per-handler facts on committed records (`ComKeep.lean`).

Not ported: `Inv.execOrder` (the log's order; `ord` on the execution sequence implies it),
`Inv.commitMsgs` (`committedVal` is now `commitIssued`, which counts a Commit sent), and everything
of `InvPM`/`Bcast` (the old protocol's reply invariants and pending broadcasts).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.CSys
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.InvDefs
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Unique

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

open github_com.imdea_software.swiftpaxos_epaxos.kvs

variable [EpN]

namespace CSys

/-- `x` is decided with `v`: a Commit of `v` was sent, or a replica committed `v`. -/
def committedVal (S : CSys) (x : InstId) (v : Val WCmd) : Prop := ∃ b, commitIssued S.core x b v

/-- The edge `x → y` of the decided graph. -/
def dEdge (S : CSys) (x y : InstId) : Prop :=
  ∃ v, S.committedVal x v ∧ y.q < nR ∧ inDeps v.deps y = true

/-- The execution order inside a component (fix E2): `(seq, replica, instance)`. -/
def sccOrd (S : CSys) (x y : InstId) : Prop :=
  ∃ vx vy, S.committedVal x vx ∧ S.committedVal y vy ∧
    (vx.seq < vy.seq ∨ (vx.seq = vy.seq ∧ (x.q < y.q ∨ (x.q = y.q ∧ x.i ≤ y.i))))

/-- Replica `r`'s execution sequence: its log, then the rest of the component it executes. -/
def eseq (S : CSys) (r : Nat) : List InstId := S.execLog r ++ S.execCur r

/-- Instance `x` no longer holds its proposals: it is decided as a Nop (`committedHere`'s
re-proposal test) and its leader's bookkeeping dropped the proposals. -/
def propDead (S : CSys) (x : InstId) : Prop :=
  (∃ v, S.committedVal x v ∧ isNop v.cmds = true) ∧
  ∀ w lb, (S.core.rs x.q).inst x = some w → w.lb = some lb → lb.clientProposals = none

end CSys

/-- The execution invariant. -/
structure InvExec (S : CSys) : Prop where
  /-- (new) the outbox is a suffix of its stream: what was handed to `SendMsg` comes first -/
  outboxSuffix : ∀ fr to, ∃ W, S.core.net fr to = W ++ S.outbox fr to
  /-- (execClosed) the log lists each executed instance once -/
  logNodup : ∀ r < nR, (S.execLog r).Nodup
  /-- (execClosed) an executed instance is held committed with commands, with a decided value (the
  code's status EXECUTED, which every protocol test reads as `>= COMMITTED`) -/
  logCommitted : ∀ r < nR, ∀ x ∈ S.execLog r, ∃ w, (S.core.rs r).inst x = some w ∧
    stCOMMITTED ≤ w.status ∧ w.cmds ≠ none ∧ S.committedVal x (valOf w)
  /-- (execClosed) what an executed instance points to is executed or in the component being
  executed -/
  logClosed : ∀ r < nR, ∀ x ∈ S.execLog r, ∀ y, depEdge (S.core.rs r) x y →
    y ∈ S.execLog r ∨ y ∈ S.execCur r
  /-- (execCursor, fix B8) while the executor executes a component, it is the sort of a closed
  strongly connected set whose executed prefix is in the log, whose rest is ready, and whose head's
  command index is in range -/
  cursor : ∀ r < nR, (S.execCur r = [] → S.execIdx r = 0) ∧
    (S.execCur r ≠ [] →
      ∃ done C : List InstId, sccSort (S.core.rs r) C = done ++ S.execCur r ∧ C.Nodup ∧
        (∀ x ∈ done, x ∈ S.execLog r) ∧ (∀ x ∈ S.execCur r, S.ready r x) ∧
        (∀ x ∈ C, ∀ y, depEdge (S.core.rs r) x y → y ∈ S.execLog r ∨ y ∈ C) ∧
        (∀ x ∈ C, ∀ y ∈ C, x = y ∨
          Relation.TransGen (fun a b => depEdge (S.core.rs r) a b ∧ a ∈ C ∧ b ∈ C) x y) ∧
        ∀ x w, (S.execCur r).head? = some x → (S.core.rs r).inst x = some w →
          S.execIdx r ≤ (w.cmds.getD []).length)
  /-- (execPrefix) each replica's executed writes of a key are a prefix of the key's global
  writes -/
  wPrefix : ∀ r < nR, ∀ k, CSys.writes (S.lexec r k) <+: CSys.writes (S.gexec k)
  /-- (execPrefix) each replica's store is the replay of its executed sequences -/
  storeOk : ∀ r < nR, ∀ k, S.store r k = CSys.lastPut (S.lexec r k)
  /-- (execPrefix) an executed slot is in the global sequence, preceded there by the same writes -/
  inGlobal : ∀ r < nR, ∀ k pre e post, S.lexec r k = pre ++ e :: post →
    ∃ gpre gpost, S.gexec k = gpre ++ e :: gpost ∧ CSys.writes pre = CSys.writes gpre
  /-- (slots) a decided value is a Nop or its instance's batch -/
  slotsVal : ∀ x v, S.committedVal x v → v.cmds = noop ∨ ∃ ps, S.owner x = some ps ∧ v.cmds = ps.map (·.cmd)
  /-- (new) an instance's owner's initial payload is its batch's commands (what `slotsVal`
  rests on: a decided value is a Nop or that payload, M2's A-payload) -/
  ownerInit : ∀ x c s d, OwnInit S.core x c s d → ∃ ps, S.owner x = some ps ∧ c = ps.map (·.cmd)
  /-- (slots) the owners of an instance are client proposals that reached its leader -/
  ownerOps : ∀ x ps, S.owner x = some ps → ∀ p ∈ ps, (x.q, p) ∈ S.ops
  /-- (new) the client commands' ranges do not wrap -/
  opsOk : ∀ i p, (i, p) ∈ S.ops → scanOk p.cmd
  /-- (clientOps) connection ids are distinct -/
  opsNodup : (S.ops.map (·.2.cid)).Nodup
  /-- (clientOps) an op's command is in the global sequences in one slot only -/
  opSlot : ∀ k k' e e' p p', e ∈ S.gexec k → e' ∈ S.gexec k' → S.slotOp e.1 = some p →
    S.slotOp e'.1 = some p' → p.cid = p'.cid → e.1 = e'.1
  /-- (clientOps) once in each sequence -/
  gNodup : ∀ k, ((S.gexec k).map (·.1)).Nodup
  /-- (clientOps) every entry of a global sequence is a decided client command touching its key,
  with its slot's op, in the sequence of every key it touches -/
  gEntry : ∀ k e, e ∈ S.gexec k → CSys.touches e.2 k ∧ e.2.op ≠ opNONE ∧
    (∀ k', CSys.touches e.2 k' → e ∈ S.gexec k') ∧
    (∃ p, S.slotOp e.1 = some p ∧ p.cmd = e.2) ∧
    ∃ v, S.committedVal e.1.1 v ∧ v.cmds[e.1.2]? = some e.2
  /-- (clientOps) the fired ops are those whose slot is in a global sequence, with the output
  against the sequences before it -/
  firedOk : ∀ cid o, S.fired cid = some o ↔
    ∃ e p, e ∈ S.gexec e.2.key ∧ S.slotOp e.1 = some p ∧ p.cid = cid ∧
      o = CSys.outOf (fun k => CSys.before (S.gexec k) e) e.2
  /-- (InvExec.reach) an execution sequence is closed under the decided graph's edges -/
  reach : ∀ r < nR, ∀ a b, a ∈ S.eseq r → S.dEdge a b → b ∈ S.eseq r
  /-- (InvExec.ord) an execution sequence is ordered: what comes later is not reached, unless it
  reaches back and comes later in `(seq, replica, instance)` order -/
  ord : ∀ r < nR, ∀ (l1 l2 : List InstId) (a b : InstId), S.eseq r = l1 ++ l2 → a ∈ l1 →
    b ∈ l2 → Relation.TransGen S.dEdge a b → Relation.TransGen S.dEdge b a ∧ S.sccOrd a b
  /-- (InvExec.gloc) every slot of a global sequence was executed by some replica -/
  gloc : ∀ k e, e ∈ S.gexec k → ∃ r < nR, e ∈ S.lexec r k
  /-- (InvExec.tokSlot) two slots of one client op: one of their instances released it -/
  tokSlot : ∀ (s s' : Slot) (p p' : Proposal WCmd), s ≠ s' → S.slotOp s = some p →
    S.slotOp s' = some p' → p.cid = p'.cid → S.propDead s.1 ∨ S.propDead s'.1
  /-- (InvExec.tokChan) a proposal in a channel: every slot of its op is in a released instance -/
  tokChan : ∀ (i : Nat) (p : Proposal WCmd) (s : Slot) (p' : Proposal WCmd), p ∈ S.proposeChan i →
    S.slotOp s = some p' → p'.cid = p.cid → S.propDead s.1
  /-- (InvExec.chanOnce) the channels hold each op at most once -/
  chanOnce : ∀ (i j n m : Nat) (p p' : Proposal WCmd), (S.proposeChan i)[n]? = some p →
    (S.proposeChan j)[m]? = some p' → p.cid = p'.cid → i = j ∧ n = m
  /-- (InvExec.chanOps) the channels hold client ops, each in the channel of the replica it
  reached -/
  chanOps : ∀ (i : Nat) (p : Proposal WCmd), p ∈ S.proposeChan i → (i, p) ∈ S.ops
  /-- (ExecLo) `ExecedUpTo[q] ≥ -1` -/
  execLo : ∀ r < nR, ∀ q < nR, -1 ≤ S.execedUpTo r q
  /-- (part of `Inv.wf`) every instance up to `ExecedUpTo[q]` is executed -/
  exeUpTo : ∀ r < nR, ∀ q < nR, ∀ n : Nat, (n : Int) ≤ S.execedUpTo r q → (⟨q, n⟩ : InstId) ∈ S.execLog r
  /-- (part of `Inv.wf`) a held batch is its instance's leader's, and the instance's owner -/
  ownerLb : ∀ r x w lb ps, (S.core.rs r).inst x = some w → w.lb = some lb →
    lb.clientProposals = some ps → r = x.q ∧ S.owner x = some ps
  /-- (part of `Inv.wf`) an owned instance is named by its leader (`crtInstance` reached it) -/
  ownerName : ∀ x ps, S.owner x = some ps → (x.i : Int) ≤ (S.core.rs x.q).crtInstance x.q

/-- **The code-level invariant**: the protocol's (M2) and the execution's. -/
def CInv (S : CSys) : Prop := Inv S.core ∧ InvExec S

/-! ## The start -/

theorem committedVal_init (t : Bool) (x : InstId) (v : Val WCmd) :
    ¬ (CSys.init t).committedVal x v := by
  rintro ⟨b, ⟨l, fr, to, h⟩ | ⟨p, h⟩⟩ <;> simp [CSys.init, Sys.init, evAt] at h

theorem invExec_init (t : Bool) : InvExec (CSys.init t) where
  outboxSuffix fr to := ⟨[], by simp [CSys.init, Sys.init]⟩
  logNodup r _ := by simp [CSys.init]
  logCommitted r _ x hx := by simp [CSys.init] at hx
  logClosed r _ x hx := by simp [CSys.init] at hx
  cursor r _ := ⟨fun _ => rfl, fun h => absurd rfl h⟩
  wPrefix r _ k := by simp [CSys.init, CSys.lexec, CSys.slotsOn, CSys.curSlots, CSys.writes]
  storeOk r _ k := by simp [CSys.init, CSys.lexec, CSys.slotsOn, CSys.curSlots, CSys.lastPut]
  inGlobal r _ k pre e post h := by
    simp [CSys.init, CSys.lexec, CSys.slotsOn, CSys.curSlots] at h
  slotsVal x v h := absurd h (committedVal_init t x v)
  ownerInit x c s d h := by obtain ⟨v, h⟩ := h; simp [CSys.init, Sys.init] at h
  ownerOps x ps h := by simp [CSys.init] at h
  opsOk i p h := by simp [CSys.init] at h
  opsNodup := by simp [CSys.init]
  opSlot k _ e _ _ _ he := by simp [CSys.init] at he
  gNodup k := by simp [CSys.init]
  gEntry k e he := by simp [CSys.init] at he
  firedOk cid o := by simp [CSys.init]
  reach r _ a b ha := by simp [CSys.init, CSys.eseq] at ha
  ord r _ l1 l2 a b h ha := by
    simp [CSys.init, CSys.eseq] at h
    rw [h.1] at ha; cases ha
  gloc k e he := by simp [CSys.init] at he
  tokSlot s s' p p' _ h := by simp [CSys.init, CSys.slotOp] at h
  tokChan i p s p' h := by simp [CSys.init] at h
  chanOnce i j n m p p' h := by simp [CSys.init] at h
  chanOps i p h := by simp [CSys.init] at h
  execLo r _ q _ := by simp [CSys.init]
  exeUpTo r _ q _ n h := by simp [CSys.init] at h; omega
  ownerLb r x w lb ps h := by simp [CSys.init, Sys.init, RState.init] at h
  ownerName x ps h := by simp [CSys.init] at h

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
