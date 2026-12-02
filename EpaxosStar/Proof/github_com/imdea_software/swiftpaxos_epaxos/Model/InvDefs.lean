/-
The invariant of the EPaxos* model, stated (M1 of notes/epaxos-optimized-quorum-plan.md; §10 maps
each conjunct to the paper's App. D, arXiv 2511.02743, Fig. 9, Props. 17-18, Lemmas 9, 12). M2
proves that every reachable system satisfies it (`Inv`); M1 proves only that the initial one does
(`Init.lean`) and replays the M0 Go scenarios (`Replay.lean`).

The paper's phrases are read on the model's ghost history: "a process sends Accept(b, id, c, D)"
is `acceptIssued` (an Accept message sent, or a replica's own acceptance, which the paper's
coordinator does by sending to itself); "Commit" `commitIssued` likewise; "p pre-accepts" and
"p validates" are p's `preAccepted`/`validated` events; "Commit(0, id, c, D) at line 23" is the
`fastCommit` event; RecoverOK messages are `recReply` (sent, or the recovering replica's own).
"id ∈ D" is `inDeps D id` (vector deps, departure 1), `c ⋈ c'` is `conflictBatch c c'`
(`state.Conflict`, the relation Visibility is stated for; the conflicts map's relation T, l. 16,
contains it), and Nop is the value `nopVal`, excluded from Visibility (departure 4).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Sys

@[expose] public section

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-! ## Vocabulary -/

/-- An instance's value. -/
def valOf (r : InstRec C) : Val C := ⟨r.cmds.getD [], r.seq, r.deps⟩

/-- `p` logged event `e`. -/
def evAt (S : Sys C) (p : Nat) (e : Ev C) : Prop := (p, e) ∈ S.evs

/-- Message `m` was sent (by anyone, to anyone). -/
def sentMsg (S : Sys C) (m : Msg C) : Prop := ∃ fr to, (fr, to, m) ∈ S.sent

/-- Accept(`b`, `x`, `v`) was sent, or a replica accepted `v` for `x` at `b`. -/
def acceptIssued (S : Sys C) (x : InstId) (b : Int) (v : Val C) : Prop :=
  (∃ l, sentMsg S (.accept ⟨l, x, b, v.cmds, v.seq, v.deps⟩)) ∨ ∃ p, evAt S p (.accepted x b v)

/-- Commit(`b`, `x`, `v`) was sent, or a replica committed `v` for `x` at `b`. -/
def commitIssued (S : Sys C) (x : InstId) (b : Int) (v : Val C) : Prop :=
  (∃ l, sentMsg S (.commit ⟨l, x, b, v.cmds, v.seq, v.deps⟩)) ∨ ∃ p, evAt S p (.committed x b v)

/-- `p` pre-accepted `x` with payload `c`, initial attributes `(s, d)`, reported value `v`. -/
def preAcc (S : Sys C) (p : Nat) (x : InstId) (c : List C) (s : Int) (d : List Int) (v : Val C) :
    Prop := ∃ b, evAt S p (.preAccepted x b c s d v)

/-- `p` validated `x` with payload `c` and attributes `(s, d)`. -/
def validatedBy (S : Sys C) (p : Nat) (x : InstId) (c : List C) (s : Int) (d : List Int) : Prop :=
  ∃ b inv, evAt S p (.validated x b c s d inv)

/-- `x`'s initial payload and attributes are `(c, s, d)`: some replica pre-accepted it so. -/
def initOf (S : Sys C) (x : InstId) (c : List C) (s : Int) (d : List Int) : Prop :=
  ∃ p v, preAcc S p x c s d v

/-- A RecoverOK: sent, or the recovering replica's own. -/
def recReply (S : Sys C) (m : PrepareReply C) : Prop :=
  sentMsg S (.prepareReply m) ∨ ∃ p, evAt S p (.selfReply m)

/-- The fast path committed `v` for `x` (Commit(0, id, c, D) at l. 23). -/
def fastCommitted (S : Sys C) (x : InstId) (v : Val C) : Prop := evAt S x.q (.fastCommit x v)

/-- The pointwise union (max) of dependency vectors (the slow path's `mergeAttributes`). -/
def unionDeps (ds : List (List Int)) : List Int :=
  (List.range nR).map (fun q => ds.foldl (fun m d => max m (d.getD q (-1))) (-1))

/-- `slowChosen x b v`: a quorum (`n - f` distinct replicas) accepted `v` for `x` at `b`
(Inv. 9's hypothesis). -/
def slowChosen (S : Sys C) (x : InstId) (b : Int) (v : Val C) : Prop :=
  ∃ Q : List Nat, Q.Nodup ∧ slowQuorum ≤ Q.length ∧ ∀ p ∈ Q, evAt S p (.accepted x b v)

/-- Line 57's inputs: the quorum's maximal `abal`, whether some reply there is accepted or
committed (l. 53-55), and R (l. 57: pre-accepted with the initial attributes). -/
def bmaxOf (Q : List (PrepareReply C)) : Int := Q.foldl (fun b e => max b (abal e.vballot)) 0
def decidedAtMax (Q : List (PrepareReply C)) : Bool :=
  (Q.filter (fun e => abal e.vballot = bmaxOf Q)).any
    (fun e => decide (e.status ≥ stCOMMITTED) || e.status == stACCEPTED)
def rset (Q : List (PrepareReply C)) : List (PrepareReply C) :=
  Q.filter (fun e => isPreAccepted e.status && e.seq == e.initSeq && sameDeps e.deps e.initDeps)

/-- Line 57 is reached for `x` with the recovery quorum `Q`: no decided reply at the maximal
ballot (l. 53-55), the initial coordinator not in `Q` (l. 56). -/
def reaches57 (Q : List (PrepareReply C)) (x : InstId) : Prop :=
  decidedAtMax Q = false ∧ x.q ∉ Q.map (·.acceptorId)

/-- A recovery quorum for `x`: `n - f` RecoverOKs at one ballot `b` from distinct acceptors. -/
def recQuorum (S : Sys C) (Q : List (PrepareReply C)) (x : InstId) (b : Int) : Prop :=
  Q.length = slowQuorum ∧ (Q.map (·.acceptorId)).Nodup ∧
    ∀ m ∈ Q, recReply S m ∧ m.x = x ∧ m.ballot = b

/-- The pre-accepts of `x` by the replicas of `Q`, with reported values whose deps' union is `d`
(Props. 17-18, case 1: "a quorum sent PreAcceptOK(id, D_q) with ∪ D_q = D"). -/
def unionOfQuorum (S : Sys C) (x : InstId) (v : Val C) : Prop :=
  ∃ (Q : List (Nat × Val C)), (Q.map (·.1)).Nodup ∧ slowQuorum ≤ Q.length ∧
    (∀ pv ∈ Q, ∃ s d, preAcc S pv.1 x v.cmds s d pv.2) ∧
    unionDeps (Q.map (·.2.deps)) = v.deps

/-! ## The invariant, by the paper's numbering -/

/-- **Inv. 1 (Agreement)**: every commit of `x`, wherever, has one value. -/
def agreement (S : Sys C) : Prop :=
  ∀ x b b' v v', commitIssued S x b v → commitIssued S x b' v' → v = v'

/-- **Inv. 2 (Visibility)**: two distinct committed non-Nop instances with conflicting payloads:
one is in the other's deps. -/
def visibility (S : Sys C) : Prop :=
  ∀ x x' b b' v v', x ≠ x' → commitIssued S x b v → commitIssued S x' b' v' →
    isNop v.cmds = false → isNop v'.cmds = false → conflictBatch v.cmds v'.cmds = true →
    inDeps v.deps x' = true ∨ inDeps v'.deps x = true

/-- **Inv. 3**: each replica pre-accepts each instance at most once. -/
def preAcceptOnce (S : Sys C) : Prop :=
  ∀ p x, (S.evs.filter (fun pe => decide (pe.1 = p) && match pe.2 with
    | .preAccepted y .. => decide (y = x) | _ => false)).length ≤ 1

/-- **Inv. 4**: a replica that accepted or committed an instance keeps it accepted or committed
(review watch item 5: `startPhase1` never overwrites such an instance). -/
def stableDecided (S : Sys C) : Prop :=
  ∀ p x b v, (evAt S p (.accepted x b v) ∨ evAt S p (.committed x b v)) →
    ∃ r, (S.rs p).inst x = some r ∧ stACCEPTED ≤ r.status

/-- **Inv. 5**: `abal > 0` only at an accepted or committed instance. -/
def abalDecided (S : Sys C) : Prop :=
  ∀ p x r, (S.rs p).inst x = some r → abal r.vbal > 0 → stACCEPTED ≤ r.status

/-- **Inv. 6**: after pre-accepting or validating `x` with payload `c`, a replica holds `c`, or a
Nop when no longer pre-accepted. -/
def keepsPayload (S : Sys C) : Prop :=
  ∀ p x c s d, ((∃ v, preAcc S p x c s d v) ∨ validatedBy S p x c s d) →
    ∃ r, (S.rs p).inst x = some r ∧
      (r.cmds = some c ∨ (r.cmds = some noop ∧ isPreAccepted r.status = false))

/-- Inv. 6's premise across replicas (App. D's remark for Lemma 11; review watch item 3): every
pre-accept and validation of `x` carries one payload and one initial attribute pair. -/
def initUnique (S : Sys C) : Prop :=
  ∀ p p' x c c' s s' d d', ((∃ v, preAcc S p x c s d v) ∨ validatedBy S p x c s d) →
    ((∃ v, preAcc S p' x c' s' d' v) ∨ validatedBy S p' x c' s' d') → c = c' ∧ s = s' ∧ d = d'

/-- Inv. 6 in the code (review watch item 3): the conflicts map (monotone) covers every payload the
replica pre-accepted or validated, which stands for "Nop ⋈ every command" (departure 4). -/
def regCovers (S : Sys C) : Prop :=
  ∀ p x c s d, ((∃ v, preAcc S p x c s d v) ∨ validatedBy S p x c s d) →
    ∀ cmd ∈ c, ∃ s', (⟨x, cmd, s'⟩ : Reg C) ∈ (S.rs p).regs

/-- **Inv. 7**: after the fast path committed `(c, D)` for `x`, every recovery quorum that reaches
line 57 meets its condition, and only for `D`. -/
def fastSeen (S : Sys C) : Prop :=
  ∀ x v Q b, fastCommitted S x v → recQuorum S Q x b → reaches57 Q x →
    Q.length - eR ≤ (rset Q).length ∧
      ∀ m ∈ rset Q, m.command = v.cmds ∧ m.seq = v.seq ∧ m.deps = v.deps

/-- **Inv. 8**: a replica's pre-accepts of two instances with conflicting payloads: one is in the
other's reported deps. -/
def preAcceptsCover (S : Sys C) : Prop :=
  ∀ p x x' c c' s s' d d' v v', x ≠ x' → preAcc S p x c s d v → preAcc S p x' c' s' d' v' →
    conflictBatch c c' = true → inDeps v.deps x' = true ∨ inDeps v'.deps x = true

/-- **Inv. 9a/9b**: a value slow-chosen at `b` is the value of every Accept and Commit at a ballot
`≥ b`. -/
def chosenSafe (S : Sys C) : Prop :=
  ∀ x b v, slowChosen S x b v →
    (∀ b' v', b ≤ b' → acceptIssued S x b' v' → v' = v) ∧
    (∀ b' v', b ≤ b' → commitIssued S x b' v' → v' = v)

/-- **Inv. 10a/10b**: after the fast path committed `v`, every Accept and Commit of `x` is `v`. -/
def fastSafe (S : Sys C) : Prop :=
  ∀ x v, fastCommitted S x v →
    (∀ b v', acceptIssued S x b v' → v' = v) ∧ (∀ b v', commitIssued S x b v' → v' = v)

/-- **Props. 17-18**: an accepted or committed non-Nop value is the union of a quorum's pre-accepts
(the slow path, l. 25, or the fast one, l. 23), or a recovery's Accept from the Validate phase
(l. 64, 73). -/
def decidedOrigin (S : Sys C) : Prop :=
  ∀ x b v, (acceptIssued S x b v ∨ commitIssued S x b v) → isNop v.cmds = false →
    unionOfQuorum S x v ∨ ∃ p b', evAt S p (.recAccept x b' v)

/-- **Lemma 9 in the code** (the scan, l. 86): when a replica validates `x` with `D`, it reports
every instance `y` it pre-accepted or validated earlier with a conflicting payload, `y ∉ D`,
`x ∉ initDeps(y)`, unless it has `y` committed as a Nop or with `x` in its deps. Stated on the
history's order (`i < j`: the earlier event). -/
def validateFinds (S : Sys C) : Prop :=
  ∀ p x y b c s D inv c' s' D' (i j : Nat), x ≠ y → i < j →
    (S.evs[j]? = some (p, .validated x b c s D inv)) →
    ((∃ b' v', S.evs[i]? = some (p, .preAccepted y b' c' s' D' v')) ∨
      ∃ b' inv', S.evs[i]? = some (p, .validated y b' c' s' D' inv')) →
    conflictBatch c c' = true → inDeps D y = false → inDeps D' x = false →
    (∃ st, (y.q, y.i, st) ∈ inv) ∨
      ∃ b'' v, evAt S p (.committed y b'' v) ∧ (isNop v.cmds = true ∨ inDeps v.deps x = true)

/-- **Lemma 12**: a Waiting(`x'`, `k'`) with `k' > n - f - e` excludes the fast path of an
instance `x` whose payload conflicts with `x'`'s, neither in the other's initial deps. -/
def waitingExcludesFast (S : Sys C) : Prop :=
  ∀ x x' c c' s s' d d' k p, x ≠ x' → initOf S x c s d → initOf S x' c' s' d' →
    conflictBatch c c' = true → inDeps d x' = false → inDeps d' x = false →
    evAt S p (.waitingSent x' k) → k > (slowQuorum : Int) - eR →
    ∀ v, ¬ fastCommitted S x v

/-! ## The code's bookkeeping (review watch items 1, 2, 5, 6) -/

/-- Every AcceptOK(`x`, `b`) comes from a replica that accepted at `b`, or that committed the value
every Accept at `b` carries (watch item 2: a committed replica answers without accepting) -/
def ackSound (S : Sys C) : Prop :=
  ∀ fr to x b, (fr, to, Msg.acceptReply ⟨x, b⟩) ∈ S.sent →
    (∃ v, evAt S fr (.accepted x b v)) ∨
      ∃ b' v, evAt S fr (.committed x b' v) ∧ ∀ v', acceptIssued S x b v' → v' = v

/-- a replica's decided instance is recorded in the history at its `vbal` -/
def stateRecorded (S : Sys C) : Prop :=
  ∀ p x r, (S.rs p).inst x = some r →
    (r.status = stACCEPTED → acceptIssued S x r.vbal (valOf r)) ∧
    (stCOMMITTED ≤ r.status → commitIssued S x r.vbal (valOf r))

/-- the owner's fresh instances (watch item 5): nothing past `crtInstance[id]` in its own row -/
def ownRowFresh (S : Sys C) : Prop :=
  ∀ p (i : Nat), p < nR → (i : Int) > (S.rs p).crtInstance p → (S.rs p).inst ⟨p, i⟩ = none

/-- ballots (watch item 6): an initial ballot is the instance's row, a recovery ballot `b ≥ n`
is owned by `b mod n`, and a replica's promise never exceeds its maximal ballot seen -/
def ballotsOwned (S : Sys C) : Prop :=
  ∀ p x b v, evAt S p (.accepted x b v) → b = x.q ∨ ((nR : Int) ≤ b ∧ b < maxBallot + 1)

/-- **The invariant** (M2 proves `∀ S, Reachable S → Inv S`). -/
structure Inv (S : Sys C) : Prop where
  agreement : agreement S
  visibility : visibility S
  preAcceptOnce : preAcceptOnce S
  stableDecided : stableDecided S
  abalDecided : abalDecided S
  keepsPayload : keepsPayload S
  initUnique : initUnique S
  regCovers : regCovers S
  fastSeen : fastSeen S
  preAcceptsCover : preAcceptsCover S
  chosenSafe : chosenSafe S
  fastSafe : fastSafe S
  decidedOrigin : decidedOrigin S
  validateFinds : validateFinds S
  waitingExcludesFast : waitingExcludesFast S
  ackSound : ackSound S
  stateRecorded : stateRecorded S
  ownRowFresh : ownRowFresh S
  ballotsOwned : ballotsOwned S

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
