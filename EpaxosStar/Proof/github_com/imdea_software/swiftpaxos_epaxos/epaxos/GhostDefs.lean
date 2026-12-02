/-
The bodies of the protocol's ghost predicates over the code-level system `CSys` (the part
`EpaxosStar/`'s own; `Interface/EpaxosGhost.lean` defines its `sysAuth`, `repFrag`, ... as these;
notes/epaxos-optimized-quorum-plan.md §12.3 B3, design: h145's `b3-design.md`), their laws, the wire →
model message map `absMsg` and the per-stream relation `netOk`.

* `rep i`: replica `i`'s states so far, a mono-list (`rsAuth`), a quarter in `sysAuth`, three quarters
  in `repFrag` (two fragments exceed the whole: `repFragB_excl`); its last element is `S.core.rs i`;
  every element's `crtInstance` is below the current one (pointwise), so an element read off the list
  (`rsIdx`) is a lower bound (`crtLb`).
* `outbox i to` (`S.outbox i to`, model messages), `cur i` (`(S.execCur i, S.execIdx i)`): ghost
  variables, halves. (No pending broadcast: `CSys` has none, plan §12.9.)
* `pend i` (the name `ProtoNames.pend`, unused otherwise): `(S.execLog i, eutOf S i)`, the executor's log
  and `ExecedUpTo` (EXECUTED is "in `execLog`", plan §12.9), halves (`exFragB`).
* `chan i`: the re-proposal tokens, a ghost map from a fresh key to the proposal; the authority's
  entries, as a list without repeated keys, are a sub-multiset of `S.proposeChan i`.

Every fragment carries `i < nR` (`sysAuth` holds the parts for `i < nR` only).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.GhostLib

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## The wire's messages as the model's -/

/-- A replica or instance number on the wire (an `int32`) as the model's `Nat`. -/
def wNat (w : w32) : Nat := (sint.Z w).toNat

/-- A status on the wire as the model's: EXECUTED (5) is COMMITTED (4) (EXECUTED is not a protocol
status: plan §12.9; every protocol test of a message's status is `≥ COMMITTED`, `= ACCEPTED` or
`isPreAccepted`). -/
def wSt (s : Int) : Nat := if s.toNat = 5 then 4 else s.toNat

/-- The instance a wire record names. -/
def wInst (q i : w32) : InstId := ⟨wNat q, wNat i⟩

/-- **The wire message as the model's** (`none` for the beacons, which are not protocol messages):
the `int32` fields as the model's `Int` (`sint.Z`), replica and instance numbers as `Nat`, statuses by
`wSt`; PreAcceptReply's `committedDeps` dropped (the model has none, plan §10.2); ValidateOK's three
slices read up to the shortest. -/
def absMsg : wmsg.Msg → Option (model.Msg WCmd)
  | .prepare m => some (.prepare (⟨wNat m.leaderId, wInst m.replica m.inst, sint.Z m.ballot⟩ : Prepare))
  | .prepareReply m => some (.prepareReply (⟨wNat m.acceptorId, wInst m.replica m.inst,
      sint.Z m.ballot, sint.Z m.vballot, wSt (sint.Z m.status), m.command, sint.Z m.seq,
      m.deps.map sint.Z, sint.Z m.initSeq, m.initDeps.map sint.Z⟩ : PrepareReply WCmd))
  | .preAccept m => some (.preAccept (⟨wNat m.leaderId, wInst m.replica m.inst, sint.Z m.ballot,
      m.command, sint.Z m.seq, m.deps.map sint.Z⟩ : PreAccept WCmd))
  | .preAcceptReply m => some (.preAcceptReply (⟨wInst m.replica m.inst, sint.Z m.ballot,
      sint.Z m.vballot, sint.Z m.seq, m.deps.map sint.Z, wSt (sint.Z m.status)⟩ : PreAcceptReply))
  | .accept m => some (.accept (⟨wNat m.leaderId, wInst m.replica m.inst, sint.Z m.ballot,
      m.command, sint.Z m.seq, m.deps.map sint.Z⟩ : Accept WCmd))
  | .acceptReply m => some (.acceptReply (⟨wInst m.replica m.inst, sint.Z m.ballot⟩ : AcceptReply))
  | .commit m => some (.commit (⟨wNat m.leaderId, wInst m.replica m.inst, sint.Z m.ballot,
      m.command, sint.Z m.seq, m.deps.map sint.Z⟩ : Accept WCmd))
  | .validate m => some (.validate (⟨wNat m.leaderId, wInst m.replica m.inst, sint.Z m.ballot,
      m.command, sint.Z m.seq, m.deps.map sint.Z⟩ : Accept WCmd))
  | .validateOK m => some (.validateOK (⟨wNat m.acceptorId, wInst m.replica m.inst, sint.Z m.ballot,
      (m.iReplica.zip (m.iInstance.zip m.iStatus)).map
        (fun e => (wNat e.1, wNat e.2.1, wSt (sint.Z e.2.2)))⟩ : ValidateOK))
  | .waiting m => some (.waiting (⟨wInst m.replica m.inst, sint.Z m.k⟩ : Waiting))
  | .beacon _ => none
  | .beaconReply _ => none

/-! ## The streams -/

/-- **The stream `fr → to` of the code-level system against the wire** (`ws`: the protocol messages
`fr` wrote to `to`, the wire layer's list, `sentHalf`): `S.core.net fr to` is `mid ++ S.outbox fr to`,
where `mid` (handed to `SendMsg`, neither delivered nor lost) is tagged entry by entry: `some k`, it is
wire message `k`; `none`, `SendMsg` dropped it (writer `nil`). Every wire position is tagged once or
delivered (`dl`, whose delivery tokens the invariant holds), never both. -/
def netOk (S : CSys) (fr to : Nat) (ws : List wmsg.Msg) (tags : List (Option Nat))
    (dl : List Nat) : Prop :=
  ∃ mid : List (model.Msg WCmd), S.core.net fr to = mid ++ S.outbox fr to ∧
    tags.length = mid.length ∧
    (∀ (j k : Nat), tags[j]? = some (some k) → ∃ (w : wmsg.Msg) (m : model.Msg WCmd), ws[k]? = some w ∧ mid[j]? = some m ∧ absMsg w = some m) ∧
    (tags.filterMap id ++ dl).Nodup ∧
    (∀ k, k < ws.length ↔ (k ∈ tags.filterMap id ∨ k ∈ dl))

theorem netOk_init (thrifty : Bool) (fr to : Nat) : netOk (CSys.init thrifty) fr to [] [] [] :=
  ⟨[], rfl, rfl, by simp, by simp, by simp⟩

/-! ## Pure helpers -/

/-- `crtInstance` of every state in `L` is pointwise below `σ`'s. -/
def crtBelow (L : List RS) (σ : RS) : Prop :=
  ∀ σ0 ∈ L, ∀ q, σ0.crtInstance q ≤ σ.crtInstance q

/-- The fields of replica `j` the authority tracks are the same in `S` and `S'`. -/
def sameAt (S S' : CSys) (j : Nat) : Prop :=
  S'.core.rs j = S.core.rs j ∧ S'.outbox j = S.outbox j ∧ S'.execCur j = S.execCur j ∧
    S'.execIdx j = S.execIdx j ∧ S'.proposeChan j = S.proposeChan j ∧
    S'.execLog j = S.execLog j ∧ S'.execedUpTo j = S.execedUpTo j

/-- Replica `i`'s `ExecedUpTo[q]`, `q < nR` (what the executor's array holds). -/
def eutOf (S : CSys) (i : Nat) : List Int := (List.range nR).map (S.execedUpTo i)

/-- `ExecedUpTo` at the start (every entry `-1`). -/
def eutInit : List Int := (List.range nR).map (fun _ => -1)

theorem range_getElem? {n i : Nat} (h : i < n) : (List.range n)[i]? = some i := by
  simp [h]

theorem range_getElem?_eq {n k j : Nat} (h : (List.range n)[k]? = some j) : j = k ∧ k < n := by
  have hk : k < n := by have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  rw [List.getElem?_range hk] at h
  exact ⟨(Option.some.inj h).symm, hk⟩

theorem crtBelow_snoc {L : List RS} {σ σ' : RS} (hL : crtBelow L σ)
    (hcrt : ∀ q, σ.crtInstance q ≤ σ'.crtInstance q) : crtBelow (L ++ [σ']) σ' := by
  intro σ0 h q
  rcases List.mem_append.mp h with h | h
  · exact Int.le_trans (hL σ0 h q) (hcrt q)
  · simp at h; subst h; exact Int.le_refl _

theorem subperm_map {A B : Type} (f : A → B) {l1 l2 : List A} (h : l1.Subperm l2) :
    (l1.map f).Subperm (l2.map f) := by
  obtain ⟨l, hp, hs⟩ := h
  exact ⟨l.map f, hp.map f, hs.map f⟩

theorem lookup_mem {l : List (Nat × Proposal WCmd)} {k : Nat} {p : Proposal WCmd}
    (h : l.lookup k = some p) : (k, p) ∈ l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨a1, a2⟩ := a
    unfold List.lookup at h
    by_cases hk : k = a1
    · subst hk; simp at h; subst h; simp
    · have : (k == a1) = false := by simp [hk]
      rw [this] at h; exact List.mem_cons_of_mem _ (ih h)

theorem lookup_none_of_not_mem {l : List (Nat × Proposal WCmd)} {k : Nat}
    (h : k ∉ l.map Prod.fst) : l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨a1, a2⟩ := a
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.lookup_cons]
    have : (k == a1) = false := by simp [h.1]
    rw [this]; exact ih h.2

theorem fresh_key (l : List (Nat × Proposal WCmd)) :
    (l.map Prod.fst).foldr max 0 + 1 ∉ l.map Prod.fst := by
  intro h
  have : ∀ (xs : List Nat) (k : Nat), k ∈ xs → k ≤ xs.foldr max 0 := by
    intro xs; induction xs with
    | nil => intro k h; simp at h
    | cons x xs ih =>
      intro k h
      simp only [List.mem_cons] at h
      simp only [List.foldr_cons]
      rcases h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih k h) (Nat.le_max_right _ _)
  have := this _ _ h; omega

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
variable [EpCfg]

/-! ## The bodies -/

/-- The re-proposal tokens' authority of replica `i`: its entries `l` (no repeated key) are a
sub-multiset of `chan`. -/
def chanAuthB (γ : EpNames) (i : Nat) (chan : List (Proposal WCmd)) : IProp GF :=
  iprop(∃ (M : GMap Nat (Proposal WCmd)) (l : List (Nat × Proposal WCmd)),
    ghostMapAuth (γ.proto.chan i) 1 M ∗
    ⌜(∀ k, M.lookup k = l.lookup k) ∧ (l.map Prod.fst).Nodup ∧ (l.map Prod.snd).Subperm chan⌝)

/-- Replica `i`'s part of the authority. -/
def sysAuthRepB (γ : EpNames) (S : CSys) (i : Nat) : IProp GF :=
  iprop((∃ L : List RS, rsAuth (γ.proto.rep i) Qp.quarter L ∗ ⌜L.getLast? = some (S.core.rs i)⌝) ∗
    ([∗list] to ∈ List.range nR, ghostVar (γ.proto.outbox i to) (1 : Qp).half (S.outbox i to)) ∗
    ghostVar (γ.proto.cur i) (1 : Qp).half (S.execCur i, S.execIdx i) ∗
    chanAuthB γ i (S.proposeChan i) ∗
    ghostVar (γ.proto.pend i) (1 : Qp).half (S.execLog i, eutOf S i))

def sysAuthB (γ : EpNames) (S : CSys) : IProp GF :=
  iprop([∗list] i ∈ List.range nR, sysAuthRepB γ S i)

instance sysAuthB_timeless (γ : EpNames) (S : CSys) : Timeless (sysAuthB (GF := GF) γ S) := by
  unfold sysAuthB sysAuthRepB chanAuthB; infer_instance

def repFragB (γ : EpNames) (i : Nat) (σ : RS) : IProp GF :=
  iprop(⌜i < nR⌝ ∗ ∃ L : List RS, rsAuth (γ.proto.rep i) Qp.threeQuarters L ∗
    ⌜L.getLast? = some σ ∧ crtBelow L σ⌝)

def crtLbB (γ : EpNames) (i q : Nat) (n : Int) : IProp GF :=
  iprop(∃ (k : Nat) (σ0 : RS), rsIdx (γ.proto.rep i) k σ0 ∗ ⌜n ≤ σ0.crtInstance q⌝)

def inChanB (γ : EpNames) (i : Nat) (p : Proposal WCmd) : IProp GF :=
  iprop(⌜i < nR⌝ ∗ ∃ k : Nat, ghostMapElem (γ.proto.chan i) k (DFrac.own 1) p)

def outboxFragB (γ : EpNames) (i to : Nat) (ms : List (model.Msg WCmd)) : IProp GF :=
  iprop(⌜i < nR ∧ to < nR⌝ ∗ ghostVar (γ.proto.outbox i to) (1 : Qp).half ms)

def curFragB (γ : EpNames) (i : Nat) (cur : List InstId) (idx : Nat) : IProp GF :=
  iprop(⌜i < nR⌝ ∗ ghostVar (γ.proto.cur i) (1 : Qp).half (cur, idx))

/-- Replica `i`'s executor's log (`S.execLog i`) and `ExecedUpTo` (`eutOf S i`), the half the
replica holds (the name `ProtoNames.pend`, which `CSys` has no other use for). -/
def exFragB (γ : EpNames) (i : Nat) (log : List InstId) (eut : List Int) : IProp GF :=
  iprop(⌜i < nR⌝ ∗ ghostVar (γ.proto.pend i) (1 : Qp).half (log, eut))

instance crtLbB_persistent (γ : EpNames) (i q : Nat) (n : Int) : Persistent (crtLbB (GF := GF) γ i q n) := by
  unfold crtLbB; infer_instance

def repIdleB (γ : EpNames) (i : Nat) : IProp GF :=
  iprop(([∗list] to ∈ List.range nR, outboxFragB γ i to []) ∗ curFragB γ i [] 0)

def outOkB (γ : EpNames) (i : Nat) : Out WCmd → IProp GF
  | .send _ _ => iprop(True)
  | .repropose p => inChanB γ i p
  | .ev _ => iprop(True)

def outsOkB (γ : EpNames) (i : Nat) (outs : List (Out WCmd)) : IProp GF :=
  iprop(([∗list] to ∈ List.range nR, outboxFragB γ i to (outs.filterMap (Out.sendTo to))) ∗
    curFragB γ i [] 0 ∗ [∗list] o ∈ outs, outOkB γ i o)

/-- The stream `fr → to`'s part of the invariant: the protocol layer's half of the wire list, its
relation to the code-level system, and the delivered positions' tokens. -/
def netEntryB (γ : EpNames) (S : CSys) (fr to : Nat) : IProp GF :=
  iprop(∃ (ws : List wmsg.Msg) (tags : List (Option Nat)) (dl : List Nat),
    sentHalf γ fr to ws ∗ ⌜netOk S fr to ws tags dl⌝ ∗ [∗list] k ∈ dl, delivTok γ to fr k)

/-- Nothing for a replica to itself (no self-sends). -/
def netCellB (γ : EpNames) (S : CSys) (fr to : Nat) : IProp GF :=
  if fr = to then iprop(True) else netEntryB γ S fr to

/-- The streams' part of the invariant: per ordered pair of distinct replicas, `netEntryB`. -/
def netInvB (γ : EpNames) (S : CSys) : IProp GF :=
  iprop([∗list] fr ∈ List.range nR, [∗list] to ∈ List.range nR, netCellB γ S fr to)

instance netEntryB_timeless (γ : EpNames) (S : CSys) (fr to : Nat) :
    Timeless (netEntryB (GF := GF) γ S fr to) := by
  unfold netEntryB; infer_instance

instance netCellB_timeless (γ : EpNames) (S : CSys) (fr to : Nat) :
    Timeless (netCellB (GF := GF) γ S fr to) := by
  unfold netCellB; split <;> infer_instance

instance netInvB_timeless (γ : EpNames) (S : CSys) : Timeless (netInvB (GF := GF) γ S) := by
  unfold netInvB; infer_instance

def epInvB (γ : EpNames) : IProp GF :=
  iprop(∃ S : CSys, sysAuthB γ S ∗ ⌜CReachable S⌝ ∗ kvHalf γ S.kv ∗
    (∃ F : GMap Nat KvO, firedAuth γ F ∗ ⌜∀ cid, F.lookup cid = S.fired cid⌝ ∗
      [∗map] cid ↦ o ∈ F, fired γ cid o) ∗
    netInvB γ S ∗
    ([∗list] o ∈ S.ops, connFresh o.2.cid true ∗
      ∃ (c : w64) (inp : KvI), clientConn γ o.2.cid c inp ∗ ⌜o.2.cmd = cmdOf inp⌝))

/-! ## Big separating conjunctions under an update -/

theorem bigSepL_bupd_mono {A : Type} (l : List A) (P Q : A → IProp GF)
    (h : ∀ a ∈ l, P a ⊢ |==> Q a) : ([∗list] a ∈ l, P a) ⊢ |==> [∗list] a ∈ l, Q a := by
  induction l with
  | nil => iintro -; imodintro; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons a l ih =>
    iintro H
    ihave ⟨Ha, Hl⟩ := BigSepL.bigSepL_cons.1 $$ H
    imod (h a (by simp)) $$ Ha with Ha
    imod (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))) $$ Hl with Hl
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe

/-! ## The authority by replica -/

theorem sysAuthRepB_congr (γ : EpNames) {S S' : CSys} {j : Nat} (h : sameAt S S' j) :
    sysAuthRepB (GF := GF) γ S' j = sysAuthRepB γ S j := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold sysAuthRepB eutOf; rw [h1, h2, h3, h4, h5, h6, h7]

theorem sysAuthB_acc (γ : EpNames) (S : CSys) (i : Nat) (hi : i < nR) :
    sysAuthB (GF := GF) γ S ⊢ sysAuthRepB γ S i ∗ ∀ S' : CSys, ⌜∀ j, j ≠ i → sameAt S S' j⌝ -∗
      sysAuthRepB γ S' i -∗ sysAuthB γ S' := by
  unfold sysAuthB
  refine (BigSepL.bigSepL_lookup_acc_impl (range_getElem? hi)).trans (sep_mono_right ?_)
  iintro H %S' %Hs Hi
  ispecialize H $$ %(fun _ j => sysAuthRepB γ S' j)
  iapply H $$ [] Hi
  imodintro
  iintro %k %y %hk %hne Hy
  obtain ⟨rfl, -⟩ := range_getElem?_eq hk
  rw [show (fun (_ : Nat) (j : Nat) => sysAuthRepB γ S' j) y y = sysAuthRepB γ S y from
    sysAuthRepB_congr γ (Hs y hne)]
  iexact Hy

/-! ## Replica states -/

theorem rep_agree (γ : EpNames) (S : CSys) (i : Nat) (σ : RS) :
    sysAuthRepB (GF := GF) γ S i -∗ repFragB γ i σ -∗ ⌜S.core.rs i = σ⌝ := by
  unfold sysAuthRepB repFragB
  iintro ⟨⟨%L, HL, %hL⟩, -⟩ ⟨%hi, %L', HL', %hL', -⟩
  ihave %h := rsAuth_agree _ _ _ _ _ $$ HL HL'
  ipureintro
  obtain ⟨_, rfl⟩ := h
  rw [hL] at hL'; exact Option.some.inj hL'

theorem repFragB_excl (γ : EpNames) (i : Nat) (σ σ' : RS) :
    repFragB (GF := GF) γ i σ -∗ repFragB γ i σ' -∗ False := by
  unfold repFragB
  iintro ⟨%hi, %L, HL, -⟩ ⟨-, %L', HL', -⟩
  ihave %h := rsAuth_agree _ _ _ _ _ $$ HL HL'
  exfalso
  have h1 := h.1
  simp only [Qp.threeQuarters] at h1
  have : ((⟨3 / 4, by grind⟩ : Qp) + ⟨3 / 4, by grind⟩).val ≤ (1 : Qp).val := h1
  simp at this
  have h2 : (3 / 4 + 3 / 4 : Rat) ≤ 1 := this
  exact absurd h2 (by grind)

/-- The state part moves: quarter and three quarters make the whole list, which grows by the
new state. -/
theorem rep_update (γ : EpNames) (i : Nat) (L : List RS) (σ σ' : RS)
    (hi : i < nR) (hL : crtBelow L σ)
    (hcrt : ∀ q, σ.crtInstance q ≤ σ'.crtInstance q) :
    rsAuth (GF := GF) (γ.proto.rep i) Qp.quarter L -∗ rsAuth (γ.proto.rep i) Qp.threeQuarters L ==∗
      (∃ L' : List RS, rsAuth (γ.proto.rep i) Qp.quarter L' ∗ ⌜L'.getLast? = some σ'⌝) ∗
      repFragB γ i σ' := by
  iintro H1 H2
  ihave H := (rsAuth_op _ Qp.quarter Qp.threeQuarters L).2 $$ [H1 H2]
  · iframe
  have e : Qp.quarter + Qp.threeQuarters = 1 := by
    apply Subtype.ext; show (1 / 4 + 3 / 4 : Rat) = 1; grind
  rw [e]
  imod rsAuth_update_app _ L [σ'] $$ H with H
  rw [← e]
  ihave ⟨H1, H2⟩ := (rsAuth_op _ Qp.quarter Qp.threeQuarters _).1 $$ H
  imodintro
  isplitl [H1]
  · iexists L ++ [σ']; iframe H1; ipureintro; simp
  · unfold repFragB
    isplitr; · ipureintro; exact hi
    iexists L ++ [σ']; iframe H2
    ipureintro
    exact ⟨by simp, crtBelow_snoc hL hcrt⟩

/-! ## The ghost variables -/

theorem gvar_agree {A : Type} [Pos.Countable A] (γ : GName) (a b : A) :
    ghostVar (GF := GF) γ (1 : Qp).half a -∗ ghostVar γ (1 : Qp).half b -∗ ⌜a = b⌝ := by
  iintro H1 H2
  iapply ghostVar_agree $$ H1 H2

theorem gvar_update {A : Type} [Pos.Countable A] (γ : GName) (a b c : A) :
    ghostVar (GF := GF) γ (1 : Qp).half a -∗ ghostVar γ (1 : Qp).half b ==∗
      ghostVar γ (1 : Qp).half c ∗ ghostVar γ (1 : Qp).half c := by
  iintro H1 H2
  iapply ghostVar_update_halves $$ H1 H2

/-! ## Re-proposal tokens -/

/-- A held token, without its replica bound. -/
abbrev chanTok (γ : EpNames) (i : Nat) (p : Proposal WCmd) : IProp GF :=
  iprop(∃ k : Nat, ghostMapElem (γ.proto.chan i) k (DFrac.own 1) p)

theorem chan_mint1 (γ : EpNames) (i : Nat) (chan : List (Proposal WCmd)) (p : Proposal WCmd) :
    chanAuthB (GF := GF) γ i chan ==∗ chanAuthB γ i (chan ++ [p]) ∗ chanTok γ i p := by
  unfold chanAuthB
  iintro ⟨%M, %l, HM, %hM⟩
  obtain ⟨hlk, hnd, hsub⟩ := hM
  have hk := fresh_key l
  imod ghost_map_insert ((l.map Prod.fst).foldr max 0 + 1) p
    (by rw [hlk]; exact lookup_none_of_not_mem hk) $$ HM with ⟨HM, Hk⟩
  imodintro
  isplitl [HM]
  · iexists _, ((l.map Prod.fst).foldr max 0 + 1, p) :: l
    iframe HM
    ipureintro
    refine ⟨?_, ?_, ?_⟩
    · intro k
      rw [GMap.lookup_insert_eq_iff, List.lookup_cons]
      by_cases e : (l.map Prod.fst).foldr max 0 + 1 = k
      · subst e; simp
      · rw [if_neg e]
        have : (k == (l.map Prod.fst).foldr max 0 + 1) = false := by
          simp; exact Ne.symm e
        rw [this]; exact hlk k
    · simp only [List.map_cons]; exact List.nodup_cons.mpr ⟨hk, hnd⟩
    · simp only [List.map_cons]
      exact ((List.subperm_cons p).mpr hsub).trans (List.perm_append_singleton p chan).symm.subperm
  · iexists _; iexact Hk

theorem chan_mint (γ : EpNames) (i : Nat) (ps : List (Proposal WCmd)) :
    ∀ chan : List (Proposal WCmd), chanAuthB (GF := GF) γ i chan ==∗
      chanAuthB γ i (chan ++ ps) ∗ [∗list] p ∈ ps, chanTok γ i p := by
  induction ps with
  | nil => intro chan; iintro H; imodintro; rw [List.append_nil]; iframe; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons p ps ih =>
    intro chan
    iintro H
    imod chan_mint1 γ i chan p $$ H with ⟨H, Hp⟩
    imod ih (chan ++ [p]) $$ H with ⟨H, Hps⟩
    imodintro
    rw [List.append_assoc, List.singleton_append]
    iframe H
    iapply BigSepL.bigSepL_cons.2
    iframe

/-- Held tokens, with their keys (distinct). -/
theorem chanToks_keys (γ : EpNames) (i : Nat) (ps : List (Proposal WCmd)) :
    ([∗list] p ∈ ps, chanTok (GF := GF) γ i p) ⊢ ∃ kps : List (Nat × Proposal WCmd),
      ⌜kps.map Prod.snd = ps ∧ (kps.map Prod.fst).Nodup⌝ ∗
      [∗list] kp ∈ kps, ghostMapElem (γ.proto.chan i) kp.1 (DFrac.own 1) kp.2 := by
  induction ps with
  | nil => iintro -; iexists []; isplitr; · ipureintro; simp
           iapply BigSepL.bigSepL_nil.2; iempintro
  | cons p ps ih =>
    iintro H
    ihave ⟨⟨%k, Hk⟩, Hps⟩ := BigSepL.bigSepL_cons.1 $$ H
    ihave ⟨%kps, %hkps, Hkps⟩ := ih $$ Hps
    ihave %hnot : ⌜k ∉ kps.map Prod.fst⌝ $$ [Hk Hkps]
    · iintro %hmem
      obtain ⟨kp, hkp, hkpk⟩ := List.mem_map.mp hmem
      ihave ⟨Hkp, -⟩ := BigSepL.bigSepL_mem_acc hkp $$ Hkps
      ihave %hne := ghostMapElem_ne _ _ _ _ _ _ $$ Hk Hkp
      exact absurd hkpk.symm hne
    iexists (k, p) :: kps
    isplitr
    · ipureintro
      exact ⟨by simp [hkps.1], List.nodup_cons.mpr ⟨hnot, hkps.2⟩⟩
    iapply BigSepL.bigSepL_cons.2
    iframe

theorem chan_lookups (γ : EpNames) (i : Nat) (M : GMap Nat (Proposal WCmd))
    (kps : List (Nat × Proposal WCmd)) :
    ghostMapAuth (γ.proto.chan i) 1 M -∗
      ([∗list] kp ∈ kps, ghostMapElem (γ.proto.chan i) kp.1 (DFrac.own 1) kp.2) -∗
      ⌜∀ kp ∈ kps, M.lookup kp.1 = some kp.2⌝ := by
  induction kps with
  | nil => iintro - -; ipureintro; simp
  | cons kp kps ih =>
    iintro HM H
    ihave ⟨H1, Hs⟩ := BigSepL.bigSepL_cons.1 $$ H
    ihave %h1 := ghost_map_lookup $$ HM H1
    ihave %hs := ih $$ HM Hs
    ipureintro
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact hs x hx

theorem chan_sub (γ : EpNames) (i : Nat) (chan ps : List (Proposal WCmd)) :
    chanAuthB (GF := GF) γ i chan -∗ ([∗list] p ∈ ps, chanTok γ i p) -∗ ⌜ps.Subperm chan⌝ := by
  unfold chanAuthB
  iintro ⟨%M, %l, HM, %hM⟩ H
  ihave ⟨%kps, %hkps, Hkps⟩ := chanToks_keys γ i ps $$ H
  obtain ⟨hlk, hnd, hsub⟩ := hM
  ihave %hl := chan_lookups γ i M kps $$ HM Hkps
  ipureintro
  have hin : ∀ kp ∈ kps, kp ∈ l := fun kp hkp => by
    have := hl kp hkp; rw [hlk] at this; exact lookup_mem this
  have hndk : kps.Nodup := List.Pairwise.of_map Prod.fst (fun a b h e => h (e ▸ rfl)) hkps.2
  have : kps.Subperm l := List.subperm_of_subset hndk hin
  rw [← hkps.1]
  exact (subperm_map Prod.snd this).trans hsub

/-- The channel authority survives a channel that only grows (as a multiset). -/
theorem chanAuthB_mono (γ : EpNames) (i : Nat) (chan chan' : List (Proposal WCmd))
    (h : chan.Subperm chan') : chanAuthB (GF := GF) γ i chan ⊢ chanAuthB γ i chan' := by
  unfold chanAuthB
  iintro ⟨%M, %l, HM, %hM⟩
  iexists M, l
  iframe HM
  ipureintro
  exact ⟨hM.1, hM.2.1, hM.2.2.trans h⟩

end ghost

end Perennial.github_com.imdea_software.swiftpaxos_epaxos
