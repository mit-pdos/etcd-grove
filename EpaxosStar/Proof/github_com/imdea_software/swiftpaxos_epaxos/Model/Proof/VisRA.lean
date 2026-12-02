/-
**RA** (a recovery's Validate-phase Accept stands on a validating quorum), for `visibility`
(Inv. 2; /shared/tmp/zeldovich-proving-3/i76/h135/design.md). A `recAccept x b v` event of `l`
(l. 64 or l. 73) has: a duplicate-free list `V` of at least `n - f` replicas, each of which validated
`x` at `b` reporting some `inv`, every instance of which `l` had committed (logged) with a Nop or
with `x` in its deps (l. 72's resolution; at l. 64 every `inv` is empty); and `l` validated `x` at `b`
with `v`'s payload and attributes.

Proved in LbQ2.lean's shape: `A` is the final system's events, per replica a state predicate `VSt A l`
(every record's bookkeeping is `VLb`, and every record at COMMITTED or above has its commit logged,
Recorded's `SRrec` commit part, needed at the intermediate states `endWait` runs in), per block
`VB A l (σ, os)` (given the block's events in `A`, the state is `VSt` and every `recAccept` among the
outputs has `RAF`). `VLb`: (u) every counted acceptor validated `x` at the ballot with an `inv` whose
keys are among `lb.inv`'s (`addInvalidating` keeps keys); (f) a flagged bookkeeping has
`qSize ≥ n - f`, distinct `validateOKs`, a recovery ballot (`≠ x.q`, which shuts out
`hPreAcceptReply`), and `l`'s own validation of its value; (w) a waiting one counted `qSize`.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.VisVP
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.LbQ2

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace VisRA

open LbQ2 (EO EO.left EO.right modLb_eq modLb_modLb head?_cons dam_false not_inQuorum)

/-! ## Keys of the invalidating lists -/

def HasKey (L : List (Nat × Nat × Nat)) (k : Nat × Nat × Nat) : Prop :=
  ∃ k' ∈ L, k'.1 = k.1 ∧ k'.2.1 = k.2.1

def KSub (inv L : List (Nat × Nat × Nat)) : Prop := ∀ k ∈ inv, HasKey L k

theorem addInv_old {inv : List (Nat × Nat × Nat)} {k k0 : Nat × Nat × Nat} (h : HasKey inv k0) :
    HasKey (addInvalidating inv k) k0 := by
  obtain ⟨k', hk', h1, h2⟩ := h
  unfold addInvalidating
  split
  · refine ⟨_, List.mem_map.mpr ⟨k', hk', rfl⟩, ?_⟩
    split
    · rename_i hc
      obtain ⟨a, b, -⟩ := hc
      exact ⟨by rw [← a]; exact h1, by rw [← b]; exact h2⟩
    · exact ⟨h1, h2⟩
  · exact ⟨k', List.mem_append_left _ hk', h1, h2⟩

theorem addInv_new (inv : List (Nat × Nat × Nat)) (k : Nat × Nat × Nat) :
    HasKey (addInvalidating inv k) k := by
  unfold addInvalidating
  split
  · rename_i hany
    obtain ⟨k0, hk0, hkey⟩ := List.any_eq_true.mp hany
    simp only [decide_eq_true_eq] at hkey
    refine ⟨_, List.mem_map.mpr ⟨k0, hk0, rfl⟩, ?_⟩
    split
    · exact ⟨rfl, rfl⟩
    · exact hkey
  · exact ⟨k, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩

theorem foldl_old (ms : List (Nat × Nat × Nat)) {inv : List (Nat × Nat × Nat)}
    {k0 : Nat × Nat × Nat} (h : HasKey inv k0) : HasKey (ms.foldl addInvalidating inv) k0 := by
  induction ms generalizing inv with
  | nil => exact h
  | cons a ms ih => exact ih (addInv_old h)

theorem foldl_new (ms inv : List (Nat × Nat × Nat)) {k : Nat × Nat × Nat} (hk : k ∈ ms) :
    HasKey (ms.foldl addInvalidating inv) k := by
  induction ms generalizing inv with
  | nil => cases hk
  | cons a ms ih =>
    rcases List.mem_cons.mp hk with rfl | hk
    · exact foldl_old ms (addInv_new inv k)
    · exact ih _ hk

/-! ## The predicates -/

variable {A : Nat → Ev C → Prop} {l : Nat}

/-- The bookkeeping invariant (see the header). -/
def VLb (A : Nat → Ev C → Prop) (l : Nat) (x : InstId) (lb : LbRec C) : Prop :=
  (∀ p ∈ lb.validateOKs, ∃ c s d inv, A p (.validated x lb.lastTriedBallot c s d inv) ∧
    KSub inv lb.inv) ∧
  (lb.validating = true ∨ lb.waiting = true → slowQuorum ≤ lb.qSize ∧ lb.validateOKs.Nodup ∧
    lb.lastTriedBallot ≠ (x.q : Int) ∧
    ∃ inv, A l (.validated x lb.lastTriedBallot (lb.cmds.getD []) lb.seq lb.deps inv)) ∧
  (lb.waiting = true → lb.qSize ≤ lb.validateOKs.length)

/-- A record: its bookkeeping is `VLb`, and its commit is logged. -/
def VRec (A : Nat → Ev C → Prop) (l : Nat) (x : InstId) (r : InstRec C) : Prop :=
  (∀ lb, r.lb = some lb → VLb A l x lb) ∧
  (stCOMMITTED ≤ r.status → A l (.committed x r.vbal (valOf r)))

def VSt (A : Nat → Ev C → Prop) (l : Nat) (σ : RState C) : Prop :=
  ∀ x r, σ.inst x = some r → VRec A l x r

/-- An instance of an `inv`, resolved at `l`: committed (logged) with a Nop or with `x` in its deps. -/
def Res (A : Nat → Ev C → Prop) (l : Nat) (x : InstId) (k : Nat × Nat × Nat) : Prop :=
  ∃ b w, A l (.committed ⟨k.1, k.2.1⟩ b w) ∧ (isNop w.cmds = true ∨ inDeps w.deps x = true)

/-- What a `recAccept x b v` of `l` stands on. -/
def RAF (A : Nat → Ev C → Prop) (l : Nat) (x : InstId) (b : Int) (v : Val C) : Prop :=
  ∃ V : List Nat, V.Nodup ∧ slowQuorum ≤ V.length ∧
    (∃ inv, A l (.validated x b v.cmds v.seq v.deps inv)) ∧
    ∀ p ∈ V, ∃ c s d inv, A p (.validated x b c s d inv) ∧ ∀ k ∈ inv, Res A l x k

def RAO (A : Nat → Ev C → Prop) (l : Nat) (os : List (Out C)) : Prop :=
  ∀ x b v, Out.ev (.recAccept x b v) ∈ os → RAF A l x b v

/-- A block: given its events in `A l`, its state is `VSt` and its `recAccept`s are backed. -/
def VB (A : Nat → Ev C → Prop) (l : Nat) (p : RState C × List (Out C)) : Prop :=
  EO (A l) p.2 → VSt A l p.1 ∧ RAO A l p.2

/-! ## Output lemmas -/

theorem RAO.nil : RAO A l ([] : List (Out C)) := fun _ _ _ h => (nomatch h)
theorem RAO.append {o1 o2 : List (Out C)} (h1 : RAO A l o1) (h2 : RAO A l o2) :
    RAO A l (o1 ++ o2) :=
  fun x b v h => (List.mem_append.mp h).elim (h1 x b v) (h2 x b v)
theorem rao_sendAll (to : List Nat) (m : Msg C) : RAO A l (sendAll to m) := by
  intro x b v h; obtain ⟨q, _, hq⟩ := mem_sendAll.mp h; cases hq
theorem rao_rep (ps : List (Proposal C)) : RAO A l (ps.map Out.repropose) := by
  intro x b v h; simp at h
theorem rao_ev {e : Ev C} (he : ∀ x b v, e ≠ .recAccept x b v) : RAO A l [Out.ev e] := by
  intro x b v h
  simp only [List.mem_singleton, Out.ev.injEq] at h
  exact absurd h.symm (he x b v)
theorem rao_sends {α : Type} (L : List α) (f : α → Nat) (g : α → Msg C) :
    RAO A l (L.map (fun a => Out.send (f a) (g a))) := by
  intro x b v h; simp at h

theorem VB.nil {σ : RState C} (h : VSt A l σ) : VB A l (σ, []) := fun _ => ⟨h, RAO.nil⟩
theorem VB.mk {σ : RState C} {os : List (Out C)} (h : VSt A l σ) (hw : RAO A l os) :
    VB A l (σ, os) := fun _ => ⟨h, hw⟩

theorem VB.seq {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : VB A l (σ1, o1))
    (h2 : VSt A l σ1 → VB A l (σ2, o2)) : VB A l (σ2, o1 ++ o2) := by
  intro hE
  obtain ⟨hs1, hw1⟩ := h1 hE.left
  obtain ⟨hs2, hw2⟩ := h2 hs1 hE.right
  exact ⟨hs2, hw1.append hw2⟩

/-! ## The bookkeeping predicate -/

theorem VLb.frame {x : InstId} {lb lb' : LbRec C} (h : VLb A l x lb)
    (h1 : lb'.validateOKs = lb.validateOKs) (h2 : lb'.inv = lb.inv)
    (h3 : lb'.lastTriedBallot = lb.lastTriedBallot) (h4 : lb'.qSize = lb.qSize)
    (h5 : lb'.cmds = lb.cmds) (h6 : lb'.seq = lb.seq) (h7 : lb'.deps = lb.deps)
    (hv : lb'.validating = true → lb.validating = true)
    (hw : lb'.waiting = true → lb.waiting = true) : VLb A l x lb' := by
  obtain ⟨u, f, w⟩ := h
  refine ⟨?_, fun hf => ?_, fun hw' => ?_⟩
  · rw [h1, h2, h3]; exact u
  · rw [h4, h1, h3, h5, h6, h7]
    exact f (hf.elim (fun a => Or.inl (hv a)) (fun a => Or.inr (hw a)))
  · rw [h4, h1]; exact w (hw hw')

theorem VLb.off {x : InstId} {lb lb' : LbRec C} (h : VLb A l x lb)
    (h1 : lb'.validateOKs = lb.validateOKs) (h2 : lb'.inv = lb.inv)
    (h3 : lb'.lastTriedBallot = lb.lastTriedBallot) (hv : lb'.validating = false)
    (hw : lb'.waiting = false) : VLb A l x lb' :=
  ⟨(by rw [h1, h2, h3]; exact h.1), (fun hf => by rw [hv, hw] at hf; simp at hf),
   (fun hw' => by rw [hw] at hw'; cases hw')⟩

theorem vlb_empty {x : InstId} {lb : LbRec C} (h1 : lb.validateOKs = [])
    (hv : lb.validating = false) (hw : lb.waiting = false) : VLb A l x lb :=
  ⟨(by rw [h1]; intro p hp; cases hp), (fun hf => by rw [hv, hw] at hf; simp at hf),
   (fun hw' => by rw [hw] at hw'; cases hw')⟩

theorem VLb.mono {A' : Nat → Ev C → Prop} (hA : ∀ p e, A p e → A' p e) {x : InstId}
    {lb : LbRec C} (h : VLb A l x lb) : VLb A' l x lb := by
  obtain ⟨u, f, w⟩ := h
  refine ⟨fun p hp => ?_, fun hf => ?_, w⟩
  · obtain ⟨c, s, d, inv, a, b⟩ := u p hp; exact ⟨c, s, d, inv, hA _ _ a, b⟩
  · obtain ⟨a, b, c, inv, d⟩ := f hf; exact ⟨a, b, c, inv, hA _ _ d⟩

theorem VSt.mono {A' : Nat → Ev C → Prop} (hA : ∀ p e, A p e → A' p e) {σ : RState C}
    (h : VSt A l σ) : VSt A' l σ :=
  fun x r hr => ⟨fun lb hl => ((h x r hr).1 lb hl).mono hA, fun hc => hA _ _ ((h x r hr).2 hc)⟩

theorem RAF.mono {A' : Nat → Ev C → Prop} (hA : ∀ p e, A p e → A' p e) {x : InstId} {b : Int}
    {v : Val C} (h : RAF A l x b v) : RAF A' l x b v := by
  obtain ⟨V, a, b, ⟨inv, c⟩, d⟩ := h
  refine ⟨V, a, b, ⟨inv, hA _ _ c⟩, fun p hp => ?_⟩
  obtain ⟨c1, s1, d1, inv1, e1, e2⟩ := d p hp
  refine ⟨c1, s1, d1, inv1, hA _ _ e1, fun k hk => ?_⟩
  obtain ⟨b2, w, f1, f2⟩ := e2 k hk
  exact ⟨b2, w, hA _ _ f1, f2⟩

theorem not_com_of_lt {s : Nat} (h : s < stCOMMITTED) : ¬ stCOMMITTED ≤ s := Nat.not_le.mpr h
theorem acc_lt_com : stACCEPTED < stCOMMITTED := by decide
theorem pa_lt_com : stPREACCEPTED < stCOMMITTED := by decide
theorem paeq_lt_com : stPREACCEPTED_EQ < stCOMMITTED := by decide
theorem none_lt_com : stNONE < stCOMMITTED := by decide

/-! ## State lemmas -/

namespace VSt

variable {σ : RState C}

theorem of_inst (h : VSt A l σ) {σ' : RState C} (he : σ'.inst = σ.inst) : VSt A l σ' := by
  intro x r hr; rw [he] at hr; exact h x r hr

theorem bumpRecv (h : VSt A l σ) (b : Int) : VSt A l (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : VSt A l σ) (q : Nat) (n : Int) : VSt A l (σ.bumpCrt q n) :=
  h.of_inst (by simp)
theorem updateConflicts (h : VSt A l σ) (cmds : List C) (x : InstId) (seq : Int) :
    VSt A l (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : VSt A l σ) (L : List InstId) :
    VSt A l { σ with waitingRecoveries := L } := h.of_inst rfl
theorem crtSet (h : VSt A l σ) (f : Nat → Int) : VSt A l { σ with crtInstance := f } :=
  h.of_inst rfl

theorem setInst (h : VSt A l σ) (x : InstId) (r' : InstRec C) (hr : VRec A l x r') :
    VSt A l (σ.setInst x r') := by
  intro y r hy
  by_cases hyx : y = x
  · subst hyx
    simp only [setInst_inst, upd_same, Option.some.injEq] at hy
    subst hy
    exact hr
  · simp only [setInst_inst, upd_other _ _ _ _ hyx] at hy
    exact h y r hy

/-- A write keeping the bookkeeping, with its commit logged if committed. -/
theorem setInst_keep (h : VSt A l σ) {x : InstId} {r0 : InstRec C} (hx : σ.inst x = some r0)
    (r' : InstRec C) (hl : r'.lb = r0.lb)
    (hc : stCOMMITTED ≤ r'.status → A l (.committed x r'.vbal (valOf r'))) :
    VSt A l (σ.setInst x r') :=
  h.setInst x r' ⟨fun lb' e2 => (h x r0 hx).1 lb' (hl ▸ e2), hc⟩

/-- A write keeping the bookkeeping, the status, `vbal` and the value. -/
theorem setInst_same (h : VSt A l σ) {x : InstId} {r0 : InstRec C} (hx : σ.inst x = some r0)
    (r' : InstRec C) (hl : r'.lb = r0.lb) (hs : r'.status = r0.status) (hv : r'.vbal = r0.vbal)
    (hval : valOf r' = valOf r0) : VSt A l (σ.setInst x r') :=
  h.setInst_keep hx r' hl (fun hc => by rw [hv, hval]; exact (h x r0 hx).2 (hs ▸ hc))

/-- A write changing the bookkeeping to one implied, keeping status, `vbal` and value. -/
theorem setInst_lb (h : VSt A l σ) {x : InstId} {r0 : InstRec C} {lb0 lb' : LbRec C}
    (hx : σ.inst x = some r0) (hl0 : r0.lb = some lb0) (r' : InstRec C) (hl : r'.lb = some lb')
    (hlb : VLb A l x lb0 → VLb A l x lb') (hs : r'.status = r0.status) (hv : r'.vbal = r0.vbal)
    (hval : valOf r' = valOf r0) : VSt A l (σ.setInst x r') :=
  h.setInst x r' ⟨fun lb e => by rw [hl] at e; cases e; exact hlb ((h x r0 hx).1 lb0 hl0),
    fun hc => by rw [hv, hval]; exact (h x r0 hx).2 (hs ▸ hc)⟩

theorem getOrDefault (h : VSt A l σ) (x : InstId) : VSt A l (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · exact h.setInst _ _ ⟨fun lb h' => by simp [newInstanceDefault] at h',
      fun hc => absurd hc (not_com_of_lt none_lt_com)⟩

theorem modLb_at (h : VSt A l σ) {x : InstId} {r : InstRec C} {lb : LbRec C}
    (hr : σ.inst x = some r) (hl : r.lb = some lb) (f : LbRec C → LbRec C)
    (hf : VLb A l x (f lb)) : VSt A l (model.modLb σ x f) := by
  rw [modLb_eq hr hl f]
  exact h.setInst_lb hr hl _ rfl (fun _ => hf) rfl rfl rfl

theorem modLb_frame (h : VSt A l σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ lb, VLb A l x lb → VLb A l x (f lb)) : VSt A l (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      exact h.setInst_lb hr hlb _ rfl (hf lb) rfl rfl rfl
    · exact h
  · exact h

theorem modLb_flags (h : VSt A l σ) (x : InstId) :
    VSt A l (model.modLb σ x (fun lb => { lb with waiting := false })) :=
  h.modLb_frame x _ (fun _ hv => hv.frame rfl rfl rfl rfl rfl rfl rfl id (fun h => by cases h))

end VSt

/-! ## The building blocks -/

theorem committedHere_v {τ : RState C} (hS : VSt A l τ) (x : InstId) :
    VB A l (committedHere τ x) := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact VB.nil hS
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  exact fun _ => ⟨hS.setInst_lb hr hlb _ rfl
    (fun hv => hv.frame rfl rfl rfl rfl rfl rfl rfl id id) rfl rfl rfl, rao_rep ps⟩

theorem recoveryAccept_v {τ : RState C} (hS : VSt A l τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool)
    (hRA : fv = true → ∀ r lb, τ.inst x = some r → r.lb = some lb →
      RAF A l x lb.lastTriedBallot ⟨cmds, seq, deps⟩) :
    VB A l (recoveryAccept τ alive x cmds seq deps fv) := by
  unfold recoveryAccept
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      dsimp only
      refine fun _ => ⟨((hS.setInst _ _ ⟨fun lb' e => ?_,
        fun hc => absurd hc (by exact not_com_of_lt acc_lt_com)⟩).bumpCrt _ _).updateConflicts _ _ _, ?_⟩
      · simp only [Option.some.injEq] at e; subst e
        exact ((hS x r hr).1 lb hlb).off rfl rfl rfl rfl rfl
      · intro x' b v h
        rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · simp at h
          · cases fv
            · simp at h
            · simp only [↓reduceIte, List.mem_singleton, Out.ev.injEq, Ev.recAccept.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact hRA rfl r lb hr hlb
        · exact rao_sendAll _ _ x' b v h
    · exact VB.nil hS
  · exact VB.nil hS

theorem recoveryAcceptNop_v {τ : RState C} (hS : VSt A l τ) (alive : Nat → Bool) (x : InstId) :
    VB A l (recoveryAcceptNop τ alive x) :=
  recoveryAccept_v hS alive x _ _ _ false (fun h => by cases h)

/-- `recoveryCommit`'s tail, from the state `σ1` after its write. -/
theorem rc_tail_v {σ1 : RState C} (x : InstId) (alive : Nat → Bool) (e : Ev C)
    (he : ∀ y b v, e ≠ .recAccept y b v) (lb : LbRec C) (hS : A l e → VSt A l σ1) :
    VB A l ((committedHere σ1 x).1,
      [.ev e] ++ (committedHere σ1 x).2 ++ bcastCommitOf (committedHere σ1 x).1 alive x lb) := by
  intro hE
  have h1 := hS (hE _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))))
  have hc := committedHere_v h1 x (fun e he => hE e (List.mem_append_left _
    (List.mem_append_right _ he)))
  exact ⟨hc.1, RAO.append (RAO.append (rao_ev he) hc.2) (rao_sendAll _ _)⟩

theorem recoveryCommit_v {τ : RState C} (hS : VSt A l τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    VB A l (recoveryCommit τ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      dsimp only
      exact rc_tail_v x alive _ (fun _ _ _ h => by cases h) _ (fun hev =>
        ((hS.setInst _ _ ⟨fun lb' e => (by
          simp only [Option.some.injEq] at e; subst e
          exact ((hS x r hr).1 lb hlb).off rfl rfl rfl rfl rfl), fun _ => hev⟩).bumpCrt
          _ _).updateConflicts _ _ _)
    · exact VB.nil hS
  · exact VB.nil hS

theorem recoveryLB_v {τ τ' : RState C} (hS : VSt A l τ) {x : InstId} {b : Int}
    {o : Option (LbRec C)} (hh : recoveryLB τ x b = (τ', o)) : VSt A l τ' := by
  rcases o with _ | lb
  · rcases recoveryLB_none hh with h | ⟨r, lb, hr, hlb, h⟩
    · rw [h]; exact hS
    · rw [h]; exact hS.setInst_lb hr hlb _ rfl
        (fun hv => hv.frame rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h))
        rfl rfl rfl
  · rw [(recoveryLB_some hh).1]; exact hS

/-- `endWait` at a waiting bookkeeping. -/
theorem endWait_v {τ : RState C} (hS : VSt A l τ) (alive : Nat → Bool) (x : InstId)
    (hw : ∀ r lb, τ.inst x = some r → r.lb = some lb → lb.waiting = true)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : VB A l p := by
  unfold endWait at he
  split at he
  · cases he
  rename_i r hr
  split at he
  · cases he
  rename_i lb hlb
  dsimp only at he
  split at he
  · repeat' split at he
    all_goals (injection he with he; subst he
               first | exact recoveryCommit_v hS alive x _ _ _
                     | exact recoveryAccept_v hS alive x _ _ _ _ (fun h => by cases h))
  split at he
  · injection he with he; subst he; exact recoveryAcceptNop_v hS alive x
  rename_i h70
  split at he
  · rename_i hall
    injection he with he; subst he
    refine recoveryAccept_v hS alive x _ _ _ _ (fun _ r' lb' hr' hlb' => ?_)
    rw [hr] at hr'; cases hr'; rw [hlb] at hlb'; cases hlb'
    obtain ⟨u, f, w⟩ := (hS x r hr).1 lb hlb
    have hwt := hw r lb hr hlb
    obtain ⟨q1, nd, -, inv0, hval⟩ := f (Or.inr hwt)
    refine ⟨lb.validateOKs, nd, Nat.le_trans q1 (w hwt), ⟨inv0, hval⟩, fun p hp => ?_⟩
    obtain ⟨c, s, d, inv, hev, hks⟩ := u p hp
    refine ⟨c, s, d, inv, hev, fun k hk => ?_⟩
    obtain ⟨k', hk', e1, e2⟩ := hks k hk
    have hres := List.all_eq_true.mp hall k' hk'
    have hkey : (⟨k.1, k.2.1⟩ : InstId) = ⟨k'.1, k'.2.1⟩ := by rw [e1, e2]
    unfold Res
    rw [hkey]
    rcases ho : τ.inst ⟨k'.1, k'.2.1⟩ with _ | o
    · simp [ho] at hres
    · simp only [ho, decide_eq_true_eq] at hres
      refine ⟨o.vbal, valOf o, (hS _ o ho).2 hres, ?_⟩
      cases hnop : isNop (o.cmds.getD [])
      · cases hdep : inDeps o.deps x
        · exfalso
          apply h70
          exact List.any_eq_true.mpr ⟨k', hk', by simp [ho, hres, hnop, hdep]⟩
        · exact Or.inr hdep
      · exact Or.inl hnop
  split at he
  · injection he with he; subst he; exact recoveryAcceptNop_v hS alive x
  · cases he

theorem checkWaitingPass_v {τ : RState C} (hS : VSt A l τ) (alive : Nat → Bool) :
    VB A l ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool =>
      EO (A l) acc.2.1 → VSt A l acc.1 ∧ RAO A l acc.2.1)
    (fun (acc : RState C × List (Out C) × List InstId × Bool) (iid : InstId) =>
      match acc with
      | (σ, outs, still, pr) =>
        match (σ.inst iid).bind (·.lb) with
        | none => (σ, outs, still, true)
        | some lb =>
          if !lb.waiting then (σ, outs, still, true) else
          match recoveryLB σ iid lb.lastTriedBallot with
          | (σ, none) => (σ, outs, still, true)
          | (σ, some _) => match endWait σ alive iid with
            | some (σ, o) => (modLb σ iid (fun lb => { lb with waiting := false }), outs ++ o,
                              still, true)
            | none => (σ, outs, still ++ [iid], pr))
    τ.waitingRecoveries (τ, [], [], false) (fun _ => ⟨hS, RAO.nil⟩) ?_
  · exact key
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · next lb0 hb =>
      split
      · exact hacc
      · next hwb =>
        rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb⟩
        · dsimp only
          intro hE
          obtain ⟨h1, h2⟩ := hacc hE
          exact ⟨recoveryLB_v h1 hr, h2⟩
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            intro hE
            obtain ⟨h1, h2⟩ := hacc hE.left
            have hw : ∀ r lb, σ2.inst iid = some r → r.lb = some lb → lb.waiting = true := by
              intro r lb hr' hl'
              obtain ⟨r0, hr0, hl0⟩ := bind_lb_some hb
              rw [hr0] at hr'; cases hr'; rw [hl0] at hl'; cases hl'
              revert hwb; cases lb0.waiting <;> simp
            have hb2 := endWait_v h1 alive iid hw he hE.right
            exact ⟨hb2.1.modLb_flags iid, h2.append hb2.2⟩

theorem checkWaitingN_v (alive : Nat → Bool) (k : Nat) {τ : RState C} (hS : VSt A l τ) :
    VB A l (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact VB.nil hS
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact VB.seq (checkWaitingPass_v hS alive) (fun h => ih h)
    · have := checkWaitingPass_v (A := A) hS alive
      simpa using this

theorem checkWaiting_v {τ : RState C} (hS : VSt A l τ) (alive : Nat → Bool) :
    VB A l (checkWaiting τ alive) :=
  checkWaitingN_v alive _ hS

end VisRA

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
