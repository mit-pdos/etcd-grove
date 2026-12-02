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

theorem validateHere_v {τ : RState C} (hS : VSt A l τ) (x : InstId) (b : Int) (cmds : List C)
    (seq : Int) (deps : List Int) (hu : ∀ r, τ.inst x = some r → r.status < stCOMMITTED) :
    VSt A l (validateHere τ x b cmds seq deps).1 := by
  unfold validateHere
  dsimp only
  refine (((hS.getOrDefault x).setInst_keep (Mono.getOrDefault_snd_eq τ x) _ (by rfl)
    (fun hc => absurd hc ?_)).bumpCrt _ _).updateConflicts _ _ _
  show ¬ stCOMMITTED ≤ (getOrDefault τ x).2.status
  rcases getOrDefault_cases τ x with h | ⟨_, h⟩
  · exact not_com_of_lt (hu _ h)
  · rw [h]; exact not_com_of_lt none_lt_com

theorem wK_v {σ : RState C} (h : VSt A l σ) (x : InstId) (k : Int) : VSt A l (wK σ x k) := by
  unfold wK
  split
  · rename_i r hr
    split
    · exact h.setInst_same hr _ rfl rfl rfl rfl
    · exact h
  · exact h

theorem VSt.modLb3 {σ : RState C} (h : VSt A l σ) {x : InstId} {r : InstRec C} {lb : LbRec C}
    (hr : σ.inst x = some r) (hl : r.lb = some lb) (f g k : LbRec C → LbRec C)
    (hk : VLb A l x (k (g (f lb)))) :
    VSt A l (model.modLb (model.modLb (model.modLb σ x f) x g) x k) := by
  have e1 := modLb_eq hr hl f
  have hr1 : (model.modLb σ x f).inst x = some { r with lb := some (f lb) } := by rw [e1]; simp
  have e2 := modLb_eq hr1 rfl g
  have hr2 : (model.modLb (model.modLb σ x f) x g).inst x =
      some { { r with lb := some (f lb) } with lb := some (g (f lb)) } := by rw [e2]; simp
  rw [modLb_eq hr2 rfl k, e2, e1]
  unfold RState.setInst
  simp only [upd_upd_same]
  exact h.setInst_lb hr hl _ rfl (fun _ => hk) rfl rfl rfl

/-- The wait (l. 67-68): `waitingK`, `waitingRecoveries`, the Waitings, `checkWaiting`. -/
theorem wait_tail_v {σ : RState C} (alive : Nat → Bool) (x : InstId) (k : Int)
    (ws : List (Out C)) (L : List InstId) (hws : RAO A l ws) (h : VSt A l σ) :
    VB A l ((checkWaiting { wK σ x k with waitingRecoveries := L } alive).1,
      [.ev (.waitingSent x k)] ++ ws ++
        (checkWaiting { wK σ x k with waitingRecoveries := L } alive).2) := by
  intro hE
  have hc := checkWaiting_v ((wK_v h x k).waitingRecoveries L) alive hE.right
  exact ⟨hc.1, RAO.append (RAO.append (rao_ev (fun _ _ _ h => by cases h)) hws) hc.2⟩

theorem hValidateOK_v {τ : RState C} (hS : VSt A l τ) (alive : Nat → Bool) (m : ValidateOK)
    (hP : ∃ c s d, A m.acceptorId (.validated m.x m.ballot c s d m.inv)) :
    VB A l (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  have h0 := hS.bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact VB.nil (recoveryLB_v h0 hr)
  · obtain ⟨he, r, hrr, hlb, hb, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    split
    · exact VB.nil h0
    next hv =>
    have hval : lb.validating = true := by simpa using hv
    obtain ⟨u, f, w⟩ := (h0 m.x r hrr).1 lb hlb
    obtain ⟨q1, nd, hβ, hvv⟩ := f (Or.inl hval)
    split
    · exact VB.nil h0
    next hq =>
    have hnc : m.acceptorId ∉ lb.validateOKs := by
      intro hmem
      apply hq
      simp only [Bool.or_eq_true, Bool.not_eq_true']
      exact Or.inr (List.elem_eq_true_of_mem hmem)
    have hnd : (lb.validateOKs ++ [m.acceptorId]).Nodup :=
      List.nodup_append.mpr ⟨nd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
        fun a ha b hb hab => by
          simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hnc ha⟩
    have hG1 : VLb A l m.x { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv } := by
      refine ⟨fun p hp => ?_, fun _ => ⟨q1, hnd, hβ, hvv⟩, fun hw => ?_⟩
      · rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨c, s, d, inv, a, b⟩ := u p hp
          exact ⟨c, s, d, inv, a, fun k hk => foldl_old _ (b k hk)⟩
        · simp only [List.mem_singleton] at hp; subst hp
          obtain ⟨c, s, d, a⟩ := hP
          refine ⟨c, s, d, m.inv, ?_, fun k hk => foldl_new _ _ hk⟩
          simp only; rw [hb]; exact a
      · have := w hw; simp only [List.length_append]; omega
    have hm := h0.modLb_at hrr hlb (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv }) hG1
    split
    · exact VB.nil hm
    next hlen =>
    have hlen' : lb.qSize ≤ (lb.validateOKs ++ [m.acceptorId]).length := by
      omega
    have hm2 := hm.modLb_frame m.x (fun lb => { lb with validating := false })
      (fun _ hv => hv.frame rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) id)
    split
    · next hinv =>
      refine recoveryAccept_v hm2 alive m.x _ _ _ _ (fun _ r' lb' hr' hl' => ?_)
      rw [modLb_modLb hrr hlb] at hr'
      simp only [setInst_inst, upd_same, Option.some.injEq] at hr'
      subst hr'
      simp only [Option.some.injEq] at hl'
      subst hl'
      refine ⟨lb.validateOKs ++ [m.acceptorId], hnd, Nat.le_trans q1 hlen', hvv, fun p hp => ?_⟩
      obtain ⟨c, s, d, inv, a, b⟩ := hG1.1 p hp
      refine ⟨c, s, d, inv, a, fun k hk => ?_⟩
      obtain ⟨k', hk', -⟩ := b k hk
      simp only at hk' hinv
      rw [hinv] at hk'; cases hk'
    split
    · exact recoveryAcceptNop_v hm2 alive m.x
    refine wait_tail_v alive m.x _ _ _ (fun _ _ _ h => by simp at h) ?_
    refine h0.modLb3 hrr hlb _ _ _ ⟨hG1.1, fun _ => ⟨q1, hnd, hβ, hvv⟩, fun _ => hlen'⟩

/-- The Validate phase's core (l. 58). -/
theorem rfq_tail_v {σa : RState C} (alive : Nat → Bool) (x : InstId) (b : Int) (cmd : List C)
    (seq : Int) (deps : List Int) (sends : List (Out C)) (hs : RAO A l sends) (hid : σa.id = l)
    (hu : ∀ r, σa.inst x = some r → r.status < stCOMMITTED)
    (hS : A l (.validated x b cmd seq deps (invalidating σa x cmd deps)) → VSt A l σa) :
    VB A l
      ((hValidateOK (validateHere σa x b cmd seq deps).1 alive
        (validateHere σa x b cmd seq deps).2.1).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) := by
  intro hE
  have hv : A l (.validated x b cmd seq deps (invalidating σa x cmd deps)) :=
    hE _ (List.mem_append_left _ (List.mem_append_left _ (by unfold validateHere; simp)))
  have h1 := validateHere_v (hS hv) x b cmd seq deps hu
  have hown : (validateHere σa x b cmd seq deps).2.1 = ⟨l, x, b, invalidating σa x cmd deps⟩ := by
    unfold validateHere; simp [getOrDefault_id, hid]
  have h2 := hValidateOK_v h1 alive (validateHere σa x b cmd seq deps).2.1
    (by rw [hown]; exact ⟨cmd, seq, deps, hv⟩) hE.right
  refine ⟨h2.1, RAO.append (RAO.append ?_ hs) h2.2⟩
  intro y b' v h
  unfold validateHere at h
  simp at h

theorem recoverFromQuorum_v {τ : RState C} (hS : VSt A l τ) (hid : τ.id = l) {x : InstId}
    (hpre : ∀ r lb, τ.inst x = some r → r.lb = some lb →
      slowQuorum ≤ lb.qSize ∧ lb.lastTriedBallot ≠ (x.q : Int) ∧ lb.waiting = false ∧
        r.status < stCOMMITTED)
    (alive : Nat → Bool) : VB A l (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  rcases hl : (τ.inst x).bind (·.lb) with _ | lb0
  · exact VB.nil hS
  obtain ⟨r, hr, hrl⟩ := bind_lb_some hl
  obtain ⟨p1, p2, p3, p4⟩ := hpre r lb0 hr hrl
  dsimp only
  split
  · exact recoveryCommit_v hS alive x _ _ _
  split
  · exact recoveryAccept_v hS alive x _ _ _ _ (fun h => by cases h)
  split
  · exact recoveryAcceptNop_v hS alive x
  split
  · exact recoveryAcceptNop_v hS alive x
  split
  · exact recoveryAcceptNop_v hS alive x
  refine rfq_tail_v alive x _ _ _ _ _ (fun _ _ _ h => by simp at h)
    (by rw [modLb_eq hr hrl]; simp [hid]) (fun r' hr' => ?_) (fun hv => ?_)
  · rw [modLb_eq hr hrl] at hr'
    simp only [setInst_inst, upd_same, Option.some.injEq] at hr'
    subst hr'; exact p4
  · exact hS.modLb_at hr hrl _ ⟨fun p hp => (by cases hp), fun _ => ⟨p1, List.nodup_nil, p2, _, hv⟩,
      fun hw => (by simp only at hw; rw [p3] at hw; cases hw)⟩

theorem hPrepareReply_v {τ : RState C} (hS : VSt A l τ) (hid : τ.id = l) (alive : Nat → Bool)
    (m : PrepareReply C) : VB A l (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  have h0 := hS.bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact VB.nil (recoveryLB_v h0 hr)
  · obtain ⟨he, r, hrr, hlb, hb, hni, -, hst⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hv0 := (h0 m.x r hrr).1 lb hlb
    have happ : VLb A l m.x { lb with prepareReplies := lb.prepareReplies ++ [m] } :=
      hv0.frame rfl rfl rfl rfl rfl rfl rfl id id
    split
    · exact VB.nil h0
    split
    · exact VB.nil h0
    split
    · exact checkWaiting_v (h0.modLb_at hrr hlb _ happ) alive
    next hwf =>
    split
    · exact VB.nil (h0.modLb_at hrr hlb _ happ)
    next hc =>
    have hlen : slowQuorum ≤ (lb.prepareReplies ++ [m]).length := by
      refine Nat.le_of_not_lt (fun h => hc ?_)
      simp only [List.length_append, List.length_singleton] at h
      simp [h]
    have hwf' : lb.waiting = false := by simpa using hwf
    have hβ : lb.lastTriedBallot ≠ (m.x.q : Int) := by
      intro h
      have : m.ballot ≠ (m.x.q : Int) := by simpa [isInitialBallot] using hni
      exact this (hb ▸ h)
    rw [modLb_modLb hrr hlb]
    refine VB.seq ?rq (fun h => checkWaiting_v h alive)
    apply recoverFromQuorum_v
    case hS =>
      refine h0.setInst_lb hrr hlb _ rfl (fun _ => ?_) rfl rfl rfl
      refine ⟨hv0.1, fun hf => ?_, fun hw => ?_⟩
      · obtain ⟨-, b, c, d⟩ := hv0.2.1 hf; exact ⟨hlen, b, c, d⟩
      · simp only at hw; rw [hwf'] at hw; cases hw
    case hid => simp [hid]
    case hpre =>
      intro r1 lb1 h1 h1l
      simp only [setInst_inst, upd_same, Option.some.injEq] at h1
      subst h1
      simp only [Option.some.injEq] at h1l
      subst h1l
      exact ⟨hlen, hβ, hwf', hst⟩

theorem hRecover_v {τ : RState C} (hS : VSt A l τ) (alive : Nat → Bool) (x : InstId) :
    VB A l (hRecover τ alive x) := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), VSt A l τ0 →
      τ0.inst x = some r0 →
      VB A l (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b)) := by
    intro τ0 r0 stop h0 hr0
    split
    · exact VB.nil h0
    · split
      · exact VB.nil h0
      · refine VB.mk (h0.setInst _ _ ⟨fun lb' h' => ?_, fun hc => (h0 x r0 hr0).2 hc⟩)
          (RAO.append (rao_ev (fun _ _ _ h => by cases h)) (rao_sendAll _ _))
        simp only [Option.some.injEq] at h'; subst h'
        exact vlb_empty rfl rfl rfl
  rcases hh : τ.inst x with _ | r0
  · exact key _ newInstanceDefault false
      (hS.setInst _ _ ⟨fun lb h' => by simp [newInstanceDefault] at h',
        fun hc => absurd hc (not_com_of_lt none_lt_com)⟩) (by simp)
  · exact key _ _ _ hS hh

theorem startPhase1_v {σ : RState C} (h : VSt A l σ) (alive : Nat → Bool) (cmds : List C)
    (x : InstId) (props : List (Proposal C)) : VB A l (startPhase1 σ alive cmds x props) := by
  unfold startPhase1
  dsimp only
  exact VB.mk ((h.setInst _ _ ⟨fun lb' h' => (by
    simp only [Option.some.injEq] at h'; subst h'; exact vlb_empty rfl rfl rfl),
    fun hc => absurd hc (by exact not_com_of_lt pa_lt_com)⟩).updateConflicts _ _ _)
    (RAO.append (rao_ev (fun _ _ _ h => by cases h)) (rao_sendAll _ _))

theorem hPropose_v {τ : RState C} (hS : VSt A l τ) (alive : Nat → Bool)
    (props : List (Proposal C)) : VB A l (hPropose τ alive props) := by
  unfold hPropose
  split
  · exact VB.nil hS
  · exact startPhase1_v (hS.crtSet _) alive _ _ _

theorem hPreAcceptReply_v {τ : RState C} (hS : VSt A l τ) (alive : Nat → Bool)
    (m : PreAcceptReply) : VB A l (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact VB.nil hS
  · rename_i r hr
    split
    · exact VB.nil hS
    · rename_i lb hlb
      have h0 := hS.bumpRecv m.ballot
      dsimp only
      split
      · exact VB.nil h0
      next hcom =>
      split
      · exact VB.nil h0
      next hg2 =>
      have hβ : lb.lastTriedBallot = (m.x.q : Int) := by simpa [isInitialBallot] using hg2
      obtain ⟨u0, f0, -⟩ := (hS m.x r hr).1 lb hlb
      have hoff : lb.validating = false ∧ lb.waiting = false := by
        refine ⟨?_, ?_⟩
        · cases hv : lb.validating
          · rfl
          · exact absurd hβ (f0 (Or.inl hv)).2.2.1
        · cases hw : lb.waiting
          · rfl
          · exact absurd hβ (f0 (Or.inr hw)).2.2.1
      have hvl : ∀ lb' : LbRec C, lb'.validateOKs = lb.validateOKs → lb'.inv = lb.inv →
          lb'.lastTriedBallot = lb.lastTriedBallot → lb'.validating = lb.validating →
          lb'.waiting = lb.waiting → VLb A l m.x lb' := by
        intro lb' a b c d e
        exact (show VLb A l m.x lb from ⟨u0, f0, fun h => by rw [hoff.2] at h; cases h⟩).off a b c
          (by rw [d]; exact hoff.1) (by rw [e]; exact hoff.2)
      split
      · exact VB.nil h0
      split
      · exact VB.nil h0
      split
      · exact VB.nil h0
      split
      · refine VB.seq (VB.seq (VB.seq (fun hE => ⟨h0.setInst m.x _ ⟨fun lb' h' => ?pafoff,
          fun _ => by exact hE _ (List.mem_cons_self ..)⟩, ?pawo⟩)
          (fun h => committedHere_v h m.x)) (fun h => checkWaiting_v h alive))
          (fun h => VB.mk h (rao_sendAll _ _))
        case pafoff =>
          simp only [Option.some.injEq] at h'; subst h'; exact hvl _ rfl rfl rfl rfl rfl
        case pawo => intro _ _ _ hw; simp at hw
      split
      · exact VB.mk (h0.setInst _ _ ⟨fun lb' h' => (by
          simp only [Option.some.injEq] at h'; subst h'; exact hvl _ rfl rfl rfl rfl rfl),
          fun hc => absurd hc (by exact not_com_of_lt acc_lt_com)⟩)
          (RAO.append (rao_ev (fun _ _ _ h => by cases h)) (rao_sendAll _ _))
      · exact VB.nil (h0.setInst _ _ ⟨fun lb' h' => (by
          simp only [Option.some.injEq] at h'; subst h'; exact hvl _ rfl rfl rfl rfl rfl),
          fun hc => (hS m.x r hr).2 hc⟩)

theorem hAcceptReply_v {τ : RState C} (hS : VSt A l τ) (alive : Nat → Bool)
    (m : AcceptReply) : VB A l (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact VB.nil hS
  · rename_i r hr
    split
    · exact VB.nil hS
    · rename_i lb hlb
      have h0 := hS.bumpRecv m.ballot
      have hv0 := (hS m.x r hr).1 lb hlb
      dsimp only
      split
      · exact VB.nil h0
      split
      · exact VB.nil h0
      split
      · exact VB.nil h0
      split
      · refine VB.seq (VB.seq (VB.seq (fun hE => ⟨h0.setInst m.x _ ⟨fun lb' h' => ?arfoff,
          fun _ => by exact hE _ (List.mem_singleton_self _)⟩, rao_ev (fun _ _ _ h => by cases h)⟩)
          (fun h => committedHere_v h m.x)) (fun h => VB.mk h (rao_sendAll _ _)))
          (fun h => checkWaiting_v h alive)
        case arfoff =>
          simp only [Option.some.injEq] at h'; subst h'
          exact hv0.frame rfl rfl rfl rfl rfl rfl rfl id id
      · exact VB.nil (h0.setInst _ _ ⟨fun lb' h' => (by
          simp only [Option.some.injEq] at h'; subst h'
          exact hv0.frame rfl rfl rfl rfl rfl rfl rfl id id), fun hc => (hS m.x r hr).2 hc⟩)

theorem hMsg_v {τ : RState C} (hS : VSt A l τ) (hid : τ.id = l) (alive : Nat → Bool) (m : Msg C)
    (hP : ∀ vm, m = .validateOK vm → ∃ c s d, A vm.acceptorId (.validated vm.x vm.ballot c s d vm.inv))
    (hu : ∀ am, m = .validate am → ∀ r, τ.inst am.x = some r → r.bal = am.ballot →
      r.status < stACCEPTED) : VB A l (hMsg τ alive m) := by
  cases m with
  | prepareReply p => exact hPrepareReply_v hS hid alive p
  | preAcceptReply a => exact hPreAcceptReply_v hS alive a
  | acceptReply a => exact hAcceptReply_v hS alive a
  | validateOK a => exact hValidateOK_v hS alive a (hP a rfl)
  | prepare m =>
    unfold hMsg hPrepare; dsimp only; split
    · exact VB.nil (hS.bumpRecv _ |>.getOrDefault _)
    · refine VB.mk ((hS.bumpRecv _ |>.getOrDefault _).setInst_same (Mono.getOrDefault_snd_eq _ _)
        _ rfl rfl rfl rfl) ?_
      intro _ _ _ h; simp at h
  | preAccept m =>
    unfold hMsg hPreAccept; dsimp only; split
    · exact VB.nil ((hS.bumpRecv _ |>.bumpCrt _ _).getOrDefault _)
    · refine VB.mk ((((hS.bumpRecv _ |>.bumpCrt _ _).getOrDefault _).setInst_keep
        (Mono.getOrDefault_snd_eq _ _) _ (by rfl) (fun hc => absurd hc ?_)).updateConflicts _ _ _) ?_
      · simp only; split
        · exact not_com_of_lt paeq_lt_com
        · exact not_com_of_lt pa_lt_com
      · intro _ _ _ h; simp at h
  | accept m =>
    unfold hMsg hAccept; dsimp only; split
    · exact VB.nil ((hS.bumpRecv _ |>.bumpCrt _ _).getOrDefault _)
    · split
      · refine VB.mk ((hS.bumpRecv _ |>.bumpCrt _ _).getOrDefault _) ?_
        intro _ _ _ h; simp at h
      · refine VB.mk (((hS.bumpRecv _ |>.bumpCrt _ _).getOrDefault _ |>.setInst_keep
          (Mono.getOrDefault_snd_eq _ _) _ (by rfl)
          (fun hc => absurd hc (by exact not_com_of_lt acc_lt_com))).updateConflicts _ _ _) ?_
        intro _ _ _ h; simp at h
  | commit m =>
    unfold hMsg hCommit; dsimp only; split
    · exact VB.nil ((hS.bumpCrt _ _ |>.bumpRecv _).getOrDefault _)
    · split
      · exact VB.nil ((hS.bumpCrt _ _ |>.bumpRecv _).getOrDefault _)
      · refine VB.seq (VB.seq (fun hE => ⟨(((hS.bumpCrt _ _ |>.bumpRecv _).getOrDefault _
          |>.setInst_keep (Mono.getOrDefault_snd_eq _ _) _ (by rfl)
            (fun _ => by exact hE _ (List.mem_singleton_self _))).updateConflicts _ _ _),
            rao_ev (fun _ _ _ h => by cases h)⟩) (fun h => committedHere_v h _))
          (fun h => checkWaiting_v h alive)
  | validate m =>
    unfold hMsg hValidate; dsimp only; split
    · exact VB.nil (hS.bumpRecv _ |>.getOrDefault _)
    · next hb =>
      refine VB.mk (validateHere_v (hS.bumpRecv _ |>.getOrDefault _) m.x m.ballot m.command m.seq
        m.deps (fun r hr => ?_)) ?_
      · rw [Mono.getOrDefault_snd_eq] at hr
        cases hr
        rcases getOrDefault_cases (τ.bumpRecv m.ballot) m.x with h | ⟨_, h⟩
        · simp only [bumpRecv_inst] at h
          exact Nat.lt_trans (hu m rfl _ h (by simpa using hb)) acc_lt_com
        · rw [h]; exact none_lt_com
      · intro _ _ _ h; unfold validateHere at h; simp at h
  | waiting m =>
    unfold hMsg hWaiting; dsimp only; split
    · exact VB.nil hS
    · refine checkWaiting_v ?_ alive
      split
      · exact (hS.getOrDefault _).setInst_same (Mono.getOrDefault_snd_eq _ _) _ rfl rfl rfl rfl
      · exact hS.getOrDefault _

/-! ## The system invariant -/

/-- **RA** with its state part: every replica's records are `VRec` (over the history's events), and
every `recAccept` is backed. -/
def RAInv (S : Sys C) : Prop :=
  (∀ l, VSt (fun p e => (p, e) ∈ S.evs) l (S.rs l)) ∧
    ∀ l x b v, (l, Ev.recAccept x b v) ∈ S.evs → RAF (fun p e => (p, e) ∈ S.evs) l x b v

theorem RAInv.apply {S S1 : Sys C} (hI : RAInv S) (hevs : S1.evs = S.evs) (hrs : S1.rs = S.rs)
    (i : Nat) (σ : RState C) (os : List (Out C))
    (hk : VSt (fun p e => (p, e) ∈ (S1.apply i σ os).evs) i (S.rs i) →
      VB (fun p e => (p, e) ∈ (S1.apply i σ os).evs) i (σ, os)) :
    RAInv (S1.apply i σ os) := by
  have hEm : ∀ p e, (p, e) ∈ S.evs → (p, e) ∈ (S1.apply i σ os).evs :=
    fun p e h => mem_apply_evs.mpr (Or.inl (by rw [hevs]; exact h))
  have hEO : EO (fun e => (i, e) ∈ (S1.apply i σ os).evs) os :=
    fun e h => mem_apply_evs.mpr (Or.inr ⟨rfl, h⟩)
  obtain ⟨hst, hwo⟩ := hk ((hI.1 i).mono hEm) hEO
  refine ⟨fun l => ?_, fun p x b v h => ?_⟩
  · simp only [Sys.apply_rs, upd_apply]
    split
    · rename_i hli; subst hli; exact hst
    · rw [hrs]; exact (hI.1 l).mono hEm
  · rcases mem_apply_evs.mp h with h | ⟨rfl, ho⟩
    · rw [hevs] at h; exact (hI.2 p x b v h).mono hEm
    · exact hwo x b v ho

theorem raInv_step {S S' : Sys C} (hR : Reachable S) (hI : RAInv S) (hs : Step S S') :
    RAInv S' := by
  have hid := (namesInv_reachable S hR).id
  have hVP := vpInv_reachable S hR
  have hV := vInv_reachable S hR
  cases hs with
  | propose i alive props _ _ _ =>
    exact hI.apply rfl rfl i _ _ (fun h => hPropose_v h alive props)
  | deliver fr to alive m rest hto hnet =>
    have hmem : (fr, to, m) ∈ S.sent :=
      (ballotInv_reachable S hR).net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
    refine RAInv.apply (S1 := { S with net := upd S.net fr (upd (S.net fr) to rest) }) hI rfl rfl
      to _ _ (fun h => hMsg_v h (hid to) alive m (fun vm hvm => ?_) (fun am ham r hr hb => ?_))
    · subst hvm
      obtain ⟨c, s, d, h⟩ := hVP fr to vm hmem
      exact ⟨c, s, d, mem_apply_evs.mpr (Or.inl h)⟩
    · subst ham
      exact hV.vm fr to am r (by rw [hnet]; exact List.mem_cons_self ..) hr hb
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ _ =>
    exact hI.apply rfl rfl i _ _ (fun h => hRecover_v h alive x)
  | beLeader i _ =>
    refine ⟨fun l => ?_, hI.2⟩
    by_cases h : l = i
    · subst h; simp only [upd_same]; exact (hI.1 l).of_inst rfl
    · simp only [upd_other _ _ _ _ h]; exact hI.1 l

theorem raInv_init (t : Bool) : RAInv (Sys.init (C := C) t) :=
  ⟨fun l x r h => by simp [Sys.init, RState.init] at h, fun p x b v h => by simp [Sys.init] at h⟩

theorem raInv_reachable : ∀ S : Sys C, Reachable S → RAInv S :=
  reachable_induction _ raInv_init (fun _ _ hR hI hs => raInv_step hR hI hs)

end VisRA

open VisRA in
/-- **RA**: a `recAccept x b v` event of `l` stands on a duplicate-free list `V` of at least `n - f`
replicas, each of which validated `x` at `b` reporting an `inv` every instance of which `l` logged
committed with a Nop or with `x` in its deps; and `l` validated `x` at `b` with `v`. -/
theorem recAccept_reachable (S : Sys C) (hR : Reachable S) {l : Nat} {x : InstId} {b : Int}
    {v : Val C} (h : evAt S l (.recAccept x b v)) : RAF (fun p e => evAt S p e) l x b v :=
  (raInv_reachable S hR).2 l x b v h

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
