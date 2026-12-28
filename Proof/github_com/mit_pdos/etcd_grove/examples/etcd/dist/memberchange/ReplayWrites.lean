/- Reapplying a suffix of peer and published attribute writes. A write to
   either group of fields leaves the other group and the learner bit alone.
   The equalities below are on the member map in the Go specs. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange.RestartRoles
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestReplay

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.MembershipWriter

abbrev MemberMap := GMap w64 apply.MemberM

/-- For one ID, remember only the last write to each independent group of
    fields. Neither write creates a member at a missing key. -/
def replaceFields (a : Option apply.MemberAttrModel)
    (p : Option (GoSlice × List GoString)) (m : apply.MemberM) : apply.MemberM :=
  let m' := match a with
    | none => m
    | some x => m.withAttrs x
  match p with
  | none => m'
  | some x => m'.withPeers x.1 x.2

def Overwrites (f : MemberMap → MemberMap) : Prop :=
  ∀ k : w64, ∃ a p, ∀ mem, (f mem).lookup k =
    (mem.lookup k).map (replaceFields a p)

theorem Overwrites.skip : Overwrites id := by
  intro k
  refine ⟨none, none, fun mem => ?_⟩
  change mem.lookup k = _
  cases mem.lookup k <;> rfl

theorem Overwrites.peers (i : w64) (pu : GoSlice) (urls : List GoString) :
    Overwrites (fun mem => membership.updatePeers mem i pu urls) := by
  intro k
  by_cases he : i = k
  · subst k
    refine ⟨none, some (pu, urls), fun mem => ?_⟩
    dsimp only
    unfold membership.updatePeers
    cases h : mem.lookup i with
    | none => exact h
    | some m => exact GMap.lookup_insert _ _ _
  · refine ⟨none, none, fun mem => ?_⟩
    have h : (membership.updatePeers mem i pu urls).lookup k = mem.lookup k := by
      unfold membership.updatePeers
      split
      · rfl
      · exact GMap.lookup_insert_ne _ _ he
    rw [h]; cases mem.lookup k <;> rfl

theorem Overwrites.publish (a : apply.MemberAttrModel) : Overwrites (memUpd a) := by
  intro k
  by_cases he : a.memberID = k
  · subst k
    refine ⟨some a, none, fun mem => ?_⟩
    unfold memUpd
    cases h : mem.lookup a.memberID with
    | none => exact h
    | some m => exact GMap.lookup_insert _ _ _
  · refine ⟨none, none, fun mem => ?_⟩
    have h : (memUpd a mem).lookup k = mem.lookup k := by
      unfold memUpd
      split
      · rfl
      · exact GMap.lookup_insert_ne _ _ he
    rw [h]; cases mem.lookup k <;> rfl

variable {f g : MemberMap → MemberMap}

theorem Overwrites.comp (hg : Overwrites g) (hf : Overwrites f) : Overwrites (g ∘ f) := by
  intro k
  obtain ⟨a, p, ha⟩ := hf k
  obtain ⟨b, q, hb⟩ := hg k
  refine ⟨b.or a, q.or p, fun mem => ?_⟩
  rw [Function.comp_apply, hb, ha, Option.map_map]
  cases mem.lookup k with
  | none => rfl
  | some m => cases a <;> cases b <;> cases p <;> cases q <;> rfl

theorem Overwrites.idem (hf : Overwrites f) (mem : MemberMap) : f (f mem) = f mem := by
  apply GMap.ext
  intro k
  obtain ⟨a, p, h⟩ := hf k
  rw [h, h, Option.map_map]
  cases mem.lookup k with
  | none => rfl
  | some m => cases a <;> cases p <;> rfl

/-- Even a partial replay leaves the Raft roles unchanged. -/
theorem Overwrites.roles (hf : Overwrites f) {mem : MemberMap} {V L : GSet w64}
    (hr : HasRoles mem V L) : HasRoles (f mem) V L := by
  have role (k : w64) (b : Bool) :
      (∃ m, (f mem) !! k = some m ∧ m.isLearner = b) ↔
        ∃ m, mem !! k = some m ∧ m.isLearner = b := by
    obtain ⟨a, p, h⟩ := hf k
    rw [h]
    cases mem.lookup k with
    | none => simp
    | some m => cases a <;> cases p <;> simp [replaceFields, apply.MemberM.withAttrs,
        apply.MemberM.withPeers]
  exact ⟨fun k => (hr.1 k).trans (role k false).symm,
    fun k => (hr.2 k).trans (role k true).symm⟩

variable {α : Type} {step : MemberMap → α → MemberMap}

theorem Overwrites.fold {xs : List α}
    (h : ∀ e ∈ xs, Overwrites (fun mem => step mem e)) :
    Overwrites (fun mem => xs.foldl step mem) := by
  induction xs with
  | nil => exact skip
  | cons e xs ih =>
    exact (ih (fun x hx => h x (List.mem_cons_of_mem _ hx))).comp (h e List.mem_cons_self)

/-- Replaying any suffix after the same writes have reached the backend
    restores the complete member records. This requires the writes in that
    suffix to match. A rejected URL update cannot be counted as a write. -/
theorem replay_suffix {xs : List α} (j : Nat) (mem : MemberMap)
    (h : ∀ e ∈ xs, Overwrites (fun mem => step mem e)) :
    (xs.drop j).foldl step (xs.foldl step mem) = xs.foldl step mem := by
  have he := Overwrites.fold (step := step) (xs := xs.drop j)
    (fun e hmem => h e (List.mem_of_mem_drop hmem))
  have hsplit : xs.foldl step mem = (xs.drop j).foldl step ((xs.take j).foldl step mem) := by
    rw [← List.foldl_append, List.take_append_drop]
  rw [hsplit]
  exact he.idem _

/-- The composed memory writes from the log fix the image that will be
    recovered from disk. The function is the replay fold, with no extra
    member map to maintain. -/
structure ReplayClosed (f : MemberMap → MemberMap) (mem : MemberMap) : Prop where
  fields : Overwrites f
  fixed : f mem = mem

variable {mem : MemberMap}

theorem ReplayClosed.start (mem : MemberMap) : ReplayClosed id mem :=
  ⟨Overwrites.skip, rfl⟩

/-- Each field is either left alone or replaced by a constant. Thus the
    final write to that field hides any earlier copy of the same write. -/
theorem Overwrites.absorb (hg : Overwrites g) (hf : Overwrites f) (mem : MemberMap) :
    g (f (g mem)) = g (f mem) := by
  apply GMap.ext
  intro k
  obtain ⟨a, p, ha⟩ := hf k
  obtain ⟨b, q, hb⟩ := hg k
  rw [hb, ha, hb, hb, ha]
  cases mem.lookup k with
  | none => rfl
  | some m => cases a <;> cases b <;> cases p <;> cases q <;> rfl

theorem ReplayClosed.write (h : ReplayClosed f mem) (hg : Overwrites g) :
    ReplayClosed (g ∘ f) (g mem) := by
  refine ⟨hg.comp h.fields, ?_⟩
  rw [Function.comp_apply, hg.absorb h.fields, h.fixed]

/-- Replaying a peer or attribute write on an absent member skips it. -/
theorem ReplayClosed.remove (h : ReplayClosed f mem) (i : w64) :
    ReplayClosed f (mem.delete i) := by
  refine ⟨h.fields, ?_⟩
  apply GMap.ext
  intro k
  obtain ⟨a, p, ha⟩ := h.fields k
  rw [ha]
  by_cases he : i = k
  · subst k; simp
  · rw [GMap.lookup_delete_ne _ he, ← ha, h.fixed]

/-- Promotion changes only a field that no replay write can change. -/
theorem ReplayClosed.promote (h : ReplayClosed f mem) (i : w64)
    (m : apply.MemberM) (hm : mem !! i = some m) :
    ReplayClosed f (<[i := {m with isLearner := false}]> mem) := by
  refine ⟨h.fields, ?_⟩
  apply GMap.ext
  intro k
  obtain ⟨a, p, ha⟩ := h.fields k
  rw [ha]
  by_cases he : i = k
  · subst k
    have hx := ha mem
    rw [h.fixed, hm, Option.map_some, Option.some.injEq] at hx
    rw [GMap.lookup_insert, Option.map_some]
    have heq := congrArg (fun x : apply.MemberM => {x with isLearner := false}) hx.symm
    cases a <;> cases p <;> exact congrArg some heq
  · rw [GMap.lookup_insert_ne _ _ he, ← ha, h.fixed]

/-- Reduce the freshness check at add time to the targets of individual
    writes, independently of the starting member map. -/
theorem replay_untouched {xs : List α} (i : w64)
    (h : ∀ e ∈ xs, ∀ s, (step s e) !! i = s !! i) :
    ∀ s, (xs.foldl step s) !! i = s !! i := by
  induction xs with
  | nil => intro s; rfl
  | cons e xs ih =>
    intro s
    rw [List.foldl_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), h e List.mem_cons_self]

/-- A new ID must be fresh for prior writes too. Absence at this instant
    alone would allow an old peer write to change a newly added member. -/
theorem ReplayClosed.add (h : ReplayClosed f mem) (i : w64) (m : apply.MemberM)
    (fresh : ∀ s, (f s) !! i = s !! i) :
    ReplayClosed f (<[i := m]> mem) := by
  refine ⟨h.fields, ?_⟩
  apply GMap.ext
  intro k
  by_cases he : i = k
  · subst k; exact fresh _
  obtain ⟨a, p, ha⟩ := h.fields k
  rw [ha, GMap.lookup_insert_ne _ _ he, ← ha, h.fixed]

/-- At a crash the WAL may start anywhere in the prefix. Every suffix
    fixes the recovered image, even when the suffix starts
    midway through the history of a member. -/
theorem ReplayClosed.suffix {xs : List α} (j : Nat)
    (h : ReplayClosed (fun s => xs.foldl step s) mem)
    (hw : ∀ e ∈ xs, Overwrites (fun s => step s e)) :
    (xs.drop j).foldl step mem = mem := by
  have hf : xs.foldl step mem = mem := h.fixed
  have he := replay_suffix j mem hw
  rw [hf] at he
  exact he

end Perennial.EtcdGrove.etcd_dist.MembershipWriter
