/-
The compaction keys' tracked absence (`fkKey`, `Model2.lean`; the backend-compaction stage,
2026-10-29): the batch state's operations other than a put of a compaction key keep it
(`fkAbsSt_*`), and a readers' state without the keys reads none (`rtRange_fkAbs`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.WritebackLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BatchLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

theorem dget_insert (S : Data) (n n' k : GoString) (b : BktData) :
    dget (S.insert n b) n' k = if n = n' then b.lookup k else dget S n' k := by
  unfold dget
  rw [GMap.lookup_insert_eq_iff]
  split <;> rfl

theorem fkAbsD_put {S : Data} {n k : GoString} (v : GoString) (h : fkAbsD S) (hk : ¬ fkKey n k) :
    fkAbsD (S.insert n ((bktOf S n).insert k v)) := by
  intro n' k' hf
  rw [dget_insert]
  split
  · rename_i hn
    subst hn
    rw [GMap.lookup_insert_eq_iff]
    split
    · rename_i hkk; subst hkk; exact absurd hf hk
    · rw [← dget_eq_bktOf]; exact h _ _ hf
  · exact h _ _ hf

theorem fkAbsD_delk {S : Data} {n k : GoString} (h : fkAbsD S) :
    fkAbsD (S.insert n ((bktOf S n).delete k)) := by
  intro n' k' hf
  rw [dget_insert]
  split
  · rename_i hn
    subst hn
    rw [GMap.lookup_delete_iff]
    split
    · rfl
    · rw [← dget_eq_bktOf]; exact h _ _ hf
  · exact h _ _ hf

theorem fkAbsD_create {S : Data} {n : GoString} (h : fkAbsD S) :
    fkAbsD (if S.lookup n = none then S.insert n ∅ else S) := by
  split
  · intro n' k' hf
    rw [dget_insert]
    split
    · rfl
    · exact h _ _ hf
  · exact h

theorem fkAbsD_delete {S : Data} {n : GoString} (h : fkAbsD S) : fkAbsD (S.delete n) := by
  intro n' k' hf
  unfold dget
  rw [GMap.lookup_delete_iff]
  split
  · rfl
  · exact h _ _ hf

theorem fkAbsB_empty (P : BParams) : fkAbsB P (∅ : GMap w64 (List Ent)) := by
  intro n k i _ _ e he
  simp [bkOf] at he

theorem fkAbsB_wbAdd {P : BParams} {B : GMap w64 (List Ent)} {n : GoString} {id : w64}
    {k v : GoString} (hP : P.Wf) (h : fkAbsB P B) (hid : P.BT.lookup n = some id)
    (hk : ¬ fkKey n k) : fkAbsB P (wbAdd B id (k, v)) := by
  intro n' k' i hf hi e he
  rw [bkOf_wbAdd] at he
  split at he
  · rename_i hii
    subst hii
    rcases List.mem_append.1 he with he | he
    · exact h n' k' id hf hi e he
    · rw [List.mem_singleton] at he
      subst he
      intro hkk
      have hn : n = n' := hP.1 n n' id hid hi
      subst hn
      simp only at hkk
      subst hkk
      exact hk hf
  · exact h n' k' i hf hi e he

theorem fkAbsB_wbMerge {P : BParams} {W R : GMap w64 (List Ent)} (hW : fkAbsB P W)
    (hR : fkAbsB P R) : fkAbsB P (wbMerge W R) := by
  intro n k i hf hi e he
  rcases mem_bkOf_wbMerge he with he | he
  · exact hR n k i hf hi e he
  · exact hW n k i hf hi e he

theorem fkAbsB_bksReset (P : BParams) (B : GMap w64 (List Ent)) : fkAbsB P (bksReset B) := by
  intro n k i _ _ e he
  rw [bkOf_bksResetC] at he
  cases he

theorem fkAbsB_writebackW (P : BParams) (W : WBuf) (R : RBuf) :
    fkAbsB P (writebackW W R).bks := by
  intro n k i _ _ e he
  rw [bkOf_writebackW] at he
  cases he

theorem fkInit_zero {D : Data} (h : fkInit D = 0) : fkAbsD D := by
  unfold fkInit at h
  split at h
  · assumption
  · cases h

theorem fkInit_of_abs {D : Data} (h : fkAbsD D) : fkInit D = 0 := by
  unfold fkInit
  simp [h]

/-! ## The batch state's operations -/

theorem fkAbsSt_put {P : BParams} {st : BSess} {bi : BucketInfo} {k v : GoString} (seq : Bool)
    (hP : P.Wf) (hbi : P.has bi) (hk : ¬ fkKey bi.name k) (h : fkAbsSt P st) :
    fkAbsSt P (st.put bi k v seq) := by
  obtain ⟨hrv, hS, hW⟩ := h
  refine ⟨hrv, fkAbsD_put v hS hk, ?_⟩
  unfold BSess.put
  cases seq
  · exact fkAbsB_wbAdd hP hW hbi hk
  · exact fkAbsB_wbAdd hP hW hbi hk

theorem fkAbsSt_del {P : BParams} {st : BSess} {bi : BucketInfo} {k : GoString}
    (h : fkAbsSt P st) : fkAbsSt P (st.del bi k) :=
  ⟨h.1, fkAbsD_delk h.2.1, h.2.2⟩

theorem fkAbsSt_create {P : BParams} {st : BSess} {bi : BucketInfo} (h : fkAbsSt P st) :
    fkAbsSt P (st.create bi) :=
  ⟨h.1, fkAbsD_create h.2.1, h.2.2⟩

theorem fkAbsSt_delBucket {P : BParams} {st : BSess} {bi : BucketInfo} (h : fkAbsSt P st) :
    fkAbsSt P (st.delBucket bi) :=
  ⟨h.1, fkAbsD_delete h.2.1, h.2.2⟩

theorem fkAbsSt_wb {P : BParams} {st : BSess} (h : fkAbsSt P st) : fkAbsSt P (wbSt P st) :=
  ⟨⟨h.1.1, fkAbsB_wbMerge h.2.2 h.1.2⟩, h.2.1, fkAbsB_writebackW P st.W st.R⟩

theorem fkAbsSt_commit {P : BParams} {st : BSess} {C' : Data} {tx' : Loc} {cnt' : BCnt} {Rx : RBuf}
    (h : fkAbsSt P st) (hC : C' = st.S ∨ C' = st.C) : fkAbsSt P (commitSt st C' tx' cnt' Rx) := by
  refine ⟨⟨?_, fkAbsB_bksReset P _⟩, h.2.1, h.2.2⟩
  rcases hC with rfl | rfl
  · exact h.2.1
  · exact h.1.1

theorem fkAbsSt_setHw {P : BParams} {st : BSess} (x : Bool) (h : fkAbsSt P st) :
    fkAbsSt P (st.setHw x) := h

/-! ## Reads -/

/-- A readers' state with no compaction key reads none at one: `UnsafeRange(Meta, k, nil, _)`
of a compaction key `k` returns nothing. -/
theorem rtRange_fkAbs {P : BParams} {rv : RView} {bi : BucketInfo} {kb : GoString} (lim : w64)
    (h : fkAbsRv P rv) (hbi : P.has bi) (hk : fkKey bi.name kb) :
    rtRange rv bi kb [] lim = [] := by
  have hbuf : bbRange (bkOf rv.2.bks bi.id) kb [] (rangeLimit [] lim) = [] := by
    unfold bbRange
    split
    · rfl
    · rename_i e rest hd
      simp only [↓reduceIte]
      have he : e ∈ bkOf rv.2.bks bi.id := by
        have : e ∈ (bkOf rv.2.bks bi.id).dropWhile (fun e => decide (strLt e.1 kb)) := by
          rw [hd]; exact List.mem_cons_self
        exact (List.dropWhile_sublist _).subset this
      have hne := h.2 bi.name kb bi.id hk hbi e he
      simp [hne]
  unfold rtRange
  simp only [hbuf, List.length_nil, List.append_nil]
  have hlim : rangeLimit [] lim = W64 1 := by simp [rangeLimit]
  rw [hlim]
  have h0 : ¬ (((0 : Nat) : Int) = sint.Z (W64 1)) := by decide
  simp only [h0, ↓reduceIte]
  unfold cursorRange
  simp only [↓reduceIte]
  -- no entry of the committed bucket has the key
  have hnone : ∀ e ∈ bktEnts (bktOf rv.1 bi.name), e.1 ≠ kb := by
    intro e he hek
    have hm : e ∈ (bktOf rv.1 bi.name).toList := List.mem_mergeSort.1 he
    have hl : (bktOf rv.1 bi.name).lookup e.1 = some e.2 := (GMap.mem_toList _ _ _).1 hm
    rw [hek, ← dget_eq_bktOf, h.1 bi.name kb hk] at hl
    cases hl
  generalize hr : (bktEnts (bktOf rv.1 bi.name)).drop _ = rest
  have hsub : ∀ e ∈ rest, e.1 ≠ kb := by
    intro e he
    rw [← hr] at he
    exact hnone e (List.mem_of_mem_drop he)
  cases rest with
  | nil => rfl
  | cons e rest =>
    simp [List.takeWhile, hsub e List.mem_cons_self]

/-! ## Well-formed entries (question 4, 2026-10-29; generic since the backend-model predicate
stage, 2026-12-05) -/

theorem entWfB_empty (P : BParams) (E : GoString → GoString → GoString → Prop)
    {B : GMap w64 (List Ent)} (hB : ∀ i, bkOf B i = []) : entWfB P E B := by
  intro n i _ e he
  rw [hB] at he; cases he

theorem entWfD_put {E : GoString → GoString → GoString → Prop} {S : Data} {n k : GoString}
    (v : GoString) (h : entWfD E S) (hv : E n k v) :
    entWfD E (S.insert n ((bktOf S n).insert k v)) := by
  intro n' k' v' hl
  rw [dget_insert] at hl
  split at hl
  · rename_i hn
    subst hn
    rw [GMap.lookup_insert_eq_iff] at hl
    split at hl
    · rename_i hkk; subst hkk; cases hl; exact hv
    · rw [← dget_eq_bktOf] at hl; exact h _ _ _ hl
  · exact h _ _ _ hl

theorem entWfD_delk {E : GoString → GoString → GoString → Prop} {S : Data} {n k : GoString}
    (h : entWfD E S) : entWfD E (S.insert n ((bktOf S n).delete k)) := by
  intro n' k' v' hl
  rw [dget_insert] at hl
  split at hl
  · rename_i hn
    subst hn
    rw [GMap.lookup_delete_iff] at hl
    split at hl
    · cases hl
    · rw [← dget_eq_bktOf] at hl; exact h _ _ _ hl
  · exact h _ _ _ hl

theorem entWfD_create {E : GoString → GoString → GoString → Prop} {S : Data} {n : GoString}
    (h : entWfD E S) : entWfD E (if S.lookup n = none then S.insert n ∅ else S) := by
  split
  · intro n' k' v' hl
    rw [dget_insert] at hl
    split at hl
    · simp at hl
    · exact h _ _ _ hl
  · exact h

theorem entWfD_delete {E : GoString → GoString → GoString → Prop} {S : Data} {n : GoString}
    (h : entWfD E S) : entWfD E (S.delete n) := by
  intro n' k' v' hl
  unfold dget at hl
  rw [GMap.lookup_delete_iff] at hl
  split at hl
  · cases hl
  · exact h _ _ _ hl

theorem entWfB_wbAdd {P : BParams} {E : GoString → GoString → GoString → Prop}
    {B : GMap w64 (List Ent)} {n : GoString} {id : w64} {k v : GoString} (hP : P.Wf)
    (h : entWfB P E B) (hid : P.BT.lookup n = some id) (hv : E n k v) :
    entWfB P E (wbAdd B id (k, v)) := by
  intro n' i hi e he
  rw [bkOf_wbAdd] at he
  split at he
  · rename_i hii
    subst hii
    rcases List.mem_append.1 he with he | he
    · exact h n' id hi e he
    · rw [List.mem_singleton] at he
      subst he
      have hn : n = n' := hP.1 n n' id hid hi
      subst hn
      exact hv
  · exact h n' i hi e he

theorem entWfB_wbMerge {P : BParams} {E : GoString → GoString → GoString → Prop}
    {W R : GMap w64 (List Ent)} (hW : entWfB P E W) (hR : entWfB P E R) :
    entWfB P E (wbMerge W R) := by
  intro n i hi e he
  rcases mem_bkOf_wbMerge he with he | he
  · exact hR n i hi e he
  · exact hW n i hi e he

theorem entWfSt_put {P : BParams} {E : GoString → GoString → GoString → Prop} {st : BSess}
    {bi : BucketInfo} {k v : GoString} (seq : Bool) (hP : P.Wf) (hbi : P.has bi)
    (hv : E bi.name k v) (h : entWfSt P E st) : entWfSt P E (st.put bi k v seq) := by
  obtain ⟨hrv, hS, hW⟩ := h
  refine ⟨hrv, entWfD_put v hS hv, ?_⟩
  unfold BSess.put
  cases seq
  · exact entWfB_wbAdd hP hW hbi hv
  · exact entWfB_wbAdd hP hW hbi hv

theorem entWfSt_del {P : BParams} {E : GoString → GoString → GoString → Prop} {st : BSess}
    {bi : BucketInfo} {k : GoString} (h : entWfSt P E st) : entWfSt P E (st.del bi k) :=
  ⟨h.1, entWfD_delk h.2.1, h.2.2⟩

theorem entWfSt_create {P : BParams} {E : GoString → GoString → GoString → Prop} {st : BSess}
    {bi : BucketInfo} (h : entWfSt P E st) : entWfSt P E (st.create bi) :=
  ⟨h.1, entWfD_create h.2.1, h.2.2⟩

theorem entWfSt_delBucket {P : BParams} {E : GoString → GoString → GoString → Prop} {st : BSess}
    {bi : BucketInfo} (h : entWfSt P E st) : entWfSt P E (st.delBucket bi) :=
  ⟨h.1, entWfD_delete h.2.1, h.2.2⟩

theorem entWfSt_wb {P : BParams} {E : GoString → GoString → GoString → Prop} {st : BSess}
    (h : entWfSt P E st) : entWfSt P E (wbSt P st) :=
  ⟨⟨h.1.1, entWfB_wbMerge h.2.2 h.1.2⟩, h.2.1,
    entWfB_empty P E (fun i => bkOf_writebackW st.W st.R i)⟩

theorem entWfSt_commit {P : BParams} {E : GoString → GoString → GoString → Prop} {st : BSess}
    {C' : Data} {tx' : Loc} {cnt' : BCnt} {Rx : RBuf} (hC : C' = st.S ∨ C' = st.C) (h : entWfSt P E st) :
    entWfSt P E (commitSt st C' tx' cnt' Rx) := by
  refine ⟨⟨?_, entWfB_empty P E (bkOf_bksResetC _)⟩, h.2.1, h.2.2⟩
  rcases hC with rfl | rfl
  · exact h.2.1
  · exact h.1.1

theorem entWfSt_init {P : BParams} {E : GoString → GoString → GoString → Prop} {D : Data}
    {st : BSess} (hC : st.C = D) (hS : st.S = D) (hR : st.R.bks = ∅) (hW : st.W.bks = ∅)
    (hD : entWfD E D) : entWfSt P E st := by
  have hb : ∀ i, bkOf (∅ : GMap w64 (List Ent)) i = [] := fun i => by simp [bkOf]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hC]; exact hD
  · rw [hR]; exact entWfB_empty P E hb
  · rw [hS]; exact hD
  · rw [hW]; exact entWfB_empty P E hb

/-- Data with no compaction key and only well-formed safe-range keys is well formed (`fkEnt`). -/
theorem fkWfD_of_abs (P : BParams) {D : Data} (h : fkAbsD D)
    (hs : ∀ n k v, P.SB n = true → dget D n k = some v → P.KV k) : fkWfD P D := by
  intro n k v hv
  refine ⟨fun hf => ?_, fun hsb => hs n k v hsb hv⟩
  rw [h n k hf] at hv; cases hv

/-- A well-formed entry of a put that is not of a compaction key. -/
theorem fkEnt_of {P : BParams} {n k v : GoString} (hk : ¬ fkKey n k)
    (hkv : P.SB n = true → P.KV k) : fkEnt P n k v :=
  ⟨fun hf => absurd hf hk, hkv⟩

/-! ## The flag and the bits together: `fkOk` -/

theorem fkOk_put {P : BParams} {st : BSess} {bi : BucketInfo} {k v : GoString} (seq : Bool)
    (hP : P.Wf) (hbi : P.has bi) (hk : ¬ fkKey bi.name k)
    (hkv : P.SB bi.name = true → P.KV k) (hhv : P.hvk bi.name k = true → P.HV k v)
    (f : Nat) (w : Bool × Bool) (h : fkOk P f w st) : fkOk P f w (st.put bi k v seq) :=
  ⟨fun h0 => fkAbsSt_put seq hP hbi hk (h.1 h0),
   fun hw => entWfSt_put seq hP hbi (fkEnt_of hk hkv) (h.2.1 hw),
   fun hw => entWfSt_put seq hP hbi hhv (h.2.2 hw)⟩

/-- A put of a compaction key, of a well-formed value: the flag raised to at least `1`. -/
theorem fkOk_putFk {P : BParams} {st : BSess} {bi : BucketInfo} {k v : GoString} (seq : Bool)
    (hP : P.Wf) (hbi : P.has bi) (hv : P.FV v)
    (hkv : P.SB bi.name = true → P.KV k) (hhv : P.hvk bi.name k = true → P.HV k v)
    (f : Nat) (w : Bool × Bool) (h : fkOk P f w st) :
    fkOk P (max f 1) w (st.put bi k v seq) :=
  ⟨fun h0 => absurd h0 (by have := Nat.le_max_right f 1; omega),
   fun hw => entWfSt_put seq hP hbi ⟨fun _ => hv, hkv⟩ (h.2.1 hw),
   fun hw => entWfSt_put seq hP hbi hhv (h.2.2 hw)⟩

theorem fkOk_del {P : BParams} {st : BSess} {bi : BucketInfo} {k : GoString} (f : Nat)
    (w : Bool × Bool) (h : fkOk P f w st) : fkOk P f w (st.del bi k) :=
  ⟨fun h0 => fkAbsSt_del (h.1 h0), fun hw => entWfSt_del (h.2.1 hw),
   fun hw => entWfSt_del (h.2.2 hw)⟩

theorem fkOk_create {P : BParams} {st : BSess} {bi : BucketInfo} (f : Nat) (w : Bool × Bool)
    (h : fkOk P f w st) : fkOk P f w (st.create bi) :=
  ⟨fun h0 => fkAbsSt_create (h.1 h0), fun hw => entWfSt_create (h.2.1 hw),
   fun hw => entWfSt_create (h.2.2 hw)⟩

theorem fkOk_delBucket {P : BParams} {st : BSess} {bi : BucketInfo} (f : Nat) (w : Bool × Bool)
    (h : fkOk P f w st) : fkOk P f w (st.delBucket bi) :=
  ⟨fun h0 => fkAbsSt_delBucket (h.1 h0), fun hw => entWfSt_delBucket (h.2.1 hw),
   fun hw => entWfSt_delBucket (h.2.2 hw)⟩

theorem fkOk_wb {P : BParams} {st : BSess} (f : Nat) (w : Bool × Bool) (h : fkOk P f w st) :
    fkOk P f w (wbSt P st) :=
  ⟨fun h0 => fkAbsSt_wb (h.1 h0), fun hw => entWfSt_wb (h.2.1 hw),
   fun hw => entWfSt_wb (h.2.2 hw)⟩

theorem fkOk_commit {P : BParams} {st : BSess} {C' : Data} {tx' : Loc} {cnt' : BCnt} {Rx : RBuf}
    (hC : C' = st.S ∨ C' = st.C) (f : Nat) (w : Bool × Bool) (h : fkOk P f w st) :
    fkOk P f w (commitSt st C' tx' cnt' Rx) :=
  ⟨fun h0 => fkAbsSt_commit (h.1 h0) hC, fun hw => entWfSt_commit hC (h.2.1 hw),
   fun hw => entWfSt_commit hC (h.2.2 hw)⟩

theorem fkOk_setHw {P : BParams} {st : BSess} (x : Bool) (f : Nat) (w : Bool × Bool)
    (h : fkOk P f w st) : fkOk P f w (st.setHw x) := h

/-- The readers' state of a batch state (its committed data and read buffer). -/
theorem fkOkRv_of {P : BParams} {st : BSess} {f : Nat} {w : Bool × Bool} (h : fkOk P f w st) :
    fkOkRv P f w (st.C, st.R) :=
  ⟨fun h0 => (h.1 h0).1, fun hw => (h.2.1 hw).1, fun hw => (h.2.2 hw).1⟩

theorem fkInit_wf {P : BParams} {D : Data} (h : fkWInit P D = true) : fkWfD P D := by
  unfold fkWInit at h
  simpa using h

theorem hvInit_wf {P : BParams} {D : Data} (h : hvWInit P D = true) : hvWfD P D := by
  unfold hvWInit at h
  simpa using h

/-- The initial state's facts: committed data and writer's contents `D`, empty buffers. -/
theorem fkOk_init {P : BParams} {D : Data} {st : BSess} (hC : st.C = D) (hS : st.S = D)
    (hR : st.R.bks = ∅) (hW : st.W.bks = ∅) :
    fkOk P (fkInit D) (fkWInit P D, hvWInit P D) st := by
  refine ⟨fun h0 => ?_, fun hw => entWfSt_init hC hS hR hW (fkInit_wf hw),
    fun hw => entWfSt_init hC hS hR hW (hvInit_wf hw)⟩
  have hD := fkInit_zero h0
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hC]; exact hD
  · rw [hR]; exact fkAbsB_empty P
  · rw [hS]; exact hD
  · rw [hW]; exact fkAbsB_empty P

/-- A readers' state whose entries satisfy `E` reads values satisfying it (`vOf`). -/
theorem entWfRv_vOf {P : BParams} {E : GoString → GoString → GoString → Prop} {rv : RView}
    {bi : BucketInfo} {kb v : GoString} (h : entWfRv P E rv) (hbi : P.has bi)
    (hv : vOf P rv bi.name kb = some v) : E bi.name kb v := by
  unfold vOf ovB at hv
  unfold BParams.has at hbi
  rw [hbi] at hv
  simp only [Option.bind_some] at hv
  cases hl : lastVal (bkOf rv.2.bks bi.id) kb with
  | some v' =>
    rw [hl] at hv
    simp only [Option.some_or] at hv
    cases hv
    unfold lastVal at hl
    cases hf : (bkOf rv.2.bks bi.id).reverse.find? (fun e => decide (e.1 = kb)) with
    | none => rw [hf] at hl; cases hl
    | some e =>
      rw [hf] at hl
      simp only [Option.map_some] at hl
      cases hl
      have hm := List.mem_of_find?_eq_some hf
      have he : e.1 = kb := by simpa using List.find?_some hf
      have := h.2 bi.name bi.id hbi e (List.mem_reverse.1 hm)
      rw [he] at this
      exact this
  | none =>
    rw [hl] at hv
    simp only [Option.none_or] at hv
    exact h.1 bi.name kb v hv

/-- **A read transaction's walk visits entries of its state** (`rtForEach`): bbolt's, or the read
buffer's. -/
theorem rtForEach_mem {rv : RView} {bi : BucketInfo} {e : Ent} (he : e ∈ rtForEach rv bi) :
    dget rv.1 bi.name e.1 = some e.2 ∨ e ∈ bkOf rv.2.bks bi.id := by
  unfold rtForEach at he
  rcases List.mem_append.1 he with he | he
  · left
    have hm : e ∈ (bktOf rv.1 bi.name).toList := List.mem_mergeSort.1 (List.mem_filter.1 he).1
    have hl : (bktOf rv.1 bi.name).lookup e.1 = some e.2 := (GMap.mem_toList _ _ _).1 hm
    rw [← dget_eq_bktOf] at hl
    exact hl
  · right; exact he

/-- A readers' state whose entries satisfy `E` walks entries satisfying it (the backend-model
predicate stage, 2026-12-05). -/
theorem entWfRv_rtForEach {P : BParams} {E : GoString → GoString → GoString → Prop} {rv : RView}
    {bi : BucketInfo} (h : entWfRv P E rv) (hbi : P.has bi) :
    ∀ e ∈ rtForEach rv bi, E bi.name e.1 e.2 := by
  intro e he
  rcases rtForEach_mem he with hd | hb
  · exact h.1 _ _ _ hd
  · exact h.2 bi.name bi.id hbi e hb

/-- A well-formed readers' state's value at a compaction key is well formed. -/
theorem fkWfRv_vOf {P : BParams} {rv : RView} {bi : BucketInfo} {kb v : GoString}
    (h : fkWfRv P rv) (hbi : P.has bi) (hk : fkKey bi.name kb)
    (hv : vOf P rv bi.name kb = some v) : P.FV v :=
  (entWfRv_vOf h hbi hv).1 hk

/-- A readers' state with well-formed hook values reads a well-formed value at a hook's own key
(2026-12-05). -/
theorem hvWfRv_vOf {P : BParams} {rv : RView} {bi : BucketInfo} {kb v : GoString}
    (h : hvWfRv P rv) (hbi : P.has bi) (hk : P.hk bi.name kb = true)
    (hv : vOf P rv bi.name kb = some v) : P.HV kb v :=
  entWfRv_vOf h hbi hv (BParams.hvk_of_hk hk)

/-- Well-formed data's value at a value-checked key is well formed (#102 item 11, 2026-12-22). -/
theorem hvWfD_dget {P : BParams} {D : Data} {n k v : GoString} (h : hvWfD P D) (hk : P.hvk n k = true)
    (hv : dget D n k = some v) : P.HV k v := h n k v hv hk

/-- A readers' state over the data `D` with an empty buffer (a snapshot's): `D` is well formed. -/
theorem hvWfRv_data {P : BParams} {rv : RView} (h : hvWfRv P rv) : hvWfD P rv.1 := h.1

/-- The same at any value-checked key (`P.hvk`; #102 item 11, 2026-12-22). -/
theorem hvWfRv_vOf_hvk {P : BParams} {rv : RView} {bi : BucketInfo} {kb v : GoString}
    (h : hvWfRv P rv) (hbi : P.has bi) (hk : P.hvk bi.name kb = true)
    (hv : vOf P rv bi.name kb = some v) : P.HV kb v :=
  entWfRv_vOf h hbi hv hk

/-! ## The compaction keys' values at the open (`fkOkG`; M2 storage plan, items 27/29) -/

theorem fkValD_put {S : Data} {n k : GoString} {v : FkVals} (x : GoString) (h : fkValD v S)
    (hk : ¬ fkKey n k) : fkValD v (S.insert n ((bktOf S n).insert k x)) := by
  intro n' k' hf
  rw [dget_insert]
  split
  · rename_i hn
    subst hn
    rw [GMap.lookup_insert_eq_iff]
    split
    · rename_i hkk; subst hkk; exact absurd hf hk
    · rw [← dget_eq_bktOf]; exact h _ _ hf
  · exact h _ _ hf

theorem fkValD_delk {S : Data} {n k : GoString} {v : FkVals} (h : fkValD v S) (hk : ¬ fkKey n k) :
    fkValD v (S.insert n ((bktOf S n).delete k)) := by
  intro n' k' hf
  rw [dget_insert]
  split
  · rename_i hn
    subst hn
    rw [GMap.lookup_delete_iff]
    split
    · rename_i hkk; subst hkk; exact absurd hf hk
    · rw [← dget_eq_bktOf]; exact h _ _ hf
  · exact h _ _ hf

theorem fkValD_create {S : Data} {n : GoString} {v : FkVals} (h : fkValD v S) :
    fkValD v (if S.lookup n = none then S.insert n ∅ else S) := by
  split
  · rename_i hnone
    intro n' k' hf
    rw [dget_insert]
    split
    · rename_i hn
      subst hn
      have h0 := h _ _ hf
      unfold dget at h0
      rw [hnone] at h0
      rw [← h0]
      rfl
    · exact h _ _ hf
  · exact h

theorem fkValD_delete {S : Data} {n : GoString} {v : FkVals} (h : fkValD v S)
    (hn : ∀ k, ¬ fkKey n k) : fkValD v (S.delete n) := by
  intro n' k' hf
  unfold dget
  rw [GMap.lookup_delete_iff]
  split
  · rename_i hnn; subst hnn; exact absurd hf (hn k')
  · exact h _ _ hf

/-- bbolt's data holds its own compaction-key values. -/
theorem fkValD_fkVals (D : Data) : fkValD (fkVals D) D := by
  intro n k hf
  obtain ⟨rfl, hk⟩ := hf
  unfold fkAt fkVals
  rcases hk with rfl | rfl
  · simp only; split
    · rename_i h; exact absurd h (by decide)
    · rfl
  · simp

/-- Data holding `v` at the compaction keys has `v` as its compaction-key values. -/
theorem fkVals_of_fkValD {v : FkVals} {D : Data} (h : fkValD v D) : fkVals D = v := by
  have h1 := h go!"meta" go!"finishedCompactRev" ⟨rfl, Or.inr rfl⟩
  have h2 := h go!"meta" go!"scheduledCompactRev" ⟨rfl, Or.inl rfl⟩
  unfold fkAt at h1 h2
  unfold fkVals
  rw [h1, h2]
  simp only [↓reduceIte]
  split
  · rename_i hh; exact absurd hh (by decide)
  · rfl

/-! ### The compaction keys' values in the writer's contents (the user's decision, 2026-11-04,
round 16's F1: the batch lock's and the client's halves, `fkdOwn`): every operation but a put of a
compaction key keeps them -/

theorem fkVals_put {st : BSess} {bi : BucketInfo} {k x : GoString} (seq : Bool)
    (hk : ¬ fkKey bi.name k) : fkVals (st.put bi k x seq).S = fkVals st.S :=
  fkVals_of_fkValD (fkValD_put x (fkValD_fkVals st.S) hk)

theorem fkVals_del {st : BSess} {bi : BucketInfo} {k : GoString} (hk : ¬ fkKey bi.name k) :
    fkVals (st.del bi k).S = fkVals st.S :=
  fkVals_of_fkValD (fkValD_delk (fkValD_fkVals st.S) hk)

theorem fkVals_create {st : BSess} {bi : BucketInfo} :
    fkVals (st.create bi).S = fkVals st.S :=
  fkVals_of_fkValD (fkValD_create (fkValD_fkVals st.S))

theorem fkVals_delBucket {st : BSess} {bi : BucketInfo} (hn : ∀ k, ¬ fkKey bi.name k) :
    fkVals (st.delBucket bi).S = fkVals st.S :=
  fkVals_of_fkValD (fkValD_delete (fkValD_fkVals st.S) hn)

/-- A readers' state holding `v` at the compaction keys reads `v` at one. -/
theorem vOf_fkVal {P : BParams} {rv : RView} {v : FkVals} {bi : BucketInfo} {kb : GoString}
    (h : fkValRv P v rv) (hbi : P.has bi) (hk : fkKey bi.name kb) :
    vOf P rv bi.name kb = fkAt v kb := by
  unfold vOf ovB
  unfold BParams.has at hbi
  rw [hbi]
  simp only [Option.bind_some]
  have hl : lastVal (bkOf rv.2.bks bi.id) kb = none := by
    unfold lastVal
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro e he
    have := h.2 bi.name kb bi.id hk hbi e (List.mem_reverse.1 he)
    simpa using this
  rw [hl, Option.none_or]
  exact h.1 _ _ hk

theorem fkValSt_put {P : BParams} {st : BSess} {bi : BucketInfo} {k x : GoString} {v : FkVals}
    (seq : Bool) (hP : P.Wf) (hbi : P.has bi) (hk : ¬ fkKey bi.name k) (h : fkValSt P v st) :
    fkValSt P v (st.put bi k x seq) := by
  obtain ⟨hC, hR, hS, hW⟩ := h
  refine ⟨hC, hR, fkValD_put x hS hk, ?_⟩
  unfold BSess.put
  cases seq
  · exact fkAbsB_wbAdd hP hW hbi hk
  · exact fkAbsB_wbAdd hP hW hbi hk

theorem fkValSt_del {P : BParams} {st : BSess} {bi : BucketInfo} {k : GoString} {v : FkVals}
    (hk : ¬ fkKey bi.name k) (h : fkValSt P v st) : fkValSt P v (st.del bi k) :=
  ⟨h.1, h.2.1, fkValD_delk h.2.2.1 hk, h.2.2.2⟩

theorem fkValSt_create {P : BParams} {st : BSess} {bi : BucketInfo} {v : FkVals}
    (h : fkValSt P v st) : fkValSt P v (st.create bi) :=
  ⟨h.1, h.2.1, fkValD_create h.2.2.1, h.2.2.2⟩

theorem fkValSt_delBucket {P : BParams} {st : BSess} {bi : BucketInfo} {v : FkVals}
    (hn : ∀ k, ¬ fkKey bi.name k) (h : fkValSt P v st) : fkValSt P v (st.delBucket bi) :=
  ⟨h.1, h.2.1, fkValD_delete h.2.2.1 hn, h.2.2.2⟩

theorem fkValSt_wb {P : BParams} {st : BSess} {v : FkVals} (h : fkValSt P v st) :
    fkValSt P v (wbSt P st) :=
  ⟨h.1, fkAbsB_wbMerge h.2.2.2 h.2.1, h.2.2.1, fkAbsB_writebackW P st.W st.R⟩

theorem fkValSt_commit {P : BParams} {st : BSess} {C' : Data} {tx' : Loc} {cnt' : BCnt} {Rx : RBuf}
    {v : FkVals} (h : fkValSt P v st) (hC : C' = st.S ∨ C' = st.C) :
    fkValSt P v (commitSt st C' tx' cnt' Rx) := by
  refine ⟨?_, fkAbsB_bksReset P _, h.2.2.1, h.2.2.2⟩
  rcases hC with rfl | rfl
  · exact h.2.2.1
  · exact h.1

theorem fkOkG_put {P : BParams} {st : BSess} {bi : BucketInfo} {k v : GoString} (seq : Bool)
    (hP : P.Wf) (hbi : P.has bi) (hk : ¬ fkKey bi.name k)
    (hkv : P.SB bi.name = true → P.KV k) (hhv : P.hvk bi.name k = true → P.HV k v) (f : Nat)
    (g : FkG) (h : fkOkG P f g st) : fkOkG P f g (st.put bi k v seq) :=
  ⟨fkOk_put seq hP hbi hk hkv hhv f g.1 h.1, h.2.1,
   fun he => fkValSt_put seq hP hbi hk (h.2.2 he)⟩

/-- A put of a compaction key, of a well-formed value: the flag raised by one, past the open's
value, so the records clause no longer applies. -/
theorem fkOkG_putFk {P : BParams} {st : BSess} {bi : BucketInfo} {k v : GoString} (seq : Bool)
    (hP : P.Wf) (hbi : P.has bi) (hv : P.FV v)
    (hkv : P.SB bi.name = true → P.KV k) (hhv : P.hvk bi.name k = true → P.HV k v) (f : Nat)
    (g : FkG) (h : fkOkG P f g st) :
    fkOkG P (f + 1) g (st.put bi k v seq) := by
  have h1 := fkOk_putFk seq hP hbi hv hkv hhv f g.1 h.1
  refine ⟨⟨fun h0 => absurd h0 (by omega), h1.2.1, h1.2.2⟩, ⟨by have := h.2.1.1; omega, h.2.1.2⟩,
    fun he => absurd he (by have := h.2.1.1; omega)⟩

theorem fkOkG_del {P : BParams} {st : BSess} {bi : BucketInfo} {k : GoString}
    (hk : ¬ fkKey bi.name k) (f : Nat) (g : FkG) (h : fkOkG P f g st) :
    fkOkG P f g (st.del bi k) :=
  ⟨fkOk_del f g.1 h.1, h.2.1, fun he => fkValSt_del hk (h.2.2 he)⟩

theorem fkOkG_create {P : BParams} {st : BSess} {bi : BucketInfo} (f : Nat) (g : FkG)
    (h : fkOkG P f g st) : fkOkG P f g (st.create bi) :=
  ⟨fkOk_create f g.1 h.1, h.2.1, fun he => fkValSt_create (h.2.2 he)⟩

theorem fkOkG_delBucket {P : BParams} {st : BSess} {bi : BucketInfo}
    (hn : ∀ k, ¬ fkKey bi.name k) (f : Nat) (g : FkG) (h : fkOkG P f g st) :
    fkOkG P f g (st.delBucket bi) :=
  ⟨fkOk_delBucket f g.1 h.1, h.2.1, fun he => fkValSt_delBucket hn (h.2.2 he)⟩

theorem fkOkG_wb {P : BParams} {st : BSess} (f : Nat) (g : FkG) (h : fkOkG P f g st) :
    fkOkG P f g (wbSt P st) :=
  ⟨fkOk_wb f g.1 h.1, h.2.1, fun he => fkValSt_wb (h.2.2 he)⟩

theorem fkOkG_commit {P : BParams} {st : BSess} {C' : Data} {tx' : Loc} {cnt' : BCnt} {Rx : RBuf}
    (hC : C' = st.S ∨ C' = st.C) (f : Nat) (g : FkG) (h : fkOkG P f g st) :
    fkOkG P f g (commitSt st C' tx' cnt' Rx) :=
  ⟨fkOk_commit hC f g.1 h.1, h.2.1, fun he => fkValSt_commit (h.2.2 he) hC⟩

theorem fkOkG_setHw {P : BParams} {st : BSess} (x : Bool) (f : Nat) (g : FkG)
    (h : fkOkG P f g st) : fkOkG P f g (st.setHw x) := h

/-- (backend-snapshot B4, 2026-11-21) A readers' state's facts at the compaction keys hold of the same
committed data with an empty read buffer, at any version: every fact reads the buffer's entries only (and
an empty buffer has none). What a snapshot, whose read transaction has no buffer, takes of a commit's. -/
theorem fkOkRvG_empty {P : BParams} {f : Nat} {g : FkG} {C : Data} {R : RBuf} (v : w64)
    (h : fkOkRvG P f g (C, R)) : fkOkRvG P f g (C, ⟨∅, v⟩) := by
  have hb : ∀ i, bkOf (∅ : GMap w64 (List Ent)) i = [] := fun i => by simp [bkOf]
  refine ⟨⟨fun h0 => ⟨(h.1.1 h0).1, fun n k i _ _ e he => by simp [hb] at he⟩,
    fun hw => ⟨(h.1.2.1 hw).1, entWfB_empty P _ hb⟩,
    fun hw => ⟨(h.1.2.2 hw).1, entWfB_empty P _ hb⟩⟩, fun hle => ⟨(h.2 hle).1,
    fun n k i _ _ e he => by simp [hb] at he⟩⟩

/-- The readers' state of a batch state: at a flag not past the open's value, it is the open's. -/
theorem fkOkRvG_of {P : BParams} {st : BSess} {f : Nat} {g : FkG} (h : fkOkG P f g st) :
    fkOkRvG P f g (st.C, st.R) :=
  ⟨fkOkRv_of h.1, fun hle => by
    have he : f = g.2.1 := by have := h.2.1; omega
    exact ⟨(h.2.2 he).1, (h.2.2 he).2.1⟩⟩

/-- The initial state's facts at the open's ghost value. -/
theorem fkOkG_init {P : BParams} {D : Data} {st : BSess} (hC : st.C = D) (hS : st.S = D)
    (hR : st.R.bks = ∅) (hW : st.W.bks = ∅) (hV : P.VK = true → hvWfD P D) :
    fkOkG P (fkInit D) ((fkWInit P D, hvWInit P D), fkInit D, fkVals D) st := by
  have hb : P.VK = true → hvWInit P D = true := fun h => by
    unfold hvWInit; classical exact decide_eq_true (hV h)
  refine ⟨fkOk_init hC hS hR hW, ⟨Nat.le_refl _, hb⟩, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hC]; exact fkValD_fkVals D
  · rw [hR]; exact fkAbsB_empty P
  · rw [hS]; exact fkValD_fkVals D
  · rw [hW]; exact fkAbsB_empty P

/-! ## The open-value keys' values at the open (`okOkG`; claim tie step 4, G1(a), ledger 2026-12-08)

As the compaction keys' (`fkValD_*`, `fkOkG_*`), for the open-value keys `P.ok`. -/

theorem okValD_put {P : BParams} {S : Data} {n k : GoString} {d : OkVals} (x : GoString)
    (h : okValD P d S) (hk : P.ok n k = false) : okValD P d (S.insert n ((bktOf S n).insert k x)) := by
  intro n' k' hf
  rw [dget_insert]
  split
  · rename_i hn
    subst hn
    rw [GMap.lookup_insert_eq_iff]
    split
    · rename_i hkk; subst hkk; rw [hk] at hf; cases hf
    · rw [← dget_eq_bktOf]; exact h _ _ hf
  · exact h _ _ hf

theorem okValD_delk {P : BParams} {S : Data} {n k : GoString} {d : OkVals} (h : okValD P d S)
    (hk : P.ok n k = false) : okValD P d (S.insert n ((bktOf S n).delete k)) := by
  intro n' k' hf
  rw [dget_insert]
  split
  · rename_i hn
    subst hn
    rw [GMap.lookup_delete_iff]
    split
    · rename_i hkk; subst hkk; rw [hk] at hf; cases hf
    · rw [← dget_eq_bktOf]; exact h _ _ hf
  · exact h _ _ hf

theorem okValD_create {P : BParams} {S : Data} {n : GoString} {d : OkVals} (h : okValD P d S) :
    okValD P d (if S.lookup n = none then S.insert n ∅ else S) := by
  split
  · rename_i hnone
    intro n' k' hf
    rw [dget_insert]
    split
    · rename_i hn
      subst hn
      have h0 := h _ _ hf
      unfold dget at h0
      rw [hnone] at h0
      rw [← h0]
      rfl
    · exact h _ _ hf
  · exact h

theorem okValD_delete {P : BParams} {S : Data} {n : GoString} {d : OkVals} (h : okValD P d S)
    (hn : ∀ k, P.ok n k = false) : okValD P d (S.delete n) := by
  intro n' k' hf
  unfold dget
  rw [GMap.lookup_delete_iff]
  split
  · rename_i hnn; subst hnn; rw [hn k'] at hf; cases hf
  · exact h _ _ hf

theorem okValD_okData (P : BParams) (D : Data) : okValD P (okData P D) D := by
  intro n k hk
  rw [okData_lookup, if_pos hk]

theorem okAbsB_empty (P : BParams) : okAbsB P (∅ : GMap w64 (List Ent)) := by
  intro n k i _ _ e he
  simp [bkOf] at he

theorem okAbsB_wbAdd {P : BParams} {B : GMap w64 (List Ent)} {n : GoString} {id : w64}
    {k v : GoString} (hP : P.Wf) (h : okAbsB P B) (hid : P.BT.lookup n = some id)
    (hk : P.ok n k = false) : okAbsB P (wbAdd B id (k, v)) := by
  intro n' k' i hf hi e he
  rw [bkOf_wbAdd] at he
  split at he
  · rename_i hii
    subst hii
    rcases List.mem_append.1 he with he | he
    · exact h n' k' id hf hi e he
    · rw [List.mem_singleton] at he
      subst he
      intro hkk
      have hn : n = n' := hP.1 n n' id hid hi
      subst hn
      simp only at hkk
      subst hkk
      rw [hk] at hf; cases hf
  · exact h n' k' i hf hi e he

theorem okAbsB_wbMerge {P : BParams} {W R : GMap w64 (List Ent)} (hW : okAbsB P W)
    (hR : okAbsB P R) : okAbsB P (wbMerge W R) := by
  intro n k i hf hi e he
  rcases mem_bkOf_wbMerge he with he | he
  · exact hR n k i hf hi e he
  · exact hW n k i hf hi e he

theorem okAbsB_bksReset (P : BParams) (B : GMap w64 (List Ent)) : okAbsB P (bksReset B) := by
  intro n k i _ _ e he
  rw [bkOf_bksResetC] at he
  cases he

theorem okAbsB_writebackW (P : BParams) (W : WBuf) (R : RBuf) :
    okAbsB P (writebackW W R).bks := by
  intro n k i _ _ e he
  rw [bkOf_writebackW] at he
  cases he

theorem okValSt_put {P : BParams} {st : BSess} {bi : BucketInfo} {k x : GoString} {d : OkVals} {cl : Bool}
    (seq : Bool) (hP : P.Wf) (hbi : P.has bi) (hk : P.ok bi.name k = false)
    (h : okValSt P d st) : okValSt P d (st.put bi k x seq cl) := by
  obtain ⟨hC, hR, hS, hW⟩ := h
  refine ⟨hC, hR, okValD_put x hS hk, ?_⟩
  unfold BSess.put
  cases seq
  · exact okAbsB_wbAdd hP hW hbi hk
  · exact okAbsB_wbAdd hP hW hbi hk

theorem okValSt_del {P : BParams} {st : BSess} {bi : BucketInfo} {k : GoString} {d : OkVals} {cl : Bool}
    (hk : P.hk bi.name k = false) (h : okValSt P d st) : okValSt P d (st.del bi k cl) :=
  ⟨h.1, h.2.1, okValD_delk h.2.2.1 (BParams.ok_of_hk hk), h.2.2.2⟩

theorem okValSt_create {P : BParams} {st : BSess} {bi : BucketInfo} {d : OkVals}
    (h : okValSt P d st) : okValSt P d (st.create bi) :=
  ⟨h.1, h.2.1, okValD_create h.2.2.1, h.2.2.2⟩

theorem okValSt_delBucket {P : BParams} {st : BSess} {bi : BucketInfo} {d : OkVals} {cl : Bool}
    (hn : ∀ k, P.hk bi.name k = false) (h : okValSt P d st) : okValSt P d (st.delBucket bi cl) :=
  ⟨h.1, h.2.1, okValD_delete h.2.2.1 (fun k => BParams.ok_of_hk (hn k)), h.2.2.2⟩

theorem okValSt_wb {P : BParams} {st : BSess} {d : OkVals} (h : okValSt P d st) :
    okValSt P d (wbSt P st) :=
  ⟨h.1, okAbsB_wbMerge h.2.2.2 h.2.1, h.2.2.1, okAbsB_writebackW P st.W st.R⟩

theorem okValSt_commit {P : BParams} {st : BSess} {C' : Data} {tx' : Loc} {cnt' : BCnt} {Rx : RBuf}
    {d : OkVals} (hC : C' = st.S ∨ C' = st.C) (h : okValSt P d st) :
    okValSt P d (commitSt st C' tx' cnt' Rx) := by
  refine ⟨?_, okAbsB_bksReset P _, h.2.2.1, h.2.2.2⟩
  rcases hC with rfl | rfl
  · exact h.2.2.1
  · exact h.1

theorem okValSt_setHw {P : BParams} {st : BSess} {d : OkVals} (x : Bool) (h : okValSt P d st) :
    okValSt P d (st.setHw x) := h

/-- The flag raised by one, past the open's value: the records clause no longer applies. -/
theorem okOkG_raise {P : BParams} {st st' : BSess} (f : Nat) (g : Nat × OkVals)
    (h : okOkG P f g st) : okOkG P (f + 1) g st' :=
  ⟨by have := h.1; omega, fun he => absurd he (by have := h.1; omega)⟩

theorem okOkG_mono {P : BParams} {st st' : BSess} (hO : ∀ d, okValSt P d st → okValSt P d st')
    (f : Nat) (g : Nat × OkVals) (h : okOkG P f g st) : okOkG P f g st' :=
  ⟨h.1, fun he => hO _ (h.2 he)⟩

/-- A readers' state's facts at the open-value keys hold of the same committed data with an empty
read buffer, at any version (`fkOkRvG_empty`'s). -/
theorem okOkRvG_empty {P : BParams} {f : Nat} {g : Nat × OkVals} {C : Data} {R : RBuf} (v : w64)
    (h : okOkRvG P f g (C, R)) : okOkRvG P f g (C, ⟨∅, v⟩) := by
  intro hle
  exact ⟨(h hle).1, fun n k i _ _ e he => by simp [bkOf] at he⟩

/-- The readers' state of a batch state: at a flag not past the open's value, the open's values. -/
theorem okOkRvG_of {P : BParams} {st : BSess} {f : Nat} {g : Nat × OkVals} (h : okOkG P f g st) :
    okOkRvG P f g (st.C, st.R) := fun hle => by
  have he : f = g.1 := by have := h.1; omega
  exact ⟨(h.2 he).1, (h.2 he).2.1⟩

/-- The initial state's facts at the open's record. -/
theorem okOkG_init {P : BParams} {D : Data} {st : BSess} (hC : st.C = D) (hS : st.S = D)
    (hR : st.R.bks = ∅) (hW : st.W.bks = ∅) :
    okOkG P 0 (0, okData P D) st := by
  refine ⟨Nat.le_refl _, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hC]; exact okValD_okData P D
  · rw [hR]; exact okAbsB_empty P
  · rw [hS]; exact okValD_okData P D
  · rw [hW]; exact okAbsB_empty P

/-- The open-value keys' values kept by a batch operation (`batchGhost_step*`'s `hOk`, G1(a)): a
put of another key, a delete of a key not the hook's, a bucket's creation or deletion, or nothing. -/
syntax "okv_tac" : tactic
macro_rules
  | `(tactic| okv_tac) => `(tactic| first
      | (intro _ h; exact h)
      | (intro _ h; exact okValSt_wb h)
      | (intro _ h; exact okValSt_create h)
      | (intro _ h; exact okValSt_del (by assumption) h)
      | (intro _ h; exact okValSt_delBucket (by assumption) h)
      | (intro _ h; exact okValSt_put _ (by assumption) (by assumption)
          (BParams.ok_of_hk (by assumption)) h)
      | (intro hk _ h; exact okValSt_put _ (by assumption) (by assumption) hk h))

end backend
end EtcdGrove
end Perennial
