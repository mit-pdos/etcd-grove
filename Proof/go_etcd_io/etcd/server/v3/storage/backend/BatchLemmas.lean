/-
The batch transaction's operations keep `sessWf` (`Model2.lean`): `put`, `del`, `create` and
`delBucket`, under the public specs' premises. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Model2

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

theorem lastVal_append_single (l : List Ent) (e : Ent) (k : GoString) :
    lastVal (l ++ [e]) k = if e.1 = k then some e.2 else lastVal l k := by
  unfold lastVal
  rw [List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.find?_cons]
  by_cases h : e.1 = k <;> simp [h]

theorem bktOf_insert_lookup (S : Data) (n : GoString) (f : BktData → BktData) (n' : GoString) :
    (S.insert n (f (bktOf S n))).lookup n' =
      if n = n' then some (f (bktOf S n)) else S.lookup n' := by
  simp only [GMap.lookup_insert_eq_iff]

/-- `dget` after the writer's put. -/
theorem dget_put (S : Data) (n k v n' k' : GoString) :
    dget (S.insert n ((bktOf S n).insert k v)) n' k' =
      if n = n' ∧ k = k' then some v else dget S n' k' := by
  unfold dget
  rw [bktOf_insert_lookup]
  by_cases hn : n = n'
  · subst hn
    simp only [true_and, ↓reduceIte, Option.bind_some, GMap.lookup_insert_eq_iff]
    by_cases hk : k = k'
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      unfold bktOf
      cases S.lookup n <;> simp
  · simp [hn]

/-- The writer's bucket creation does not change what it reads. -/
theorem dget_create (S : Data) (n : GoString) :
    dget (if S.lookup n = none then S.insert n ∅ else S) = dget S := by
  funext n' k'
  split
  · rename_i h
    unfold dget
    simp only [GMap.lookup_insert_eq_iff]
    by_cases hn : n = n'
    · subst hn; simp [h]
    · simp [hn]
  · rfl

theorem dget_eq_bktOf (D : Data) (n k : GoString) : dget D n k = (bktOf D n).lookup k := by
  unfold dget bktOf
  cases D.lookup n <;> simp

/-- The writer's put leaves every other bucket, and keeps the put bucket's keys. -/
theorem bktOf_put_lookup (S : Data) (n k v n' kc : GoString) :
    (bktOf (S.insert n ((bktOf S n).insert k v)) n').lookup kc =
      if n = n' ∧ k = kc then some v else (bktOf S n').lookup kc := by
  rw [← dget_eq_bktOf, ← dget_eq_bktOf]
  exact dget_put S n k v n' kc

/-- A bucket's creation changes no bucket's contents (absent reads as empty). -/
theorem bktOf_create (S : Data) (n n' : GoString) :
    bktOf (if S.lookup n = none then S.insert n ∅ else S) n' = bktOf S n' := by
  split
  · rename_i h
    unfold bktOf
    simp only [GMap.lookup_insert_eq_iff]
    by_cases hn : n = n'
    · subst hn; simp [h]
    · simp [hn]
  · rfl

/-- A change of the writer's bucket `n` only leaves every other bucket. -/
theorem bktOf_insert_ne (S : Data) (n n' : GoString) (m : BktData) (h : n ≠ n') :
    bktOf (S.insert n m) n' = bktOf S n' := by
  unfold bktOf
  simp [GMap.lookup_insert_eq_iff, h]

theorem bktOf_delete_ne (S : Data) (n n' : GoString) (h : n ≠ n') :
    bktOf (S.delete n) n' = bktOf S n' := by
  unfold bktOf
  rw [GMap.lookup_delete_ne _ h]

theorem bktOf_insert_self (S : Data) (n : GoString) (m : BktData) : bktOf (S.insert n m) n = m := by
  unfold bktOf
  simp [GMap.lookup_insert]

/-- (#92 landing 2a) A put keeps `sbKeep`, its key above the committed keys of a safe-range bucket. -/
theorem sbKeep_put {P : BParams} {st : BSess} {bi : BucketInfo} {kb vb : GoString} {seq : Bool}
    (hs : sbKeep P st)
    (hSB : P.SB bi.name = true → ∀ kc vc, (bktOf st.C bi.name).lookup kc = some vc → strLt kc kb) :
    sbKeep P (st.put bi kb vb seq) := by
  intro n hsb
  obtain ⟨h1, h2, h3⟩ := hs n hsb
  have hS : ∀ kk, (bktOf (st.put bi kb vb seq).S n).lookup kk =
      if bi.name = n ∧ kb = kk then some vb else (bktOf st.S n).lookup kk :=
    fun kk => bktOf_put_lookup _ _ _ _ _ _
  refine ⟨fun k v hc => ?_, fun k v hv hc kc vc hkc => ?_, fun hc => ?_⟩
  rotate_left 2
  · show (st.S.insert bi.name ((bktOf st.S bi.name).insert kb vb)).lookup n ≠ none
    by_cases hn : bi.name = n
    · rw [← hn]; simp [GMap.lookup_insert]
    · rw [GMap.lookup_insert_ne _ _ hn]; exact h3 hc
  · rw [hS]
    by_cases he : bi.name = n ∧ kb = k
    · obtain ⟨rfl, rfl⟩ := he
      exact absurd (hSB hsb kb v hc) (go.goStringLt_irrefl kb)
    · simp only [he, ↓reduceIte]; exact h1 k v hc
  · rw [hS] at hv
    by_cases he : bi.name = n ∧ kb = k
    · obtain ⟨rfl, rfl⟩ := he
      exact hSB hsb kc vc hkc
    · simp only [he, ↓reduceIte] at hv; exact h2 k v hv hc kc vc hkc

/-- (#92 landing 2a) A change of the writer's contents off the safe-range buckets keeps `sbKeep`. -/
theorem sbKeep_S_nonSB {P : BParams} {st st' : BSess} {name : GoString}
    (hs : sbKeep P st) (hsb : P.SB name = false) (hC : st'.C = st.C) (hD : st'.dl = st.dl)
    (hS : ∀ n, n ≠ name → st'.S.lookup n = st.S.lookup n) : sbKeep P st' := by
  intro n hsbn
  have hn : n ≠ name := fun h => by rw [h, hsb] at hsbn; cases hsbn
  have hb : bktOf st'.S n = bktOf st.S n := by unfold bktOf; rw [hS n hn]
  rw [hC, hD, hb, hS n hn]
  exact hs n hsbn

/-- (#92 landing 2a) A delete keeps `sbKeep`: a committed entry it removes is recorded deleted. -/
theorem sbKeep_del {P : BParams} {st : BSess} {bi : BucketInfo} {kb : GoString} {cl : Bool}
    (hs : sbKeep P st) : sbKeep P (st.del bi kb cl) := by
  intro n hsb
  obtain ⟨h1, h2, h3⟩ := hs n hsb
  have hdl : ∀ x, st.dl.lookup x ≠ none → (st.del bi kb cl).dl.lookup x ≠ none := by
    intro x hx
    show (match (bktOf st.S bi.name).lookup kb with
      | some v => st.dl.insert (bi.name, kb) v
      | none => st.dl).lookup x ≠ none
    cases (bktOf st.S bi.name).lookup kb with
    | none => exact hx
    | some v =>
      by_cases hxe : (bi.name, kb) = x
      · rw [← hxe]; simp [GMap.lookup_insert]
      · rw [GMap.lookup_insert_ne _ _ hxe]; exact hx
  have hS : ∀ kk, (bktOf (st.del bi kb cl).S n).lookup kk =
      if bi.name = n ∧ kb = kk then none else (bktOf st.S n).lookup kk := by
    intro kk
    show (bktOf (st.S.insert bi.name ((bktOf st.S bi.name).delete kb)) n).lookup kk = _
    by_cases hn : bi.name = n
    · rw [← hn, bktOf_insert_self]
      by_cases hk : kb = kk
      · rw [← hk]; simp [GMap.lookup_delete]
      · simp only [hk, and_false, ↓reduceIte]; rw [GMap.lookup_delete_ne _ hk]
    · rw [bktOf_insert_ne _ _ _ _ hn]; simp [hn]
  refine ⟨fun k v hc => ?_, fun k v hv hc kc vc hkc => ?_, fun hc => ?_⟩
  rotate_left 2
  · show (st.S.insert bi.name ((bktOf st.S bi.name).delete kb)).lookup n ≠ none
    by_cases hn : bi.name = n
    · rw [← hn]; simp [GMap.lookup_insert]
    · rw [GMap.lookup_insert_ne _ _ hn]; exact h3 hc
  · by_cases he : bi.name = n ∧ kb = k
    · obtain ⟨rfl, rfl⟩ := he
      right
      rcases h1 kb v hc with hv | hv
      · show (match (bktOf st.S bi.name).lookup kb with
          | some v => st.dl.insert (bi.name, kb) v
          | none => st.dl).lookup (bi.name, kb) ≠ none
        rw [hv]; simp [GMap.lookup_insert]
      · exact hdl _ hv
    · rw [hS]; simp only [he, ↓reduceIte]
      rcases h1 k v hc with hv | hv
      · exact Or.inl hv
      · exact Or.inr (hdl _ hv)
  · rw [hS] at hv
    by_cases he : bi.name = n ∧ kb = k
    · simp only [he, ↓reduceIte] at hv; cases hv
    · simp only [he, ↓reduceIte] at hv; exact h2 k v hv hc kc vc hkc

/-- A put keeps the safe-range discipline, its key above the committed keys of a safe-range
bucket. -/
theorem safeSt_put {P : BParams} {st : BSess} {bi : BucketInfo} {kb vb : GoString} {seq : Bool}
    (hP : P.Wf) (hb : P.has bi) (hs : safeSt P st)
    (hSB : P.SB bi.name = true → ∀ kc vc, (bktOf st.C bi.name).lookup kc = some vc → strLt kc kb) :
    safeSt P (st.put bi kb vb seq) := by
  have hWbks : (st.put bi kb vb seq).W.bks = wbAdd st.W.bks bi.id (kb, vb) := by
    unfold BSess.put; cases seq <;> rfl
  refine ⟨hs.1, fun n i hn hsb => ?_, sbKeep_put hs.2.2 hSB⟩
  intro kc vc e hc he
  show strLt kc e.1
  rw [hWbks, bkOf_wbAdd] at he
  split at he
  · rename_i hi
    subst hi
    have hnm : bi.name = n := hP.1 _ _ _ hb hn
    subst hnm
    rcases List.mem_append.1 he with he | he
    · exact hs.2.1 _ _ hn hsb kc vc e hc he
    · rw [List.mem_singleton] at he
      subst he
      exact hSB hsb kc vc hc
  · exact hs.2.1 _ _ hn hsb kc vc e hc he

/-- **A committed key of a bucket off the hook's is in the writer's contents** while the session
has deleted nothing (`ndel = 0`): the buffers hold only puts, so the view keeps every committed key,
and with no delete the writer's contents agree with the view off the hook's buckets (`sessWf`).
What a put's caller gives for the committed keys from the writer's contents (the
backend-compaction stage's thin-view round: `safeSt` no longer says it). -/
theorem sessWf_C_in_S {P : BParams} {st : BSess} {n kc vc : GoString} (hst : sessWf P st)
    (hn0 : st.ndel = W64 0) (hHB : P.HB n = false) (hc : (bktOf st.C n).lookup kc = some vc) :
    ∃ vs, (bktOf st.S n).lookup kc = some vs := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hag, -, -⟩ := hst
  have h := hag hn0 n hHB kc
  have hC : dget st.C n kc = some vc := by rw [dget_eq_bktOf]; exact hc
  have hv : (ovB P.BT st.W.bks (viewOf P st) n kc).isSome := by
    unfold ovB viewOf ovB
    rw [hC]
    cases ((P.BT.lookup n).bind fun i => lastVal (bkOf st.W.bks i) kc) <;>
      cases ((P.BT.lookup n).bind fun i => lastVal (bkOf st.R.bks i) kc) <;> simp
  rw [← h, dget_eq_bktOf] at hv
  cases hs : (bktOf st.S n).lookup kc with
  | none => rw [hs] at hv; simp at hv
  | some vs => exact ⟨vs, rfl⟩

/-- An operation that changes only the writer's contents of a bucket that is not safe-range
keeps the discipline. -/
theorem safeSt_S_nonSB {P : BParams} {st st' : BSess} {name : GoString}
    (hs : safeSt P st) (hsb : P.SB name = false) (hC : st'.C = st.C) (hR : st'.R = st.R)
    (hW : st'.W = st.W) (hS : ∀ n, n ≠ name → st'.S.lookup n = st.S.lookup n)
    (hD : st'.dl = st.dl := by rfl) :
    safeSt P st' := by
  refine ⟨by rw [hC, hR]; exact hs.1, fun n i hn hsbn => ?_, sbKeep_S_nonSB hs.2.2 hsb hC hD hS⟩
  rw [hC, hW]; exact hs.2.1 n i hn hsbn

/-! ## The hook's own keys (`hkData`) across a session's operations -/

theorem hkData_put_other {P : BParams} (st : BSess) (bi : BucketInfo) (kb vb : GoString)
    (seq : Bool) (h : P.hk bi.name kb = false) :
    hkData P (st.put bi kb vb seq).S = hkData P st.S := by
  apply hkData_eq
  intro n k hk
  show dget (st.S.insert bi.name ((bktOf st.S bi.name).insert kb vb)) n k = dget st.S n k
  rw [dget_put]
  split
  · rename_i he
    obtain ⟨rfl, rfl⟩ := he
    rw [h] at hk; cases hk
  · rfl

theorem hkData_create {P : BParams} (st : BSess) (bi : BucketInfo) :
    hkData P (st.create bi).S = hkData P st.S := by
  apply hkData_eq
  intro n k _
  show dget (if st.S.lookup bi.name = none then st.S.insert bi.name ∅ else st.S) n k = dget st.S n k
  rw [dget_create]

theorem hkData_del {P : BParams} (st : BSess) (bi : BucketInfo) (kb : GoString)
    (h : P.hk bi.name kb = false) :
    hkData P (st.del bi kb).S = hkData P st.S := by
  apply hkData_eq
  intro n k hk
  show dget (st.S.insert bi.name ((bktOf st.S bi.name).delete kb)) n k = dget st.S n k
  rw [dget_eq_bktOf, dget_eq_bktOf]
  by_cases hn : bi.name = n
  · subst hn
    have hne : kb ≠ k := fun he => by subst he; rw [h] at hk; cases hk
    unfold bktOf
    simp only [GMap.lookup_insert_eq_iff, ↓reduceIte, Option.getD_some]
    rw [GMap.lookup_delete_ne _ hne]
  · rw [bktOf_insert_ne _ _ _ _ hn]

theorem hkData_delBucket {P : BParams} (st : BSess) (bi : BucketInfo)
    (h : ∀ k, P.hk bi.name k = false) :
    hkData P (st.delBucket bi).S = hkData P st.S := by
  apply hkData_eq
  intro n k hk
  show dget (st.S.delete bi.name) n k = dget st.S n k
  rw [dget_eq_bktOf, dget_eq_bktOf]
  by_cases hn : bi.name = n
  · subst hn
    rw [h k] at hk; cases hk
  · rw [bktOf_delete_ne _ _ _ hn]

theorem sessWf_put {P : BParams} {st : BSess} {bi : BucketInfo} {kb vb : GoString} {seq : Bool}
    (hP : P.Wf) (hst : sessWf P st) (hb : P.has bi)
    (hW : seq = true → ∀ e ∈ bkOf st.W.bks bi.id, strLt e.1 kb)
    (hp : sint.Z st.pend + 1 < 2 ^ 58)
    (hSB : P.SB bi.name = true → ∀ kc vc, (bktOf st.C bi.name).lookup kc = some vc → strLt kc kb)
    (hhw : P.hk bi.name kb = true → P.ok bi.name kb = false → st.cnt.hw = true) :
    sessWf P (st.put bi kb vb seq) := by
  obtain ⟨hWf, hRf, hWi, hRi, hp0, hp1, hn0, hnp, hR0, hag, hsf, hpc, hws, hsc, hrd⟩ := hst
  have hWbks : (if seq then st.W.putSeq bi.id (kb, vb) else st.W.put bi.id (kb, vb)).bks =
      wbAdd st.W.bks bi.id (kb, vb) := by
    cases seq <;> rfl
  have hpz : sint.Z (st.pend + W64 1) = sint.Z st.pend + 1 := by word
  refine ⟨?_, hRf, ?_, hRi, ?_, ?_, hn0, ?_, ?_, ?_, safeSt_put hP hb hsf hSB,
    fun h => absurd h (pend_add_one_ne hp0 hp1), ?_, ?_, hrd⟩
  · show (if seq then st.W.putSeq bi.id (kb, vb) else st.W.put bi.id (kb, vb)).Wf
    cases seq
    · exact WBuf.put_wf hWf
    · exact WBuf.putSeq_wf hWf (hW rfl)
  · show idsOk P (if seq then st.W.putSeq bi.id (kb, vb) else st.W.put bi.id (kb, vb)).bks
    rw [hWbks]
    intro i es h
    simp only [wbAdd, GMap.lookup_insert_eq_iff] at h
    split at h
    · rename_i hi; subst hi; exact ⟨bi.name, hb⟩
    · exact hWi i es h
  · show 0 ≤ sint.Z (st.pend + W64 1); omega
  · show sint.Z (st.pend + W64 1) < 2 ^ 58; omega
  · show sint.Z st.ndel ≤ sint.Z (st.pend + W64 1); omega
  · intro h
    exfalso
    have : sint.Z (st.pend + W64 1) = 0 := by rw [show st.pend + W64 1 = W64 0 from h]; rfl
    omega
  · intro hn n hHB k
    have hag' := hag hn n hHB k
    show dget (st.S.insert bi.name ((bktOf st.S bi.name).insert kb vb)) n k =
      ovB P.BT (if seq then st.W.putSeq bi.id (kb, vb) else st.W.put bi.id (kb, vb)).bks
        (viewOf P st) n k
    rw [hWbks, dget_put]
    unfold ovB at hag' ⊢
    by_cases hnk : bi.name = n ∧ kb = k
    · obtain ⟨rfl, rfl⟩ := hnk
      simp only [and_self, ↓reduceIte]
      rw [show P.BT.lookup bi.name = some bi.id from hb]
      simp [bkOf_wbAdd, lastVal_append_single]
    · simp only [hnk, ↓reduceIte]
      rw [hag']
      congr 1
      cases hl : P.BT.lookup n with
      | none => rfl
      | some i =>
        simp only [Option.bind_some]
        rw [bkOf_wbAdd]
        split
        · rename_i hi
          subst hi
          have hn' : bi.name = n := hP.1 _ _ _ hb hl
          have hk : ¬ kb = k := fun h => hnk ⟨hn', h⟩
          rw [lastVal_append_single]
          simp [hk]
        · rfl
  · -- (I-L) `hkWS`: the put writes the writer's contents and the write buffer at once
    intro n k hk i hi v hv
    have hb' : P.BT.lookup bi.name = some bi.id := hb
    change lastVal (bkOf (if seq then st.W.putSeq bi.id (kb, vb) else st.W.put bi.id (kb, vb)).bks i) k =
      some v at hv
    show dget (st.S.insert bi.name ((bktOf st.S bi.name).insert kb vb)) n k = some v
    rw [hWbks, bkOf_wbAdd] at hv
    rw [dget_put]
    split at hv
    · rename_i hid
      subst hid
      have hn : bi.name = n := hP.1 _ _ _ hb hi
      subst hn
      rw [lastVal_append_single] at hv
      by_cases hkk : kb = k
      · subst hkk
        simp at hv
        simp [hv]
      · simp only [hkk, ↓reduceIte] at hv
        simp only [hkk, and_false, ↓reduceIte]
        exact hws _ _ hk _ hi v hv
    · rename_i hid
      have hn : bi.name ≠ n := fun e => by
        subst e
        rw [hb'] at hi
        exact hid (Option.some.inj hi)
      simp only [hn, false_and, ↓reduceIte]
      exact hws _ _ hk _ hi v hv
  · -- (I-L) `hkSC`: a put of a non-open-value hook key only in the hook's window
    intro n k hk hok hw
    have hw' : st.cnt.hw = false := hw
    show dget (st.S.insert bi.name ((bktOf st.S bi.name).insert kb vb)) n k = dget st.C n k
    rw [dget_put]
    split
    · rename_i he
      obtain ⟨rfl, rfl⟩ := he
      rw [hhw hk hok] at hw'
      cases hw'
    · exact hsc n k hk hok hw'

/-- A delete keeps the state's facts, in any bucket (`safeSt` does not mention the writer's
contents since the thin-view Draft round; a safe-range delete is the compaction's: question 2,
2026-10-29, `UnsafeDelete`'s one spec). -/
theorem sessWf_del {P : BParams} {st : BSess} {bi : BucketInfo} {kb : GoString}
    (hst : sessWf P st) (hp : sint.Z st.pend + 1 < 2 ^ 58) (hhk : P.hk bi.name kb = false) :
    sessWf P (st.del bi kb) := by
  obtain ⟨hWf, hRf, hWi, hRi, hp0, hp1, hn0, hnp, hR0, hag, hsf, hpc, hws, hsc, hrd⟩ := hst
  have hpz : sint.Z (st.pend + W64 1) = sint.Z st.pend + 1 := by word
  have hnz : sint.Z (st.ndel + W64 1) = sint.Z st.ndel + 1 := by word
  have hS : ∀ n k, P.hk n k = true → dget (st.del bi kb).S n k = dget st.S n k :=
    fun _ _ hk => dget_of_hkData (hkData_del st bi kb hhk) hk
  refine ⟨hWf, hRf, hWi, hRi, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨hsf.1, fun n i hn hsbn => hsf.2.1 n i hn hsbn, sbKeep_del hsf.2.2⟩, fun h => absurd h (pend_add_one_ne hp0 hp1),
    fun n k hk i hi v hv => (hS n k hk).trans (hws n k hk i hi v hv),
    fun n k hk hok hw => (hS n k hk).trans (hsc n k hk hok hw), hrd⟩
  · show 0 ≤ sint.Z (st.pend + W64 1); omega
  · show sint.Z (st.pend + W64 1) < 2 ^ 58; omega
  · show 0 ≤ sint.Z (st.ndel + W64 1); omega
  · show sint.Z (st.ndel + W64 1) ≤ sint.Z (st.pend + W64 1); omega
  · intro h
    exfalso
    have : sint.Z (st.pend + W64 1) = 0 := by rw [show st.pend + W64 1 = W64 0 from h]; rfl
    omega
  · intro h
    exfalso
    have : sint.Z (st.ndel + W64 1) = 0 := by rw [show st.ndel + W64 1 = W64 0 from h]; rfl
    omega

theorem sessWf_delBucket {P : BParams} {st : BSess} {bi : BucketInfo}
    (hst : sessWf P st) (hp : sint.Z st.pend + 1 < 2 ^ 58) (hSB : P.SB bi.name = false)
    (hhk : ∀ k, P.hk bi.name k = false) :
    sessWf P (st.delBucket bi) := by
  obtain ⟨hWf, hRf, hWi, hRi, hp0, hp1, hn0, hnp, hR0, hag, hsf, hpc, hws, hsc, hrd⟩ := hst
  have hpz : sint.Z (st.pend + W64 1) = sint.Z st.pend + 1 := by word
  have hnz : sint.Z (st.ndel + W64 1) = sint.Z st.ndel + 1 := by word
  have hS : ∀ n k, P.hk n k = true → dget (st.delBucket bi).S n k = dget st.S n k :=
    fun _ _ hk => dget_of_hkData (hkData_delBucket st bi hhk) hk
  refine ⟨hWf, hRf, hWi, hRi, ?_, ?_, ?_, ?_, ?_, ?_,
    safeSt_S_nonSB hsf hSB rfl rfl rfl (fun n hn => GMap.lookup_delete_ne _ (Ne.symm hn)),
    fun h => absurd h (pend_add_one_ne hp0 hp1),
    fun n k hk i hi v hv => (hS n k hk).trans (hws n k hk i hi v hv),
    fun n k hk hok hw => (hS n k hk).trans (hsc n k hk hok hw), hrd⟩
  · show 0 ≤ sint.Z (st.pend + W64 1); omega
  · show sint.Z (st.pend + W64 1) < 2 ^ 58; omega
  · show 0 ≤ sint.Z (st.ndel + W64 1); omega
  · show sint.Z (st.ndel + W64 1) ≤ sint.Z (st.pend + W64 1); omega
  · intro h
    exfalso
    have : sint.Z (st.pend + W64 1) = 0 := by rw [show st.pend + W64 1 = W64 0 from h]; rfl
    omega
  · intro h
    exfalso
    have : sint.Z (st.ndel + W64 1) = 0 := by rw [show st.ndel + W64 1 = W64 0 from h]; rfl
    omega

theorem sessWf_create {P : BParams} {st : BSess} {bi : BucketInfo}
    (hst : sessWf P st) (hp : sint.Z st.pend + 1 < 2 ^ 58) :
    sessWf P (st.create bi) := by
  obtain ⟨hWf, hRf, hWi, hRi, hp0, hp1, hn0, hnp, hR0, hag, hsf, hpc, hws, hsc, hrd⟩ := hst
  have hpz : sint.Z (st.pend + W64 1) = sint.Z st.pend + 1 := by word
  have hsf' : safeSt P (st.create bi) := ⟨hsf.1, fun n i hn hsbn => hsf.2.1 n i hn hsbn, by
    intro n hsbn
    have hb : bktOf (st.create bi).S n = bktOf st.S n := bktOf_create st.S bi.name n
    obtain ⟨h1, h2, h3⟩ := hsf.2.2 n hsbn
    rw [show (st.create bi).C = st.C from rfl, show (st.create bi).dl = st.dl from rfl, hb]
    refine ⟨h1, h2, fun hc => ?_⟩
    show (if st.S.lookup bi.name = none then st.S.insert bi.name ∅ else st.S).lookup n ≠ none
    split
    · by_cases hn : bi.name = n
      · rw [← hn]; simp [GMap.lookup_insert]
      · rw [GMap.lookup_insert_ne _ _ hn]; exact h3 hc
    · exact h3 hc⟩
  -- (I-L) a create changes no key's value (`dget_create`)
  have hS : ∀ n k, dget (st.create bi).S n k = dget st.S n k := fun n k =>
    congrFun (congrFun (dget_create st.S bi.name) n) k
  refine ⟨hWf, hRf, hWi, hRi, ?_, ?_, hn0, ?_, ?_, ?_, hsf',
    fun h => absurd h (pend_add_one_ne hp0 hp1),
    fun n k hk i hi v hv => (hS n k).trans (hws n k hk i hi v hv),
    fun n k hk hok hw => (hS n k).trans (hsc n k hk hok hw), hrd⟩
  · show 0 ≤ sint.Z (st.pend + W64 1); omega
  · show sint.Z (st.pend + W64 1) < 2 ^ 58; omega
  · show sint.Z st.ndel ≤ sint.Z (st.pend + W64 1); omega
  · intro h
    exfalso
    have : sint.Z (st.pend + W64 1) = 0 := by rw [show st.pend + W64 1 = W64 0 from h]; rfl
    omega
  · intro hn
    show agreeOff P.HB (dget (if st.S.lookup bi.name = none then st.S.insert bi.name ∅ else st.S))
      (ovB P.BT st.W.bks (viewOf P st))
    rw [dget_create]
    exact hag hn

/-! ## The buffers' size bounds (`bgOk`) -/

/-- An operation of a session (one more pending operation, at most one more entry per bucket of
the write buffer) keeps the bounds. -/
theorem bgOk_step {P : BParams} {st st' : BSess} {n w u : Nat}
    (h : bgOk P st false n w u) (hR : st'.R = st.R) (hc : st'.cnt = st.cnt)
    (hp : sint.nat st'.pend = sint.nat st.pend + 1)
    (hW : ∀ i, (bkOf st'.W.bks i).length ≤ (bkOf st.W.bks i).length + 1)
    (hT : trkOk P st st.tk → trkOk P st' st'.tk) :
    bgOk P st' false n w u := by
  unfold bgOk at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, h10, ht, -⟩ := h
  rw [hR, hc]
  refine ⟨h1, h2, h3, by omega, h5, h6, ?_, ?_, by simp, h10, hT ht, by simp⟩
  · intro i
    obtain ⟨a1, a2⟩ := h7 i
    have := hW i
    constructor <;> omega
  · intro nm i hnm hHB
    have := h8 nm i hnm hHB
    have := hW i
    omega

theorem put_W_le (st : BSess) (bi : BucketInfo) (kb vb : GoString) (seq : Bool) (i : w64) :
    (bkOf (st.put bi kb vb seq).W.bks i).length ≤ (bkOf st.W.bks i).length + 1 := by
  have h : (st.put bi kb vb seq).W.bks = wbAdd st.W.bks bi.id (kb, vb) := by
    unfold BSess.put; cases seq <;> rfl
  rw [h, bkOf_wbAdd]
  split
  · rename_i hi; subst hi; simp
  · omega

theorem pend_succ_nat {st : BSess} {P : BParams} (hst : sessWf P st)
    (hp : sint.Z st.pend + 1 < 2 ^ 58) :
    sint.nat (st.pend + W64 1) = sint.nat st.pend + 1 := by
  have := hst.2.2.2.2.1
  word

/-! ## The tracked buckets (`rbData`) across a session's operations (D22, 2026-10-23) -/

theorem rbData_put_other {P : BParams} (st : BSess) (bi : BucketInfo) (kb vb : GoString)
    (seq : Bool) (h : P.RB bi.name = false) :
    rbData P (st.put bi kb vb seq).S = rbData P st.S :=
  rbData_insert_other _ h

theorem rbData_create_other {P : BParams} (st : BSess) (bi : BucketInfo)
    (h : P.RB bi.name = false) :
    rbData P (st.create bi).S = rbData P st.S := by
  show rbData P (if st.S.lookup bi.name = none then st.S.insert bi.name ∅ else st.S) = _
  split
  · exact rbData_insert_other _ h
  · rfl

theorem rbData_del_other {P : BParams} (st : BSess) (bi : BucketInfo) (kb : GoString)
    (h : P.RB bi.name = false) :
    rbData P (st.del bi kb).S = rbData P st.S :=
  rbData_insert_other _ h

theorem rbData_delBucket_other {P : BParams} (st : BSess) (bi : BucketInfo)
    (h : P.RB bi.name = false) :
    rbData P (st.delBucket bi).S = rbData P st.S :=
  rbData_delete_other h

end backend
end EtcdGrove
end Perennial
