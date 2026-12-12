/- Lean-first (no Rocq counterpart).

**What a backend's bytes determine of the history it is an mvcc image of** (developer invariant I-B, crash-dev B8;
`notes/crash-dev/kveq.md`, "B8"): what `restore()` relies on (`kvstore.go:330-423`), which rebuilds the store from the
`Key` bucket's entries and the compaction records alone. Two logs `L`, `L'` that a backend `D` is an image of
(`snap.imageOk`) have the same compaction revision and length (`imageOk_crev_len`) and the same final state
(`imageOk_stateAfter_det`). The facts behind the API law `mvccImageOk_det` (`EtcdBackend.lean`); moved here from the
crash skeleton's `MapsR`/`ImageStDet` (ledger 2026-12-11, "kveq skel reaches mvcc's internals").

The final state's proof generalizes `KeyToLeaseCut.lean` (the lease of each key) to the whole key-value:

1. per key, the final state's key-value is its last entry's in the image (none if a tombstone, or no entry):
   `imgApply_cut` (`imgAgree_rev`, `imgAgree_logEnts` mirror `ktlAgree_rev`, `ktlAgree_logEnts`; a put's entry
   holds the state's key-value, `changeKv`);
2. the image's entries are a function of the bucket (`ents_eq_of_bucket`: `revBytes` and `kvEncode` injective,
   the entries strictly sorted by revision);
3. a sorted state is determined by `findKey` at every key (`sorted_eq_of_findKey`).

Defs tier: definitions and pure lemmas. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.KeyToLeaseCut
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.RestoreCut
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.RestoreChunks
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.BucketLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.LeaseItems
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.LogLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapImage

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc

/-! ## Step 1: a key's key-value is its last entry's -/

/-- The key-value an entry leaves for its key in the state: none for a tombstone. -/
def imgVal (e : KvEnt) : Option EtcdKv := if e.tomb then none else some e.kv

/-- One entry's update of the state, as a function of the key. -/
def imgStep (M : GoString → Option EtcdKv) (e : KvEnt) : GoString → Option EtcdKv :=
  fun k => if e.kv.key = k then imgVal e else M k

/-- The state after the entries `ents`, in order. -/
def imgApply (M : GoString → Option EtcdKv) (ents : List KvEnt) : GoString → Option EtcdKv :=
  ents.foldl imgStep M

theorem imgStep_apply (M : GoString → Option EtcdKv) (e : KvEnt) (k : GoString) :
    imgStep M e k = if e.kv.key = k then imgVal e else M k := rfl

theorem imgApply_append (M : GoString → Option EtcdKv) (a b : List KvEnt) :
    imgApply M (a ++ b) = imgApply (imgApply M a) b := by
  unfold imgApply; exact List.foldl_append

theorem imgApply_snoc (M : GoString → Option EtcdKv) (a : List KvEnt) (e : KvEnt) :
    imgApply M (a ++ [e]) = imgStep (imgApply M a) e := by
  rw [imgApply_append]; rfl

/-- **A key's value is its last entry's** (`M`'s if it has none). -/
theorem imgApply_lookup (k : GoString) (es : List KvEnt) :
    ∀ (M : GoString → Option EtcdKv), imgApply M es k = (ktlLast k es).elim (M k) imgVal := by
  refine snoc_induction (P := fun es => ∀ M : GoString → Option EtcdKv,
    imgApply M es k = (ktlLast k es).elim (M k) imgVal) ?_ ?_ es
  · intro M; rfl
  · intro es e ih M
    rw [imgApply_snoc, imgStep_apply]
    unfold ktlLast
    rw [List.filter_append]
    by_cases hk : e.kv.key = k
    · simp [hk]
    · rw [if_neg hk, ih M]
      unfold ktlLast
      simp [hk]

/-- `M` is the state `s`, key by key. -/
def imgAgree (M : GoString → Option EtcdKv) (s : List EtcdKv) : Prop :=
  ∀ k, M k = findKey k s

/-- **One revision's entries** keep the map the state. -/
theorem imgAgree_rev (r : Nat) (b : List EtcdKv) (hb : b.Pairwise etcdKvLess) (cs : List Change)
    (M : GoString → Option EtcdKv) (hM : imgAgree M b) : ∀ i, i ≤ cs.length →
    imgAgree (imgApply M ((List.range i).filterMap fun j =>
      (changeKv (W64 r) b cs j).map fun kv =>
        (⟨⟨W64 r, W64 j⟩, (cs.getD j (.del [])).isDel, kv⟩ : KvEnt)))
      (applyChanges (W64 r) b (cs.take i))
  | 0, _ => by simpa [applyChanges, imgApply] using hM
  | i + 1, hi => by
    have hlt : i < cs.length := by omega
    have ih := imgAgree_rev r b hb cs M hM i (by omega)
    obtain ⟨c, hc⟩ : ∃ c, cs[i]? = some c := ⟨_, List.getElem?_eq_getElem hlt⟩
    obtain ⟨kv, hkv⟩ := changeKv_isSome (W64 r) b hb cs hlt
    rw [List.range_succ, List.filterMap_append, imgApply_append]
    simp only [List.filterMap_cons, List.filterMap_nil, hkv, Option.map_some]
    rw [show cs.getD i (.del []) = c by simp [List.getD_eq_getElem?_getD, hc]]
    rw [take_succ_getElem cs i c hc, applyChanges_append_singleton]
    have hs := applyChanges_sorted (W64 r) (cs.take i) hb
    intro k
    show imgStep _ _ k = _
    rw [imgStep_apply, ih k]
    unfold changeKv at hkv
    rw [hc] at hkv
    cases c with
    | del k' =>
      simp only [Option.some.injEq] at hkv
      subst hkv
      simp only [applyChange, imgVal, Change.isDel, zeroKv]
      rw [findKey_filter_ne]
      by_cases h : k' = k <;> simp [h]
    | put k' v l =>
      simp only at hkv
      rw [take_succ_getElem cs i _ hc, applyChanges_append_singleton] at hkv
      simp only [applyChange] at hkv ⊢
      have hkk := findKey_key hkv
      by_cases h : k' = k
      · subst h
        rw [if_pos hkk, hkv]
        simp [imgVal, Change.isDel]
      · rw [if_neg (by rw [hkk]; exact h), findKey_putKv_other hs _ k k' v l h]

/-- **The whole log's entries** give its final state. -/
theorem imgAgree_logEnts (L : Log) (h0 : L ≠ [] → L[0]? = some []) :
    imgAgree (imgApply (fun _ => none) (logEnts L 0 L.length)) (stateAfter L) := by
  revert h0
  refine snoc_induction (P := fun L => (L ≠ [] → L[0]? = some []) →
    imgAgree (imgApply (fun _ => none) (logEnts L 0 L.length)) (stateAfter L)) ?_ ?_ L
  · intro _ k; rfl
  · intro log cs ih h0
    have ih' := ih (fun hne => by
      have := h0 (by simp)
      rw [List.getElem?_append_left (by cases log <;> simp_all)] at this
      exact this)
    have hbefore : stateAt (log ++ [cs]) (log.length - 1) = stateAfter log ∧
        (log = [] → cs = []) := by
      by_cases hne : log = []
      · subst hne
        have : cs = [] := by simpa using h0 (by simp)
        subst this
        exact ⟨rfl, fun _ => rfl⟩
      · refine ⟨?_, fun h => absurd h hne⟩
        have hl : 0 < log.length := List.length_pos_iff.2 hne
        rw [stateAt_append_lt log cs (by omega)]
        unfold stateAt
        rw [List.take_of_length_le (by omega)]
    rw [List.length_append, List.length_singleton, logEnts_snoc, hbefore.1, imgApply_append,
      stateAfter_append, entsOfRev_range]
    have := imgAgree_rev log.length (stateAfter log) (stateAfter_sorted log) cs _ ih' cs.length
      (Nat.le_refl _)
    rwa [List.take_length] at this

section pure
variable [GooseExts]

/-- **A compacted image determines the final state, key by key**: over the image `ents` of the log
`L` compacted at `c` (`entsCutAt`), a key's key-value in `L`'s final state is its last entry's in
`ents` (none if a tombstone, or if `ents` has no entry of the key). -/
theorem imgApply_cut (L : Log) (c : Int) (ents : List KvEnt) (hb : LogB L) (hwf : LogWf L)
    (hcut : entsCutAt L c ents) (k : GoString) :
    findKey k (stateAfter L) = (ktlLast k ents).elim none imgVal := by
  have hA := imgAgree_logEnts L (fun _ => hwf.1) k
  rw [imgApply_lookup] at hA
  have h0 : L.getD 0 [] = [] := by simp [List.getD_eq_getElem?_getD, hwf.1]
  have hsort := (logEnts_restoreOk L hb.1 hb.2 h0).1
  have hsubk := hcut.1.filter (fun e => decide (e.kv.key = k))
  have hsortk := hsort.filter (fun e => decide (e.kv.key = k))
  unfold ktlLast at hA ⊢
  cases hFl : ((logEnts L 0 L.length).filter fun e => decide (e.kv.key = k)).getLast? with
  | none =>
    have hF0 := List.getLast?_eq_none_iff.1 hFl
    rw [hF0] at hsubk
    rw [List.eq_nil_of_sublist_nil hsubk]
    rw [hFl] at hA
    exact hA.symm
  | some eL =>
    rw [hFl] at hA
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hFl
    have heL : eL ∈ (logEnts L 0 L.length).filter fun e => decide (e.kv.key = k) := by
      rw [hys]; simp
    have heL' := List.mem_filter.1 heL
    by_cases hin : eL ∈ ents
    · rw [getLast?_sublist_of_mem (fun a => Rev.lt_irrefl a.rev) hsubk hsortk hFl
        (List.mem_filter.2 ⟨hin, heL'.2⟩)]
      exact hA.symm
    · have hE : (ents.filter fun e => decide (e.kv.key = k)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.2
        intro e he
        have he' := List.mem_filter.1 he
        have heF := hsubk.subset he
        have heF' := List.mem_filter.1 heF
        rw [hys] at heF hsortk
        rcases List.mem_append.1 heF with hy | hy
        · have hlt := (List.pairwise_append.1 hsortk).2.2 e hy eL (by simp)
          exact hcut.2.2 e heF'.1 eL heL'.1
            (by rw [of_decide_eq_true heF'.2, of_decide_eq_true heL'.2]) hlt hin he'.1
        · simp only [List.mem_singleton] at hy
          subst hy
          exact hin he'.1
      rw [hE]
      cases hf : findKey k (stateAfter L) with
      | none => rfl
      | some kv =>
        obtain ⟨e, he, hek⟩ := cut_live_ent L c ents hb hwf hcut k kv hf
        have : e ∈ ents.filter fun e => decide (e.kv.key = k) :=
          List.mem_filter.2 ⟨he, decide_eq_true hek⟩
        rw [hE] at this
        cases this

end pure

/-! ## Step 2: the entries are a function of the bucket -/

/-- Two lists ordered by an irreflexive, asymmetric relation, with the same members, are equal. -/
theorem pairwise_eq_of_mem {α : Type} {R : α → α → Prop} (hirr : ∀ a, ¬ R a a)
    (hasym : ∀ a b, R a b → R b a → False) :
    ∀ {l l' : List α}, l.Pairwise R → l'.Pairwise R → (∀ x, x ∈ l ↔ x ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).2 (by simp)) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).1 (by simp)) (by simp)
  | a :: t, b :: t', hp, hp', h => by
    have hab : a = b := by
      rcases List.mem_cons.1 ((h a).1 (by simp)) with e | ha
      · exact e
      rcases List.mem_cons.1 ((h b).2 (by simp)) with e | hb
      · exact e.symm
      exact (hasym _ _ ((List.pairwise_cons.1 hp).1 b hb) ((List.pairwise_cons.1 hp').1 a ha)).elim
    subst hab
    have ht : ∀ x, x ∈ t ↔ x ∈ t' := by
      intro x
      constructor
      · intro hx
        have hax := (List.pairwise_cons.1 hp).1 x hx
        rcases List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx)) with e | hx'
        · subst e; exact (hirr _ hax).elim
        · exact hx'
      · intro hx
        have hax := (List.pairwise_cons.1 hp').1 x hx
        rcases List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx)) with e | hx'
        · subst e; exact (hirr _ hax).elim
        · exact hx'
    rw [pairwise_eq_of_mem hirr hasym hp.of_cons hp'.of_cons ht]

section pure
variable [GooseExts]

/-- An entry of an image is an entry of any other image with the same `Key` bucket. -/
theorem image_ent_mem {D : backend.Data} {L L' : Log} {ents ents' : List KvEnt}
    (hb : LogB L) (hb' : LogB L') (hs : ents.Sublist (logEnts L 0 L.length))
    (hs' : ents'.Sublist (logEnts L' 0 L'.length))
    (hk : ∀ k, backend.dget D keyName k = (bucketOfEnts ents).lookup k)
    (hk' : ∀ k, backend.dget D keyName k = (bucketOfEnts ents').lookup k) :
    ∀ e ∈ ents, e ∈ ents' := by
  intro e he
  have h1 : (bucketOfEnts ents).lookup (revBytes e.rev e.tomb) = some (kvEncode e.kv) :=
    (bucketOfEnts_lookup_iff L hb hs _ _).2 (List.mem_map.2 ⟨e, he, rfl⟩)
  rw [← hk, hk'] at h1
  obtain ⟨e', he', hp⟩ := List.mem_map.1 ((bucketOfEnts_lookup_iff L' hb' hs' _ _).1 h1)
  have hp1 : revBytes e'.rev e'.tomb = revBytes e.rev e.tomb := congrArg Prod.fst hp
  have hp2 : kvEncode e'.kv = kvEncode e.kv := congrArg Prod.snd hp
  obtain ⟨ht, hr⟩ := revBytes_inj _ _ _ _ hp1
  have hkv := kvEncode_injective hp2
  have hee : e' = e := by
    cases e; cases e'
    simp only at ht hr hkv
    subst ht; subst hr; subst hkv; rfl
  exact hee ▸ he'

/-- **The image's entries are a function of the bucket**: two images (of any logs) with the same
`Key` bucket have the same entries (`revBytes` and `kvEncode` injective; each list sorted by
revision). -/
theorem ents_eq_of_bucket {D : backend.Data} {L L' : Log} {ents ents' : List KvEnt}
    (hb : LogB L) (hb' : LogB L') (hs : ents.Sublist (logEnts L 0 L.length))
    (hs' : ents'.Sublist (logEnts L' 0 L'.length))
    (hk : ∀ k, backend.dget D keyName k = (bucketOfEnts ents).lookup k)
    (hk' : ∀ k, backend.dget D keyName k = (bucketOfEnts ents').lookup k) :
    ents = ents' := by
  have hsrt := (logEnts_codes_sorted L hb.1 hb.2 0 L.length).sublist hs
  have hsrt' := (logEnts_codes_sorted L' hb'.1 hb'.2 0 L'.length).sublist hs'
  refine pairwise_eq_of_mem (R := fun (e e' : KvEnt) => revCode e.rev < revCode e'.rev) ?_ ?_ hsrt hsrt' ?_
  · intro a h
    omega
  · intro a b h1 h2
    omega
  · intro x
    exact ⟨image_ent_mem hb hb' hs hs' hk hk' x, image_ent_mem hb' hb hs' hs hk' hk x⟩

/-! ## Step 3: a sorted state is determined by its lookups -/

/-- **Two sorted states with the same key-value at every key are equal.** -/
theorem sorted_eq_of_findKey {s s' : List EtcdKv} (hs : s.Pairwise etcdKvLess)
    (hs' : s'.Pairwise etcdKvLess) (h : ∀ k, findKey k s = findKey k s') : s = s' := by
  refine pairwise_eq_of_mem (R := etcdKvLess) (fun a => go.goStringLt_irrefl a.key)
    (fun a b h1 h2 => go.goStringLt_asymm h1 h2) hs hs' (fun v => ?_)
  have e1 := findKey_iff_sorted hs v.key v
  have e2 := findKey_iff_sorted hs' v.key v
  rw [h] at e1
  exact ⟨fun hv => (e2.1 (e1.2 ⟨hv, rfl⟩)).1, fun hv => (e1.1 (e2.2 ⟨hv, rfl⟩)).1⟩

end pure


/-! ## The compaction revision and the length (B8) -/

section pure
variable [GooseExts]

/-- A compaction record's bytes determine it (`RevToBytes` is injective, `revBytes_inj`). -/
theorem recBytes_inj {x y : Option w64} (h : mvcc.recBytes x = mvcc.recBytes y) : x = y := by
  cases x with
  | none => cases y with
    | none => rfl
    | some b => simp [mvcc.recBytes] at h
  | some a => cases y with
    | none => simp [mvcc.recBytes] at h
    | some b =>
      simp only [mvcc.recBytes, Option.map_some, Option.some.injEq] at h
      have := (mvcc.revBytes_inj _ _ _ _ h).2
      cases this; rfl

/-- `revCode` is injective (the sub-revision is below `2 ^ 64`). -/
theorem revCode_inj {a b : mvcc.Rev} (h : mvcc.revCode a = mvcc.revCode b) : a = b := by
  unfold mvcc.revCode at h
  have ha := a.sub.isLt
  have hb := b.sub.isLt
  have hm : a.main.toNat = b.main.toNat := by omega
  have hs : a.sub.toNat = b.sub.toNat := by omega
  cases a; cases b
  simp only at hm hs
  rw [BitVec.eq_of_toNat_eq hm, BitVec.eq_of_toNat_eq hs]

/-- Two lists of entries sorted by revision, with the same revisions, end at the same revision. -/
theorem getLast_rev_eq {l l' : List mvcc.KvEnt}
    (hs : l.Pairwise (fun e e' => mvcc.revCode e.rev < mvcc.revCode e'.rev))
    (hs' : l'.Pairwise (fun e e' => mvcc.revCode e.rev < mvcc.revCode e'.rev))
    (h1 : ∀ e ∈ l, ∃ e' ∈ l', e'.rev = e.rev) (h2 : ∀ e' ∈ l', ∃ e ∈ l, e.rev = e'.rev) :
    l.getLast?.map (·.rev) = l'.getLast?.map (·.rev) := by
  cases hl : l.getLast? with
  | none =>
    have hl0 : l = [] := List.getLast?_eq_none_iff.1 hl
    cases hl' : l'.getLast? with
    | none => rfl
    | some f =>
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hl'
      obtain ⟨e, he, -⟩ := h2 f (by simp)
      rw [hl0] at he; cases he
  | some e =>
    have he : e ∈ l := by obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hl; simp
    obtain ⟨e', he', hee'⟩ := h1 e he
    cases hl' : l'.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff.1 hl'] at he'; cases he'
    | some f =>
      have hf : f ∈ l' := by obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hl'; simp
      obtain ⟨g, hg, hgf⟩ := h2 f hf
      have c1 : mvcc.revCode f.rev ≤ mvcc.revCode e.rev := by
        rcases mvcc.pairwise_getLast hs hg hl with h | h
        · subst h; simp [hgf]
        · rw [← hgf]; exact Nat.le_of_lt h
      have c2 : mvcc.revCode e.rev ≤ mvcc.revCode f.rev := by
        rcases mvcc.pairwise_getLast hs' he' hl' with h | h
        · subst h; simp [hee']
        · rw [← hee']; exact Nat.le_of_lt h
      simp only [Option.map_some, Option.some.injEq]
      exact revCode_inj (Nat.le_antisymm c2 c1)

/-- The entries an image's `Key` bucket holds have the revisions the bucket's keys say. -/
theorem image_ents_revs {D : backend.Data} {L L' : mvcc.Log} {ents ents' : List mvcc.KvEnt}
    (hb : mvcc.LogB L) (hb' : mvcc.LogB L') (hs : ents.Sublist (mvcc.logEnts L 0 L.length))
    (hs' : ents'.Sublist (mvcc.logEnts L' 0 L'.length))
    (hk : ∀ k, backend.dget D mvcc.keyName k = (mvcc.bucketOfEnts ents).lookup k)
    (hk' : ∀ k, backend.dget D mvcc.keyName k = (mvcc.bucketOfEnts ents').lookup k) :
    ∀ e ∈ ents, ∃ e' ∈ ents', e'.rev = e.rev := by
  intro e he
  have h1 : (mvcc.bucketOfEnts ents).lookup (mvcc.revBytes e.rev e.tomb) = some (mvcc.kvEncode e.kv) :=
    (mvcc.bucketOfEnts_lookup_iff L hb hs _ _).2 (List.mem_map.2 ⟨e, he, rfl⟩)
  rw [← hk, hk'] at h1
  obtain ⟨e', he', hp⟩ := List.mem_map.1 ((mvcc.bucketOfEnts_lookup_iff L' hb' hs' _ _).1 h1)
  exact ⟨e', he', (mvcc.revBytes_inj _ _ _ _ (congrArg Prod.fst hp)).2⟩

/-- **An image's bytes determine its compaction revision and its log's length** (B8; I-B: what `restore()` reads,
`kvstore.go:330-391`: the compaction records and the last surviving revision). -/
theorem imageOk_crev_len {D : backend.Data} {L L' : mvcc.Log} {c c' : Int} {u u' : Bool}
    (h : mvcc.snap.imageOk D L c u) (h' : mvcc.snap.imageOk D L' c' u') :
    c = c' ∧ L.length = L'.length := by
  obtain ⟨rc, ents, hk, hfin, hsch, -, -, hcut, hrc, -, hmax, hb, -, -⟩ := h
  obtain ⟨rc', ents', hk', hfin', hsch', -, -, hcut', hrc', -, hmax', hb', -, -⟩ := h'
  have hrr : rc = rc' := by
    have e1 := recBytes_inj (hfin.symm.trans hfin')
    have e2 := recBytes_inj (hsch.symm.trans hsch')
    cases rc; cases rc'; simp only at e1 e2; subst e1; subst e2; rfl
  subst hrr
  refine ⟨hrc.symm.trans hrc', ?_⟩
  have hsrt := ((mvcc.logEnts_codes_sorted L hb.1 hb.2 0 L.length).sublist hcut.1)
  have hsrt' := ((mvcc.logEnts_codes_sorted L' hb'.1 hb'.2 0 L'.length).sublist hcut'.1)
  have hlast := getLast_rev_eq hsrt hsrt' (image_ents_revs hb hb' hcut.1 hcut'.1 hk hk')
    (image_ents_revs hb' hb hcut'.1 hcut.1 hk' hk)
  have hr : mvcc.restoreLastRev ents = mvcc.restoreLastRev ents' := by
    unfold mvcc.restoreLastRev
    cases h1 : ents.getLast? <;> cases h2 : ents'.getLast? <;> rw [h1, h2] at hlast <;> simp at hlast
    all_goals first
      | rfl
      | (simp only [hlast])
  rw [hr] at hmax
  omega


/-- **A backend's `Key` bucket determines the store's current state** (I-B; what `restore()` relies on,
`kvstore.go:365-423`): two logs a backend is an mvcc image of (`snap.imageOk`, any compaction revisions and
resume flags) have the same final state. -/
theorem imageOk_stateAfter_det {D : backend.Data} {L L' : mvcc.Log} {c c' : Int} {u u' : Bool}
    (h : mvcc.snap.imageOk D L c u) (h' : mvcc.snap.imageOk D L' c' u') :
    mvcc.stateAfter L = mvcc.stateAfter L' := by
  obtain ⟨-, ents, hk, -, -, -, -, hcut, -, -, -, hb, hwf, R, hR, -⟩ := h
  obtain ⟨-, ents', hk', -, -, -, -, hcut', -, -, -, hb', hwf', R', hR', -⟩ := h'
  have hne : L ≠ [] := by intro h0; rw [h0] at hR; cases hR
  have hne' : L' ≠ [] := by intro h0; rw [h0] at hR'; cases hR'
  have hwfL : mvcc.LogWf L := ⟨hwf.1 hne, hwf.2⟩
  have hwfL' : mvcc.LogWf L' := ⟨hwf'.1 hne', hwf'.2⟩
  have he : ents = ents' := mvcc.ents_eq_of_bucket hb hb' hcut.1 hcut'.1 hk hk'
  subst he
  apply mvcc.sorted_eq_of_findKey (mvcc.stateAfter_sorted L) (mvcc.stateAfter_sorted L')
  intro k
  rw [mvcc.imgApply_cut L c ents hb hwfL hcut k, mvcc.imgApply_cut L' c' ents hb' hwfL' hcut' k]


end pure

end mvcc
end EtcdGrove
end Perennial
