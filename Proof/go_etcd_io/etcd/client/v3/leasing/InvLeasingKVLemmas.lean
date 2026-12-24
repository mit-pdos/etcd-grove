/-
Lemmas about the leasing KV's vocabulary (`InvLeasingKV.lean`): the KV's part of the cache's lock
(`leasingX`: what a reader learns, the steps of the log), and the wait group (`get`'s `Add(1)`
and its goroutine's `Done()`, after `InvCache.lean`'s). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingKV
public import Proof.go_etcd_io.etcd.client.v3.leasing.PoolLoans

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.leasing go_etcd_io.etcd.api.v3

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.leasing.Assumptions]

/-! ## The KV's part of the cache's lock -/

/-- **A reader learns that the state it read is in the log** (`lcPeek`, for the cache's readers). -/
theorem leasingX_peek (lkv : Loc) (γ : LeasingNames) :
    ⊢ lcPeek (GF := GF) (leasingX lkv γ) (leasingSeen γ) := by
  unfold lcPeek
  iintro !>
  iintro %st %q HX
  unfold leasingX leasingXBody
  icases HX with ⟨%x, Hs, Hsc, Hl, %Hlast, Hn, #Hso, #Hsco, Hm, %Hmok⟩
  ihave #Hlb := monoListLbOwn_get γ.log q x.2.2.1 $$ Hl
  have hi : x.2.2.1[x.2.2.1.length - 1]? = some st := by
    rw [← List.getLast?_eq_getElem?]; exact Hlast
  ihave #Hidx := monoListIdxOwn_get (x.2.2.1.length - 1) st hi $$ Hlb
  isplitl
  · iexists x
    iframe
    iframe #
    ipureintro; exact ⟨Hlast, Hmok⟩
  · imodintro
    unfold leasingSeen
    iexists _
    iexact Hidx

/-- **`guardKeys`' loop**, after the operations `done`: the keys in the map `m` are guarded by the
comparisons `ms`, and those that `done` names are in it. -/
def GuardedKeys (γ : LeasingNames) (pfx : GoString) (K : GoString → Bool)
    (F : GoString → Option LeaseVal) (done : List OpFull) (ms : List CmpModel)
    (m : GMap GoString Bool) : Prop :=
  (∀ k ∈ γ.keys, K k = true → (m !! k).getD false = true →
    ∃ g, compareM (cmpKeyM .create (pfx ++ k)) .lt (.num g) ∈ ms ∧ guardRev (F k) g) ∧
  ∀ o ∈ done, ∀ k, opNames k o → (m !! k).getD false = true

theorem guardedKeys_nil (γ : LeasingNames) (pfx : GoString) (K : GoString → Bool)
    (F : GoString → Option LeaseVal) : GuardedKeys γ pfx K F [] [] ∅ :=
  ⟨fun k _ _ h => by simp at h, fun _ h => by cases h⟩

theorem guardedKeys_skip {γ : LeasingNames} {pfx : GoString} {K : GoString → Bool}
    {F : GoString → Option LeaseVal} {done : List OpFull} {ms : List CmpModel}
    {m : GMap GoString Bool} {o : OpFull} (h : GuardedKeys γ pfx K F done ms m)
    (ho : (∀ k, ¬ opNames k o) ∨ (m !! o.key).getD false = true) :
    GuardedKeys γ pfx K F (done ++ [o]) ms m := by
  refine ⟨h.1, fun o' ho' k hn => ?_⟩
  rcases List.mem_append.1 ho' with ho' | ho'
  · exact h.2 o' ho' k hn
  · rw [List.mem_singleton.1 ho'] at hn
    rcases ho with ho | ho
    · exact absurd hn (ho k)
    · rw [← hn.2.2]; exact ho

theorem guardedKeys_add {γ : LeasingNames} {pfx : GoString} {K : GoString → Bool}
    {F : GoString → Option LeaseVal} {done : List OpFull} {ms : List CmpModel}
    {m : GMap GoString Bool} {o : OpFull} {g : w64} (h : GuardedKeys γ pfx K F done ms m)
    (hc : o.key ∈ γ.keys → K o.key = true → guardRev (F o.key) g) :
    GuardedKeys γ pfx K F (done ++ [o]) 
      (ms ++ [compareM (cmpKeyM .create (pfx ++ o.key)) .lt (.num g)]) (m.insert o.key true) := by
  have hl : ∀ k, (m.insert o.key true) !! k = if k = o.key then some true else m !! k := by
    intro k
    by_cases hk : k = o.key
    · subst hk; simpa using (GMap.lookup_insert _ _ _ : (m.insert o.key true) !! o.key = _)
    · simpa [hk] using (GMap.lookup_insert_ne _ _ (Ne.symm hk) : (m.insert o.key true) !! k = _)
  constructor
  · intro k hk hK hm
    by_cases hkk : k = o.key
    · subst hkk
      exact ⟨g, List.mem_append_right _ (List.mem_singleton.2 rfl), hc hk hK⟩
    · rw [hl k] at hm
      obtain ⟨g', h1, h2⟩ := h.1 k hk hK (by simpa [hkk] using hm)
      exact ⟨g', List.mem_append_left _ h1, h2⟩
  · intro o' ho' k hn
    rw [hl k]
    by_cases hkk : k = o.key
    · simp [hkk]
    · rcases List.mem_append.1 ho' with ho' | ho'
      · simpa [hkk] using h.2 o' ho' k hn
      · rw [List.mem_singleton.1 ho'] at hn; exact absurd hn.2.2.symm hkk

theorem guardedKeys_named {γ : LeasingNames} {pfx : GoString} {K : GoString → Bool}
    {F : GoString → Option LeaseVal} {done : List OpFull} {ms : List CmpModel}
    {m : GMap GoString Bool} (h : GuardedKeys γ pfx K F done ms m) :
    ToksGuarded γ pfx K done F ms :=
  fun k hk hK o ho hn => h.1 k hk hK (h.2 o ho k hn)

/-- The tokens' values, read against the ghost map's authority. -/
theorem toksL_lookup (g : GName) (q : Qp) (m : GMap GoString (Option LeaseVal))
    (K : GoString → Bool) (F : GoString → Option LeaseVal) : ∀ l : List GoString,
    ghostMapAuth (GF := GF) g q m ∗ ([∗list] k ∈ l, if K k = true then k ↪[g] F k else True) ⊢
      ⌜∀ k ∈ l, K k = true → m !! k = some (F k)⌝
  | [] => by iintro -; ipureintro; intro k hk; cases hk
  | k0 :: l => by
    iintro ⟨Ha, Hl⟩
    icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨H0, Hl⟩
    ihave %h0 : ⌜K k0 = true → m !! k0 = some (F k0)⌝ $$ [Ha H0]
    · cases hk : K k0
      · ipureintro; intro h; cases h
      · simp only [↓reduceIte]
        ihave %h := ghost_map_lookup $$ Ha H0
        ipureintro; intro _; exact h
    ihave %hl := toksL_lookup g q m K F l $$ [$Ha $Hl]
    ipureintro
    intro k hk hK
    rcases List.mem_cons.1 hk with rfl | hk
    · exact h0 hK
    · exact hl k hk hK

/-- The tokens updated, all at once. -/
theorem toksL_update (g : GName) (K : GoString → Bool) (F F' : GoString → Option LeaseVal) :
    ∀ (l : List GoString) (m : GMap GoString (Option LeaseVal)),
    ghostMapAuth (GF := GF) g 1 m ∗ ([∗list] k ∈ l, if K k = true then k ↪[g] F k else True) ⊢
      |==> ∃ m', ghostMapAuth g 1 m' ∗ ([∗list] k ∈ l, if K k = true then k ↪[g] F' k else True) ∗
        ⌜∀ k, m' !! k = if k ∈ l ∧ K k = true then some (F' k) else m !! k⌝
  | [], m => by
    iintro ⟨Ha, Hl⟩
    imodintro
    iexists m
    iframe Ha
    isplitl [Hl]
    · iapply BigSepL.bigSepL_nil.2; iempintro
    ipureintro; intro k; simp
  | k0 :: l, m => by
    iintro ⟨Ha, Hl⟩
    icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨H0, Hl⟩
    cases hk : K k0
    · imod toksL_update g K F F' l m $$ [$Ha $Hl] with ⟨%m', Ha, Hl, %Hm⟩
      imodintro
      iexists m'
      iframe Ha
      isplitl [Hl]
      · iapply BigSepL.bigSepL_cons.2
        rw [hk]
        simp only [Bool.false_eq_true, ↓reduceIte]
        iframe
      ipureintro
      intro k
      rw [Hm k]
      by_cases h : k = k0
      · subst h; simp [hk]
      · simp [h]
    · simp only [↓reduceIte]
      imod ghost_map_update (F' k0) $$ Ha H0 with ⟨Ha, H0⟩
      imod toksL_update g K F F' l _ $$ [$Ha $Hl] with ⟨%m', Ha, Hl, %Hm⟩
      imodintro
      iexists m'
      iframe Ha
      isplitl [H0 Hl]
      · iapply BigSepL.bigSepL_cons.2
        rw [hk]
        simp only [↓reduceIte]
        iframe
      ipureintro
      intro k
      rw [Hm k]
      by_cases h : k = k0
      · subst h
        have : (m.insert k (F' k)) !! k = some (F' k) := GMap.lookup_insert _ _ _
        simp [hk, this]
      · have : (m.insert k0 (F' k0)) !! k = m !! k := GMap.lookup_insert_ne _ _ (Ne.symm h)
        rw [this]; simp [h]

/-- The tokens of the keys `l`, made with no entry each. -/
theorem toksL_alloc : ∀ l : List GoString, l.Nodup →
    ⊢ |==> ∃ (g : GName) (m : GMap GoString (Option LeaseVal)), ghostMapAuth (GF := GF) g 1 m ∗
      ([∗list] k ∈ l, k ↪[g] (none : Option LeaseVal)) ∗
      ⌜∀ k v, m !! k = some v → k ∈ l ∧ v = none⌝
  | [], _ => by
    imod ghost_map_alloc_empty (GF := GF) (K := GoString) (V := Option LeaseVal) with ⟨%g, Ha⟩
    imodintro
    iexists g, ∅
    iframe Ha
    isplitl []
    · iapply BigSepL.bigSepL_nil.2; iempintro
    ipureintro; intro k v h; simp at h
  | k0 :: l, hn => by
    obtain ⟨hn0, hnl⟩ := List.nodup_cons.1 hn
    imod toksL_alloc l hnl with ⟨%g, %m, Ha, Hl, %hm⟩
    have h0 : m.lookup k0 = none := by
      cases h : m.lookup k0 with
      | none => rfl
      | some v => exact absurd (hm k0 v h).1 hn0
    imod ghost_map_insert k0 (none : Option LeaseVal) h0 $$ Ha with ⟨Ha, H0⟩
    imodintro
    iexists g, _
    iframe Ha
    isplitl [H0 Hl]
    · iapply BigSepL.bigSepL_cons.2; iframe
    ipureintro
    intro k v h
    by_cases hk : k = k0
    · subst hk
      have : (m.insert k none) !! k = some (none : Option LeaseVal) := GMap.lookup_insert _ _ _
      rw [this] at h; cases h; exact ⟨List.mem_cons_self, rfl⟩
    · have : (m.insert k0 none) !! k = m !! k := GMap.lookup_insert_ne _ _ (Ne.symm hk)
      rw [this] at h
      exact ⟨List.mem_cons_of_mem _ (hm k v h).1, (hm k v h).2⟩

/-- **A reader of the cache with tokens** learns that they hold of the state it reads. -/
theorem leasingX_toks (lkv : Loc) (γ : LeasingNames) (st : LeaseCacheSt) (q : Qp)
    (K : GoString → Bool) (F : GoString → Option LeaseVal) :
    leasingX (GF := GF) lkv γ st q ∗ leasingToks γ K F ⊢
      ⌜∀ k ∈ γ.keys, K k = true → KeyOk st k (F k)⌝ := by
  unfold leasingX leasingXBody leasingToks
  iintro ⟨⟨%x, -, -, -, -, -, -, -, Hm, %Hmok⟩, Ht⟩
  ihave %h := toksL_lookup γ.km q x.2.2.2 K F γ.keys $$ [$Hm $Ht]
  ipureintro
  intro k hk hK
  exact (Hmok k _ (h k hk hK)).2

/-- **A step of the cache under tokens**, from `st` to `st'` (the log gains `st'` after `st`): each
key of the caller's gets a value that holds of `st'`, chosen from the one it had (`R`); the other
keys' values must survive the step. -/
theorem leasingX_toks_step (lkv : Loc) (γ : LeasingNames) (st st' : LeaseCacheSt)
    (K : GoString → Bool) (F : GoString → Option LeaseVal)
    (R : GoString → Option LeaseVal → Option LeaseVal → Prop)
    (h1 : ∀ k ∈ γ.keys, K k = true → KeyOk st k (F k) → ∃ v', KeyOk st' k v' ∧ R k (F k) v')
    (h2 : ∀ k ∈ γ.keys, K k = false → ∀ v, KeyOk st k v → KeyOk st' k v) :
    leasingX (GF := GF) lkv γ st 1 ∗ leasingToks γ K F ⊢ |==> ∃ F' : GoString → Option LeaseVal,
      leasingX lkv γ st' 1 ∗ leasingToks γ K F' ∗ leasingStep γ st st' ∗
      ⌜∀ k ∈ γ.keys, K k = true → KeyOk st k (F k) ∧ KeyOk st' k (F' k) ∧ R k (F k) (F' k)⌝ := by
  iintro ⟨HX, Ht⟩
  ihave %Hok := leasingX_toks lkv γ st 1 K F $$ [$HX $Ht]
  have hch : ∀ k, ∃ v', k ∈ γ.keys → K k = true → KeyOk st' k v' ∧ R k (F k) v' := by
    intro k
    by_cases hk : k ∈ γ.keys ∧ K k = true
    · obtain ⟨v', hv'⟩ := h1 k hk.1 hk.2 (Hok k hk.1 hk.2)
      exact ⟨v', fun _ _ => hv'⟩
    · exact ⟨none, fun a b => absurd ⟨a, b⟩ hk⟩
  obtain ⟨F', hF'⟩ := Classical.axiomOfChoice hch
  unfold leasingX leasingXBody leasingToks
  icases HX with ⟨%x, Hs, Hsc, Hl, %Hlast, Hn, #Hso, #Hsco, Hm, %Hmok⟩
  imod toksL_update γ.km K F F' γ.keys x.2.2.2 $$ [$Hm $Ht] with ⟨%m', Hm, Ht, %Hm'⟩
  have hmok' : TokMapOk γ st' m' := by
    intro k v hkv
    rw [Hm' k] at hkv
    split at hkv
    · rename_i h; cases hkv; exact ⟨h.1, (hF' k h.1 h.2).1⟩
    · rename_i h
      obtain ⟨hk, hko⟩ := Hmok k v hkv
      refine ⟨hk, h2 k hk ?_ v hko⟩
      cases hK : K k
      · rfl
      · exact absurd ⟨hk, hK⟩ h
  imod monoListAuthOwn_update_app (γ := γ.log) [st'] $$ Hl with ⟨Hl, #Hlb⟩
  have hne : x.2.2.1 ≠ [] := by intro h; rw [h] at Hlast; simp at Hlast
  have hi : x.2.2.1[x.2.2.1.length - 1]? = some st := by
    rw [← List.getLast?_eq_getElem?]; exact Hlast
  have hi2 : (x.2.2.1 ++ [st'])[x.2.2.1.length - 1 + 1]? = some st' := by
    have := List.length_pos_iff.mpr hne
    rw [show x.2.2.1.length - 1 + 1 = x.2.2.1.length by omega]; simp
  have hi1' : (x.2.2.1 ++ [st'])[x.2.2.1.length - 1]? = some st := by
    rw [List.getElem?_append_left (by have := List.length_pos_iff.mpr hne; omega)]; exact hi
  ihave #H1 := monoListIdxOwn_get (x.2.2.1.length - 1) st hi1' $$ Hlb
  ihave #H2 := monoListIdxOwn_get (x.2.2.1.length - 1 + 1) st' hi2 $$ Hlb
  imodintro
  iexists F'
  isplitl [Hs Hsc Hl Hn Hm]
  · iexists (x.1, x.2.1, x.2.2.1 ++ [st'], m')
    iframe
    iframe #
    ipureintro; exact ⟨by simp, hmok'⟩
  iframe Ht
  isplitr
  · unfold leasingStep
    iexists _
    iframe #
  · ipureintro
    intro k hk hK
    exact ⟨Hok k hk hK, (hF' k hk hK).1, (hF' k hk hK).2⟩

/-- No key's token: nothing. -/
theorem leasingToks_nil (γ : LeasingNames) (F : GoString → Option LeaseVal) :
    ⊢ leasingToks (GF := GF) γ (fun _ => false) F := by
  unfold leasingToks
  generalize γ.keys = l
  induction l with
  | nil => iapply BigSepL.bigSepL_nil.2; iempintro
  | cons k l ih =>
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · iapply ih

/-- With no keys chosen at `NewKV`, any tokens are free: the specs promise what they would without. -/
theorem leasingToks_untracked (γ : LeasingNames) (h : γ.keys = []) (K : GoString → Bool)
    (F : GoString → Option LeaseVal) : ⊢ leasingToks (GF := GF) γ K F := by
  unfold leasingToks
  rw [h]
  iapply BigSepL.bigSepL_nil.2; iempintro

/-- The values matter only on the caller's keys. -/
theorem leasingToks_congr (γ : LeasingNames) (K : GoString → Bool)
    (F F' : GoString → Option LeaseVal) (h : ∀ k ∈ γ.keys, K k = true → F k = F' k) :
    leasingToks (GF := GF) γ K F ⊢ leasingToks γ K F' := by
  unfold leasingToks
  refine BigSepL.bigSepL_mono fun {i k} hk => ?_
  cases hK : K k
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
  · simp only [↓reduceIte]; rw [h k (List.mem_of_getElem? hk) hK]

/-- **Tokens split** between callers, by any test `P` on the keys (and join back). -/
theorem leasingToks_split (γ : LeasingNames) (K P : GoString → Bool)
    (F : GoString → Option LeaseVal) :
    leasingToks (GF := GF) γ K F ⊣⊢
      leasingToks γ (fun k => K k && P k) F ∗ leasingToks γ (fun k => K k && !P k) F := by
  have hk : ∀ k, (if K k = true then (k ↪[γ.km] F k : IProp GF) else iprop(True)) ⊣⊢
      (if (K k && P k) = true then k ↪[γ.km] F k else iprop(True)) ∗
        (if (K k && !P k) = true then k ↪[γ.km] F k else iprop(True)) := by
    intro k
    cases K k <;> cases P k <;>
      simp only [Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.and_self,
        Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] <;> constructor
    all_goals first
      | (iintro ⟨H1, H2⟩; first | iexact H1 | iexact H2)
      | (iintro H; isplitl [H] <;> (first | iexact H | itrivial); done)
      | (iintro H; isplitl [] <;> (first | iexact H | itrivial); done)
  unfold leasingToks
  constructor
  · refine .trans (BigSepL.bigSepL_mono_of_forall fun {_ k} => (hk k).1) BigSepL.bigSepL_sep_eqv.1
  · refine .trans BigSepL.bigSepL_sep_eqv.2 (BigSepL.bigSepL_mono_of_forall fun {_ k} => (hk k).2)

/-- **A step of the cache that needs no token** (the monitors' evictions; `KeepKeys`). -/
theorem leasingX_step (lkv : Loc) (γ : LeasingNames) (st st' : LeaseCacheSt) (h : KeepKeys st st') :
    leasingX (GF := GF) lkv γ st 1 ==∗ leasingX lkv γ st' 1 ∗ leasingStep γ st st' := by
  iintro HX
  ihave Ht := leasingToks_nil (GF := GF) γ (fun _ => none)
  imod leasingX_toks_step lkv γ st st' (fun _ => false) (fun _ => none) (fun _ _ _ => True)
    (fun _ _ hK => by cases hK) (fun k _ _ v hv => h k v hv) $$ [$HX $Ht] with ⟨%_, HX, -, Hs, -⟩
  imodintro
  iframe

/-- The step premise of the cache's writers (`Evict`, `Add`, `Delete`, ...), for the transition `f`. -/
theorem leasingX_stepF (lkv : Loc) (γ : LeasingNames) (f : LeaseCacheSt → LeaseCacheSt)
    (h : ∀ st, KeepKeys st (f st)) :
    ⊢ ∀ st : LeaseCacheSt, leasingX (GF := GF) lkv γ st 1 ={⊤}=∗
      leasingX lkv γ (f st) 1 ∗ leasingStep γ st (f st) := by
  iintro %st HX
  imod leasingX_step lkv γ st (f st) (h st) $$ HX with ⟨HX, Hs⟩
  imodintro
  iframe

/-- The KV's part does not depend on the waiter channels (`Lock`, `LockRange`, `LockWriteOps`). -/
theorem leasingX_waitc (lkv : Loc) (γ : LeasingNames) :
    ⊢ lcWaitcStep (GF := GF) (leasingX lkv γ) := by
  unfold lcWaitcStep
  iintro !>
  iintro %st %st' %h HX
  imod leasingX_step lkv γ st st' (keepKeys_waitc h) $$ HX with ⟨HX, -⟩
  imodintro
  iexact HX

/-- **A reader with tokens** (`lcPeekR`): the state it read is in the log, and its tokens hold of it. -/
theorem leasingX_peekT (lkv : Loc) (γ : LeasingNames) (K : GoString → Bool)
    (F : GoString → Option LeaseVal) :
    ⊢ lcPeekR (GF := GF) (leasingX lkv γ) (leasingToks γ K F) (leasingSeenT γ K F) := by
  unfold lcPeekR leasingSeenT
  iintro !>
  iintro %st %q HP HX
  ihave %h := leasingX_toks lkv γ st q K F $$ [$HX $HP]
  ihave #Hpeek := leasingX_peek (GF := GF) lkv γ
  unfold lcPeek
  icases Hpeek $$ %st %q HX with ⟨HX, #Hs⟩
  iframe
  imodintro
  iframe #
  ipureintro; exact h

/-- **A step of the cache that changes one key's entry**, `k0`, with its token among the caller's: the
others keep their values, `k0` gets one that holds of `st'`, chosen from the one it had (`R`). -/
theorem leasingX_tok_step (lkv : Loc) (γ : LeasingNames) (st st' : LeaseCacheSt)
    (K : GoString → Bool) (F : GoString → Option LeaseVal) (k0 : GoString)
    (R : Option LeaseVal → Prop) (hK : k0 ∈ γ.keys → K k0 = true)
    (h1 : KeyOk st k0 (F k0) → ∃ v', KeyOk st' k0 v' ∧ R v') (h1' : k0 ∉ γ.keys → ∃ v', R v')
    (h2 : ∀ k v, k ≠ k0 → KeyOk st k v → KeyOk st' k v) :
    leasingX (GF := GF) lkv γ st 1 ∗ leasingToks γ K F ⊢ |==> ∃ v' : Option LeaseVal,
      leasingX lkv γ st' 1 ∗ leasingToks γ K (tokSet F k0 v') ∗ leasingStep γ st st' ∗ ⌜R v'⌝ := by
  iintro ⟨HX, Ht⟩
  imod leasingX_toks_step lkv γ st st' K F
    (fun k v v' => if k = k0 then R v' else v' = v)
    (fun k _ _ hk => by
      by_cases h : k = k0
      · subst h; simpa using h1 hk
      · exact ⟨F k, h2 k _ h hk, by simp [h]⟩)
    (fun k hk hKf v hv => by
      by_cases h : k = k0
      · subst h; rw [hK hk] at hKf; cases hKf
      · exact h2 k v h hv) $$ [$HX $Ht] with ⟨%F', HX, Ht, Hs, %hF⟩
  by_cases hin : k0 ∈ γ.keys
  · have h0 := (hF k0 hin (hK hin)).2.2
    simp only [↓reduceIte] at h0
    imodintro
    iexists F' k0
    iframe
    isplitl
    · iapply leasingToks_congr γ K F' _ ?_ $$ Ht
      intro k hk hKk
      by_cases h : k = k0
      · subst h; rw [tokSet_same]
      · have := (hF k hk hKk).2.2
        simp only [h, ↓reduceIte] at this
        rw [tokSet_ne F h, this]
    · ipureintro; exact h0
  · obtain ⟨v', hv'⟩ := h1' hin
    imodintro
    iexists v'
    iframe
    isplitl
    · iapply leasingToks_congr γ K F' _ ?_ $$ Ht
      intro k hk hKk
      have h : k ≠ k0 := fun h => hin (h ▸ hk)
      have := (hF k hk hKk).2.2
      simp only [h, ↓reduceIte] at this
      rw [tokSet_ne F h, this]
    · ipureintro; exact hv'

/-- What `Lock`'s step leaves of the key's token (`leasingX_lock_step`), for the state `st` it read. -/
def lockToks (γ : LeasingNames) (K : GoString → Bool) (F : GoString → Option LeaseVal)
    (key : GoString) (st : LeaseCacheSt) : IProp GF :=
  iprop(∃ v : Option LeaseVal, leasingToks γ K (tokSet F key v) ∗
    ⌜(v = F key ∨ v = none) ∧ (key ∈ γ.keys → KeyOk st key v) ∧
      (st.entries !! key = none → v = none)⌝)

/-- After an error the tokens are as they were, or the key's is `none`. -/
theorem toksKept_set {γ : LeasingNames} {K : GoString → Bool} {F : GoString → Option LeaseVal}
    {k0 : GoString} {v : Option LeaseVal} (hv : v = F k0 ∨ v = none) :
    ToksKept γ K F (tokSet F k0 v) := by
  intro k _ _
  by_cases h : k = k0
  · subst h; rw [tokSet_same]; exact hv
  · left; exact tokSet_ne F h v

/-- **A write's step on the key's entry** (`modify`): the token follows the change, or is `none`. -/
theorem leasingX_modify_step (lkv : Loc) (γ : LeasingNames) (st : LeaseCacheSt)
    (K : GoString → Bool) (F : GoString → Option LeaseVal) (key : GoString)
    (f : LeaseEntry → LeaseEntry) (g : LeaseVal → LeaseVal) (hK : key ∈ γ.keys → K key = true)
    (hf : ∀ e, (f e).val = g e.val) (hg : ∀ v, (g v).li = v.li) :
    leasingX (GF := GF) lkv γ st 1 ∗ leasingToks γ K F ⊢ |==> ∃ v' : Option LeaseVal,
      leasingX lkv γ (st.modify key f) 1 ∗ leasingToks γ K (tokSet F key v') ∗
      leasingStep γ st (st.modify key f) ∗
      ⌜v' = none ∨ ∃ w, F key = some w ∧ v' = some (g w)⌝ :=
  leasingX_tok_step lkv γ st (st.modify key f) K F key
    (fun v' => v' = none ∨ ∃ w, F key = some w ∧ v' = some (g w)) hK
    (fun h => keyOk_modify key f g hf hg st h) (fun _ => ⟨none, Or.inl rfl⟩)
    (fun _ _ hk h => keyOk_modify_ne (Ne.symm hk) f st h)

/-- `Lock`'s step with the key's token: it holds of the state `st` that `Lock` read, and is `none` if
the key has no entry there. -/
theorem leasingX_lock_step (lkv : Loc) (γ : LeasingNames) (K : GoString → Bool)
    (F : GoString → Option LeaseVal) (key : GoString) (hK : key ∈ γ.keys → K key = true) :
    leasingToks (GF := GF) γ K F ⊢ ∀ (st st' : LeaseCacheSt), ⌜WaitcOnly st st'⌝ -∗
      leasingX lkv γ st 1 ={⊤}=∗ leasingX lkv γ st' 1 ∗ lockToks γ K F key st := by
  unfold lockToks
  iintro Ht %st %st' %hw HX
  imod leasingX_tok_step lkv γ st st' K F key
    (fun v => (v = F key ∨ v = none) ∧ (key ∈ γ.keys → KeyOk st key v) ∧
      (st.entries !! key = none → v = none)) hK
    (fun h => by
      cases he : st.entries !! key with
      | none =>
        exact ⟨none, keepKeys_waitc hw key none (keyOk_none he), Or.inr rfl,
          fun _ => keyOk_none he, fun _ => rfl⟩
      | some e =>
        exact ⟨F key, keepKeys_waitc hw key _ h, Or.inl rfl, fun _ => h, fun h => by cases h⟩)
    (fun hin => ⟨none, Or.inr rfl, fun h => absurd h hin, fun _ => rfl⟩)
    (fun k v _ h => keepKeys_waitc hw k v h) $$ [$HX $Ht] with ⟨%v, HX, Ht, -, %hR⟩
  imodintro
  iframe HX
  iexists v
  iframe Ht
  ipureintro; exact hR

/-- `Evict`'s step with the key's token: it becomes `none`. -/
theorem leasingX_evict_step (lkv : Loc) (γ : LeasingNames) (K : GoString → Bool)
    (F : GoString → Option LeaseVal) (key : GoString) (hK : key ∈ γ.keys → K key = true) :
    leasingToks (GF := GF) γ K F ⊢ ∀ (st : LeaseCacheSt) (t : time.Time),
      leasingX lkv γ st 1 ={⊤}=∗ leasingX lkv γ (st.evict key t) 1 ∗
        leasingToks γ K (tokSet F key none) := by
  iintro Ht %st %t HX
  imod leasingX_tok_step lkv γ st (st.evict key t) K F key (fun v => v = none) hK
    (fun _ => ⟨none, keyOk_evict key t st, rfl⟩) (fun _ => ⟨none, rfl⟩)
    (fun k v _ h => keepKeys_evict key t st k v h) $$ [$HX $Ht] with ⟨%v, HX, Ht, -, %hR⟩
  subst hR
  imodintro
  iframe

/-- **The `session` field** under the cache's lock (any fraction): its value `s`, what a set
session gives (`sessionOk`), `sessionReady` if it is set, and the way back. -/
theorem leasingX_session (lkv : Loc) (γ : LeasingNames) (st : LeaseCacheSt) (q : Qp) :
    leasingX (GF := GF) lkv γ st q ⊢ ∃ s : Loc,
      structFieldRef leasingKV go!"session" lkv ↦{DFrac.own q.half} s ∗ □ sessionOk γ s ∗
      □ (if s = null then iprop(True) else sessionReady γ) ∗
      (structFieldRef leasingKV go!"session" lkv ↦{DFrac.own q.half} s -∗ leasingX lkv γ st q) := by
  unfold leasingX leasingXBody
  iintro ⟨%x, Hs, Hsc, Hl, %Hlast, Hn, #Hso, #Hsco, Hm, %Hmok⟩
  ihave #Hlb := monoNatLbOwn_get γ.sess q (sessN x.1) $$ Hn
  iexists x.1
  iframe Hs
  iframe #
  isplitr
  · imodintro
    unfold sessN sessionReady
    by_cases h : x.1 = null
    · simp only [h, ↓reduceIte]; itrivial
    · simp only [h, ↓reduceIte]
      iapply (monoNatLbOwn_le 1 (by simp)) $$ Hlb
  iintro Hs
  iexists x
  iframe
  iframe #
  ipureintro; exact ⟨Hlast, Hmok⟩

/-- **The `session` field once a session was set**: it is not nil. -/
theorem leasingX_session_ready (lkv : Loc) (γ : LeasingNames) (st : LeaseCacheSt) (q : Qp) :
    sessionReady (GF := GF) γ ∗ leasingX lkv γ st q ⊢ ∃ s : Loc,
      structFieldRef leasingKV go!"session" lkv ↦{DFrac.own q.half} s ∗ ⌜s ≠ null⌝ ∗
      □ sessionOk γ s ∗
      (structFieldRef leasingKV go!"session" lkv ↦{DFrac.own q.half} s -∗ leasingX lkv γ st q) := by
  unfold leasingX leasingXBody
  iintro ⟨#Hr, %x, Hs, Hsc, Hl, %Hlast, Hn, #Hso, #Hsco, Hm, %Hmok⟩
  unfold sessionReady
  ihave %Hv := monoNatLbOwn_valid γ.sess q (sessN x.1) 1 $$ Hn Hr
  have hne : x.1 ≠ null := by
    intro h; simp [sessN, h] at Hv
  iexists x.1
  iframe Hs
  iframe #
  isplitr
  · ipureintro; exact hne
  iintro Hs
  iexists x
  iframe
  iframe #
  ipureintro; exact ⟨Hlast, Hmok⟩

/-! ## The wait group -/

theorem leasingWg_mask : (↑leasingWgWGN : CoPset) ⊆ ⊤ \ ↑leasingWgN :=
  sync.wg_mask_ndot_ne nroot "leasingWaitGroup" "leasingWgCounter" (by decide)

/-- The "open" token's fractions add up to at most `1`. -/
theorem leasingOpen_excl (γ : LeasingNames) (q : Qp) :
    leasingOpen (GF := GF) γ q ∗ leasingOpen γ 1 ⊢ False := by
  unfold leasingOpen
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives % ⟨Hv, -⟩
  exfalso
  have h1 := Qp.le_iff.1 Hv
  have h2 := q.2
  simp only [Qp.val_add, Qp.val_one] at h1
  grind

theorem leasingWg_ctr_bound {k d n : Nat} {T : Nat} (Hbound : T + leasingWgOwedMax ≤ 2 ^ 31)
    (Hk : k + n < T) (Hd : d ≤ leasingWgOwedMax) : k + d + n < 2 ^ 31 := by
  unfold leasingWgOwedMax at *; omega

/-! ## The pool of the cache's reader slots -/

/-- The leasing KV's pool of its cache's reader slots. -/
theorem isLeasingKV_pool (lkv : Loc) (γ : LeasingNames) (pfx : GoString) :
    isLeasingKV (GF := GF) lkv γ pfx ⊢ threadPool.isThreadPoolL leasingPoolN 1 γ.rp (lkvReader lkv γ pfx) := by
  iintro #Hlkv
  iunfold isLeasingKV at Hlkv
  icases Hlkv with ⟨%_, %_, %_, %_, %_, %_, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hpool, -⟩
  iexact Hpool

/-- **A thread borrows a reader slot** of the leasing KV's cache with its thread token: the pool
takes the token's level 1 (`isThreadPoolL leasingPoolN 1`); the thread keeps its level 0, for the
client's calls (decision 1b, 2026-11-24), and its levels from 2, which `lkv_giveBack` takes back. -/
theorem lkv_borrow (lkv : Loc) (γ : LeasingNames) (pfx : GoString) :
    isLeasingKV (GF := GF) lkv γ pfx ∗ threadTok ⊢
      |={⊤}=> ▷ lkvReader lkv γ pfx ∗ threadPool.ownThreadLoan γ.rp ∗ levelTok 0 ∗
        threadTokFrom 2 := by
  iintro ⟨#Hlkv, Htok⟩
  ihave #Hpool := isLeasingKV_pool lkv γ pfx $$ Hlkv
  icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨H0, Ht1⟩
  icases (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).1 $$ Ht1 with ⟨H1, H2⟩
  imod threadPool.borrowL leasingPoolN 1 γ.rp (lkvReader lkv γ pfx) ⊤ (fun _ _ => CoPset.mem_full)
    $$ [H1] with ⟨Hrd, Hloan⟩
  · iframe #; iframe
  imodintro
  iframe

/-- **A borrowed reader slot given back**, for the thread token (with the levels the thread kept). -/
theorem lkv_giveBack (lkv : Loc) (γ : LeasingNames) (pfx : GoString) :
    isLeasingKV (GF := GF) lkv γ pfx ∗ threadPool.ownThreadLoan γ.rp ∗ lkvReader lkv γ pfx ∗
        levelTok 0 ∗ threadTokFrom 2 ⊢
      |={⊤}=> threadTok := by
  iintro ⟨#Hlkv, Hloan, Hrd, H0, H2⟩
  ihave #Hpool := isLeasingKV_pool lkv γ pfx $$ Hlkv
  imod threadPool.giveBackL leasingPoolN 1 γ.rp (lkvReader lkv γ pfx) ⊤ (fun _ _ => CoPset.mem_full)
    $$ [Hloan Hrd] with H1
  · iframe #; iframe
  imodintro
  iapply (threadTok_level0 (GF := GF)).2
  iframe H0
  iapply (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).2
  iframe

/-- A transaction being built names its leasing KV. -/
theorem ownTxnLeasing_lkv (txn lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (b : LTxnBuild) :
    ownTxnLeasing (GF := GF) txn lkv γ pfx ctx cs b ⊢
      ownTxnLeasing txn lkv γ pfx ctx cs b ∗ isLeasingKV lkv γ pfx := by
  iintro H
  unfold ownTxnLeasing
  icases H with ⟨%t, %B, %csl, %tsl, %esl, %tops, %eops, H1, H2, H3, H4, #Hlkv, H5⟩
  iframe #
  iexists t, B, csl, tsl, esl, tops, eops
  iframe

/-- The pool's namespace is outside the wait-group counter's. -/
theorem leasingPool_mask : (↑leasingPoolN : CoPset) ⊆ ⊤ \ ↑leasingWgN :=
  sync.wg_mask_ndot_ne nroot "leasingReaderPool" "leasingWgCounter" (by decide)

/-- `lkv.wg.Add(1)` (`get`'s, before starting a lease monitor) with a loan receipt of the reader-slot
pool (`R` its resource), with a fraction of the "open" token (no `Close` waits meanwhile): the
receipt is deposited for a running token (the monitor keeps the borrowed slot; the caller receives a
fresh thread token at its `go` statement, `wp_fork_tok_self`). The counter's bound: the deposited
receipts and this one are fewer than the live threads (`threadPool.loansL_lt`). -/
theorem wp_leasingWg_Add (lkv : Loc) (γ : LeasingNames) (q : Qp) (R : IProp GF)
    (Hbound : threadBound GF + leasingWgOwedMax ≤ 2 ^ 31) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ sync.isWaitGroup (lkvWg lkv) γ.wg leasingWgWGN ∗
        inv leasingWgN (leasingWgInv γ) ∗ threadPool.isThreadPoolL leasingPoolN 1 γ.rp R ∗
        leasingOpen γ q ∗ threadPool.ownThreadLoan γ.rp }}
      (App (Val (lkvWg lkv @!! go.GoType.PointerType sync.WaitGroup.ty @!! go!"Add")) (Val #(W64 1)))
    {{ RET #(); leasingWgRunning γ ∗ leasingOpen γ q }} := by
  iintro %Φ ⟨#Hsync, #Hwg, #Hinv, #Hpool, Hopen, Hloan⟩ HΦ
  iapply sync.WaitGroup.wp_Add (lkvWg lkv) (W64 1) γ.wg leasingWgWGN $$ [] [Hopen Hloan HΦ]
  · iframe #
  iinv Hinv with Hi Hclose
  iunfold leasingWgInv at Hi
  icases Hi with ⟨%ctr, %wn, %k, %d, >Hwgo, >Hwt, >Hrun, >Hk, >Hoauth, >Hcap, >Hcauth,
    >%Hctr, >%Hkd, Hwn⟩
  unfold threadPool.ownThreadLoan
  icombine Hk Hloan as Hk
  imod threadPool.loansL_lt leasingPoolN 1 γ.rp R _ leasingPool_mask (k + 1) $$ [Hpool Hk]
    with ⟨%Hlt, Hk⟩
  · iframe #; iexact Hk
  iapply fupd_mask_intro leasingWg_mask
  iintro Hmask
  inext
  icases Hwn with (%Hw0 | ⟨-, Hop1⟩)
  rotate_left
  · iexfalso
    iapply leasingOpen_excl γ q $$ [$Hopen $Hop1]
  subst Hw0
  icombine Hcauth Hcap gives %Hd
  have hb := leasingWg_ctr_bound (n := 1) Hbound Hlt Hd
  have h1 : sint.Z (W32 (sint.Z (W64 1))) = 1 := by decide
  have hc : ((sint.nat ctr : Nat) : Int) = sint.Z ctr := Int.toNat_of_nonneg Hctr
  have hle : sint.Z ctr + 1 ≤ 2 ^ 31 - 1 := by omega
  have hn : sint.nat (ctr + W32 (sint.Z (W64 1))) = sint.nat ctr + 1 := by
    rw [show W32 (sint.Z (W64 1)) = W32 1 from rfl]; word
  iexists ctr
  iframe Hwgo
  isplitr
  · ipureintro; rw [h1]; omega
  iright
  iframe Hwt
  iintro Hwt Hwgo
  imod Hmask with -
  imod ownTokAuth_S γ.wr k $$ Hrun with ⟨Hrun, Hrtok⟩
  imod Hclose $$ [Hwgo Hwt Hrun Hk Hoauth Hcap Hcauth] with -
  · inext
    unfold leasingWgInv
    iexists ctr + W32 (sint.Z (W64 1)), 0, k + 1, d
    rw [hn]
    iframe
    isplitr
    · ipureintro
      have : sint.Z (ctr + W32 (sint.Z (W64 1))) = sint.Z ctr + 1 := by
        rw [show W32 (sint.Z (W64 1)) = W32 1 from rfl]; word
      omega
    isplitr
    · ipureintro; omega
    ileft; ipureintro; rfl
  imodintro
  iapply HΦ
  unfold leasingWgRunning
  iframe

/-- `lkv.wg.Done()` by a goroutine started with `wp_leasingWg_Add`: it gets its loan receipt back
(which, with its slot, the pool exchanges for the thread token it exits with). -/
theorem wp_leasingWg_Done (lkv : Loc) (γ : LeasingNames) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ sync.isWaitGroup (lkvWg lkv) γ.wg leasingWgWGN ∗
        inv leasingWgN (leasingWgInv γ) ∗ leasingWgRunning γ }}
      (App (Val (lkvWg lkv @!! go.GoType.PointerType sync.WaitGroup.ty @!! go!"Done")) (Val #()))
    {{ RET #(); threadPool.ownThreadLoan γ.rp }} := by
  iintro %Φ ⟨#Hsync, #Hwg, #Hinv, Hrtok⟩ HΦ
  iapply sync.WaitGroup.wp_Done (lkvWg lkv) γ.wg leasingWgWGN $$ [] [Hrtok HΦ]
  · iframe #
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro leasingWg_mask
  iintro Hmask
  inext
  iunfold leasingWgInv at Hi
  icases Hi with ⟨%ctr, %wn, %k, %d, Hwgo, Hwt, Hrun, Hk, Hoauth, Hcap, Hcauth,
    %Hctr, %Hkd, Hwn⟩
  unfold leasingWgRunning
  icombine Hrun Hrtok gives %Hle
  have hc : ((sint.nat ctr : Nat) : Int) = sint.Z ctr := Int.toNat_of_nonneg Hctr
  have h1 : 1 ≤ sint.Z ctr := by omega
  have hn : sint.nat (ctr - W32 1) = sint.nat ctr - 1 := by word
  have hz : sint.Z (ctr - W32 1) = sint.Z ctr - 1 := by word
  have hlt : sint.Z ctr < 2 ^ 31 := by word
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  icases ownToks_add_1 1 k' γ.rp $$ Hk with ⟨Hk, Htok⟩
  iexists ctr
  iframe Hwgo
  isplitr
  · ipureintro; omega
  iintro Hwgo
  imod Hmask with -
  imod ownTokAuth_delete_S γ.wr k' $$ Hrun Hrtok with Hrun
  imod Hclose $$ [Hwgo Hwt Hrun Hk Hoauth Hcap Hcauth Hwn] with -
  · inext
    unfold leasingWgInv
    iexists ctr - W32 1, wn, k', d
    rw [hn]
    iframe
    ipureintro
    omega
  imodintro
  iapply HΦ
  unfold threadPool.ownThreadLoan
  iexact Htok

end lemmas

end EtcdGrove
end Perennial
