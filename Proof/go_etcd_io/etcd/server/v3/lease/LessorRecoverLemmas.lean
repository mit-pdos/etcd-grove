/-
**`Recover`'s ghost step** (the lease-expiry plan's S1, 2026-11-04): the leases `initAndRecover`
made join the lessor in place of the old ones. Lean-first (no Rocq counterpart).

Each recovered `*Lease` is registered in the item sets' map with the empty set (as `Grant` registers
a fresh one: `recover_one`, over the list `recover_all`), its locks made; the closers' map is
replaced (the old leases' elements, both halves, deleted; the new ones inserted: `closers_swap`);
the live set set to the records' ids, each meeting the grant guard (`lessor_live_set`); and one
snapshot appended to the history, the recovered leases with no item and their TTLs (`recover_hist`).
In the monotone mode the append keeps `histMono` only when every live id is recovered.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LessorLemmas
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorRecover

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lease

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease

/-! ### The recovered map, pure -/

/-- Two elements of a list whose images are distinct are equal when their images are. -/
theorem nodup_map_inj {α β : Type} (f : α → β) :
    ∀ (xs : List α), (xs.map f).Nodup → ∀ {p q : α}, p ∈ xs → q ∈ xs → f p = f q → p = q
  | [], _, _, _, hp, _, _ => by simp at hp
  | x :: xs, hnd, p, q, hp, hq, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hp with rfl | hp' <;> rcases List.mem_cons.1 hq with rfl | hq'
    · rfl
    · exact absurd (by rw [he]; exact List.mem_map_of_mem hq') hnd.1
    · exact absurd (by rw [← he]; exact List.mem_map_of_mem hp') hnd.1
    · exact nodup_map_inj f xs hnd.2 hp' hq' he

/-- The recovered lease map with a first record, its id not among the others'. -/
theorem recMap_cons (x : (w64 × w64 × w64) × Loc) (xs : List ((w64 × w64 × w64) × Loc))
    (h : x.1.1 ∉ xs.map (·.1.1)) : recMap (x :: xs) = (recMap xs).insert x.1.1 x.2 :=
  foldIns_cons (fun p : (w64 × w64 × w64) × Loc => p.1.1) (fun p => p.2) x xs ∅ h

/-- The recovered lease map's ids are the records'. -/
theorem recMap_isSome (xs : List ((w64 × w64 × w64) × Loc)) (k : w64) :
    ((recMap xs).lookup k).isSome ↔ k ∈ xs.map (·.1.1) := by
  have := foldIns_isSome (fun p : (w64 × w64 × w64) × Loc => p.1.1) (fun p => p.2) k xs ∅
  simp only [GMap.lookup_empty, Option.isSome_none, Bool.false_eq_true, or_false] at this
  exact this

/-- The recovered lease map's entries are the records', the ids distinct. -/
theorem recMap_lookup (xs : List ((w64 × w64 × w64) × Loc)) (k : w64) (l : Loc)
    (hnd : (xs.map (·.1.1)).Nodup) :
    (recMap xs).lookup k = some l ↔ ∃ p ∈ xs, p.1.1 = k ∧ p.2 = l := by
  have := foldIns_lookup (fun p : (w64 × w64 × w64) × Loc => p.1.1) (fun p => p.2) k l xs ∅ hnd
  simp only [GMap.lookup_empty, reduceCtorEq, and_false, or_false] at this
  exact this

/-- The recovered TTLs' ids are the records'. -/
theorem recTTLs_isSome (mt : w64) (recs : List (w64 × w64 × w64)) (k : w64) :
    ((recTTLs mt recs).lookup k).isSome ↔ k ∈ recs.map (·.1) := by
  have := foldIns_isSome (fun x : w64 × w64 × w64 => x.1) (fun x => grantTTL mt x.2.1) k recs ∅
  simp only [GMap.lookup_empty, Option.isSome_none, Bool.false_eq_true, or_false] at this
  exact this

/-- A record's recovered TTL, the ids distinct. -/
theorem recTTLs_lookup (mt : w64) (recs : List (w64 × w64 × w64)) (x : w64 × w64 × w64)
    (hx : x ∈ recs) (hnd : (recs.map (·.1)).Nodup) :
    (recTTLs mt recs).lookup x.1 = some (grantTTL mt x.2.1) :=
  ((foldIns_lookup (fun x : w64 × w64 × w64 => x.1) (fun x => grantTTL mt x.2.1) x.1
    (grantTTL mt x.2.1) recs ∅ hnd).2 (Or.inl ⟨x, hx, rfl, rfl⟩))

/-- The recovered lease map has at most one lease per record. -/
theorem recMap_size (xs : List ((w64 × w64 × w64) × Loc)) : GMap.size (recMap xs) ≤ xs.length := by
  have := foldIns_size (fun p : (w64 × w64 × w64) × Loc => p.1.1) (fun p => p.2) xs ∅
  have h0 : GMap.size (∅ : GMap w64 Loc) = 0 := GMap.map_size_empty
  unfold recMap recMapFrom; omega

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- The recovered snapshot: the recovered lease map, no item, the recovered TTLs. -/
abbrev recSnap (mt : w64) (xs : List ((w64 × w64 × w64) × Loc)) : LSnap :=
  (recMap xs, ∅, recTTLs mt (xs.map Prod.fst))

/-- **`Recover`'s snapshot keeps the item sets' agreement**: its leases are fresh (in no snapshot),
distinct, registered with the empty set, and it has no item. -/
theorem recover_step_ok {hs : List LSnap} {Sm : GMap Loc (GMap LeaseItem Unit)} {τ : LSnap}
    (mt : w64) (xs : List ((w64 × w64 × w64) × Loc)) (hlast : hs.getLast? = some τ)
    (hnd : (xs.map (·.1.1)).Nodup)
    (hreg : ∀ p ∈ xs, Sm.lookup p.2 = some ∅ ∧
      ∀ (k : Nat) (τ : LSnap) (id' : w64), hs[k]? = some τ → τ.1.lookup id' ≠ some p.2)
    (hnd2 : (xs.map (·.2)).Nodup) {N : Nat} (hN : 0 < N) (hok : setsOk hs Sm) (hh : histOk N hs) :
    setsOk (hs ++ [recSnap mt xs]) Sm ∧ histOk N (hs ++ [recSnap mt xs]) := by
  have hlk : ∀ (id : w64) (l : Loc), (recSnap mt xs).1.lookup id = some l →
      ∃ p ∈ xs, p.1.1 = id ∧ p.2 = l := fun id l h => (recMap_lookup xs id l hnd).1 h
  refine setsOk_snoc hlast hok hh (fun _ h => h) ?_ ?_ ?_ ?_ (fun l S hS _ => Or.inl hS) ?_
  · intro id l h
    obtain ⟨p, hp, -, rfl⟩ := hlk id l h
    rw [(hreg p hp).1]; rfl
  · intro id l h
    obtain ⟨p, hp, -, rfl⟩ := hlk id l h
    exact Or.inr (hreg p hp).2
  · intro id id' l h h'
    obtain ⟨p, hp, rfl, rfl⟩ := hlk id l h
    obtain ⟨p', hp', rfl, he⟩ := hlk id' p.2 h'
    have : p' = p := nodup_map_inj (·.2) xs hnd2 hp' hp he
    rw [this]
  · intro id l S h hS
    obtain ⟨p, hp, -, rfl⟩ := hlk id l h
    rw [(hreg p hp).1] at hS
    cases hS
    intro it
    simp only [GMap.lookup_empty, reduceCtorEq]
  · exact itemCostLt_empty hN


/-- **Registering a fresh `*Lease`** (in no snapshot, not in the map) with the empty set keeps
the item sets' agreement. -/
theorem setsOk_register {hs : List LSnap} {Sm : GMap Loc (GMap LeaseItem Unit)} {l : Loc}
    (hok : setsOk hs Sm)
    (hnew : ∀ (k : Nat) (τ : LSnap) (id' : w64), hs[k]? = some τ → τ.1.lookup id' ≠ some l) :
    setsOk hs (Sm.insert l ∅) := by
  refine ⟨fun i σ id l' hi hl => ?_, fun l' S hS => ?_⟩
  · rw [GMap.lookup_insert_is_Some]
    by_cases h : l = l'
    · exact Or.inl h
    · exact Or.inr ⟨h, hok.1 i σ id l' hi hl⟩
  · rcases (GMap.lookup_insert_Some _ _ _ _ _).1 hS with ⟨rfl, rfl⟩ | ⟨_, h⟩
    · exact Or.inl ⟨fun i σ id hi => hnew i σ id hi, rfl⟩
    · exact hok.2 l' S h

/-- The recovered lease map's conjunction is the records'. -/
theorem recMap_bigSepM (Φ : w64 → Loc → IProp GF) :
    ∀ (xs : List ((w64 × w64 × w64) × Loc)), (xs.map (·.1.1)).Nodup →
      (([∗map] k ↦ v ∈ recMap xs, Φ k v) ⊣⊢ [∗list] p ∈ xs, Φ p.1.1 p.2)
  | [], _ => by
    have h : recMap ([] : List ((w64 × w64 × w64) × Loc)) = ∅ := rfl
    rw [h]
    exact BigSepM.bigSepM_empty.trans BigSepL.bigSepL_nil.symm
  | x :: xs, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [recMap_cons x xs hnd.1]
    have hn : Iris.Std.PartialMap.get? (recMap xs) x.1.1 = none := by
      show (recMap xs).lookup x.1.1 = none
      cases h : (recMap xs).lookup x.1.1 with
      | none => rfl
      | some _ =>
        have := (recMap_isSome xs x.1.1).1 (by rw [h]; rfl)
        exact absurd this hnd.1
    refine (BigSepM.bigSepM_insert hn).trans ?_
    refine (sep_congr .rfl (recMap_bigSepM Φ xs hnd.2)).trans ?_
    exact (BigSepL.bigSepL_cons (Φ := fun _ (p : (w64 × w64 × w64) × Loc) => Φ p.1.1 p.2)).symm

/-- **What a recovered lease of id `id` at `l` gives the lessor and its owner** (`recover_one`): the
lease (`isLeaseObj`), its state under `le.mu` (`leaseMeta`, at the whole fraction), and the owner's:
its half of the empty item set, a reader slot of its lock, its `revokec` with the right to close it. -/
def recCore (γl : GName) (id : w64) (l : Loc) : IProp GF :=
  iprop(isLeaseObj γl l ∗ leaseMeta0 γl id l 1 ∗
    leaseItemsOwn l ∅ id ∗ sync.ownRWMutex (lsF go!"mu" l) (leaseItems γl l) ∗
    (∃ c : GoChan, lsF go!"revokec" l ↦□ c ∗ revokeCloser c (ltRevAnc γl id)))

/-- **A recovered lease, set up**: its read-only `ttl` (the record's, raised to `mt`) and
`recCore`. -/
def recDone (γl : GName) (mt : w64) (x : w64 × w64 × w64) (l : Loc) : IProp GF :=
  iprop(lsF go!"ttl" l ↦□ grantTTL mt x.2.1 ∗ recCore γl x.1 l)

/-- **One recovered lease set up** (as `Grant`'s `grant_hist` and `closers_grant`, without the
append): its `*Lease` (whose `ID` it owns whole, so in no snapshot) registered with the empty set,
its `ID` and `ttl` read-only, its two locks made, their spare slots in the lease's pools. -/
theorem recover_one (γl : GName) (γr : LessorRdNames) (hs : List LSnap)
    (Sm : GMap Loc (GMap LeaseItem Unit)) (mt : w64) (x : w64 × w64 × w64) (l : Loc) (E : CoPset)
    (hE : ↑lessorRdN ⊆ E) (hrem : x.2.2 = W64 0) :
    lessorRdInv (GF := GF) γl ∗ lessorPinR γl γr ∗ monoListAuthOwn γr.1 (1 : Qp).half hs ∗
      ghostMapAuth γr.2.1 (1 : Qp).half Sm ∗ recLease γl mt x l ⊢
    |={E}=> ⌜Sm.lookup l = none ∧
        ∀ (k : Nat) (τ : LSnap) (id' : w64), hs[k]? = some τ → τ.1.lookup id' ≠ some l⌝ ∗
      monoListAuthOwn γr.1 (1 : Qp).half hs ∗ ghostMapAuth γr.2.1 (1 : Qp).half (Sm.insert l ∅) ∗
      recDone γl mt x l := by
  iintro ⟨#Hrd, #Hp, Ho, HSo, Hl⟩
  iunfold recLease at Hl
  icases Hl with ⟨%Hlnn, HID, Httl, Hrem, HexMu, Hexp, Hmu0, ⟨%sm, HiS, Hsm⟩, ⟨%c, Hrc, Hrcl⟩⟩
  ihave Hrem : lsF go!"remainingTTL" l ↦ (W64 0) $$ [Hrem]
  · rw [← hrem]; iexact Hrem
  ipersist Httl
  ipersist Hrc
  icases revokeCloser_recv c _ $$ Hrcl with ⟨Hrcl, #Hrr⟩
  -- registered with the empty set, under the readers' invariant
  ihave #Hrd' := Hrd
  iunfold lessorRdInv at Hrd'
  icases Hrd' with ⟨%γr1, #Hp1, #Hinv, -⟩
  ihave %H1 := lessorPinR_agree γl γr γr1 $$ [$Hp $Hp1]
  subst H1
  iinv Hinv with Hb Hclose
  iunfold lessorRdBody at Hb
  icases Hb with ⟨%hs0, %Sm0, >Ha, >HS, >%Hok, >%Hmono, >HU, #Htie, #>Hids, >HW, >HQ⟩
  ihave %Hh := monoListAuthOwn_agree γr.1 _ _ hs hs0 $$ Ho Ha
  obtain ⟨-, rfl⟩ := Hh
  ihave %HSm := ghostMapAuth_agree γr.2.1 _ _ Sm Sm0 $$ HSo HS
  subst HSm
  cases Hfresh : Sm.lookup l with
  | some S =>
    ihave ⟨%id', HID'⟩ := BigSepM.bigSepM_lookup Hfresh $$ Hids
    iexfalso
    iapply w64_own_discard_false _ x.1 id' $$ [$HID $HID']
  | none =>
  have hnew : ∀ (k : Nat) (τ : LSnap) (id' : w64), hs[k]? = some τ → τ.1.lookup id' ≠ some l :=
    fun k τ id' hk h => by have := Hok.1.1 k τ id' l hk h; rw [Hfresh] at this; cases this
  ihave HSf := (ghostMapAuth_halves γr.2.1 Sm).2 $$ [$HSo $HS]
  imod ghost_map_insert l (∅ : GMap LeaseItem Unit) Hfresh $$ HSf with ⟨HSf, He⟩
  icases (ghostMapAuth_halves γr.2.1 _).1 $$ HSf with ⟨HSo, HS⟩
  ipersist HID
  imod Hclose $$ [Ha HS HU HQ HW] with -
  · inext; iunfold lessorRdBody; iexists hs, Sm.insert l ∅
    iframe Ha HS Htie HQ HW
    isplitr
    · ipureintro; exact ⟨setsOk_register Hok.1 hnew, Hok.2⟩
    isplitr
    · ipureintro; exact Hmono
    isplitl [HU]
    · iexact HU
    iapply (BigSepM.bigSepM_insert (Φ := fun l _ => iprop(∃ id : w64, lsF go!"ID" l ↦□ id))
      (show Iris.Std.PartialMap.get? Sm l = none from Hfresh)).2
    isplitr
    · iexists x.1; iexact HID
    iexact Hids
  -- the expiry lock: its guard half of `expiry`, its spare slots in the lease's other pool
  icases ptsto_halves_split _ _ $$ Hexp with ⟨Hexp, HexpG⟩
  imod (sync.init_RWMutex (leaseExpiry l) (E := E) (lsF go!"expiryMu" l)) $$ [HexpG] HexMu
    with HexRs
  · inext; iunfold leaseExpiry; iexists _; iexact HexpG
  have hmax : sync.rwmutex.actualMaxReaders.toNat =
      (sync.rwmutex.actualMaxReaders.toNat - 1) + 1 := by
    rw [sync.rwmutex.actualMaxReaders_unseal]; decide
  rw [hmax, List.replicate_succ]
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ HexRs with ⟨HexR, HexRest⟩
  icases sync.ownRWMutex_guard _ _ $$ HexR with ⟨-, #HexG⟩
  imod leaseExpPool_init γl (sync.ownRWMutex (lsF go!"expiryMu" l) (leaseExpiry l)) E $$ [$Hrd $HexRest]
    with #Hpe
  -- the lease's lock, its slots: the owner's and the pool's
  icases ptsto_halves_split _ sm $$ HiS with ⟨HiS, HiS'⟩
  icases ownMap_halves_split sm (∅ : GMap LeaseItem Unit) $$ Hsm with ⟨Hsm, Hsm'⟩
  imod (sync.init_RWMutex (leaseItems γl l) (E := E) (lsF go!"mu" l)) $$ [HiS Hsm He] Hmu0
    with HmuRs
  · inext; iunfold leaseItems; iexists sm, ∅, γr; iframe; iframe #
  rw [hmax, List.replicate_succ]
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ HmuRs with ⟨HmuR, HmuRest⟩
  icases sync.ownRWMutex_guard _ _ $$ HmuR with ⟨HmuR, #HmuG⟩
  imod slotsPool leasePoolN (sync.ownRWMutex (lsF go!"mu" l) (leaseItems γl l)) E $$ HmuRest
    with #Hpo
  imodintro
  isplitr
  · ipureintro; exact ⟨rfl, hnew⟩
  iframe Ho HSo
  iunfold recDone
  iframe Httl
  iunfold recCore
  iframe HmuR
  isplitr
  · iunfold isLeaseObj; iframe HmuG Hrd HexG Hpo Hpe; ipureintro; exact Hlnn
  isplitl [Hrem Hexp]
  · iunfold leaseMeta0
    iframe HID HexG
    isplitr
    · iexists _; iexact Httl
    isplitr
    · iexists c; iframe Hrc Hrr
    isplitl [Hrem]
    · iexact Hrem
    iexists none; iframe Hexp; iapply leaseAnchor_none_intro
  isplitl [HiS' Hsm']
  · iunfold leaseItemsOwn
    iexists sm, ∅
    iframe HiS' Hsm'
    ipureintro
    intro it
    simp only [GMap.lookup_empty, reduceCtorEq]
  iexists c; iframe Hrc Hrcl

/-- **Every recovered lease set up** (`recover_one` over the records): the item sets' map grows by
the recovered `*Lease`s, each fresh (in no snapshot, not in the map before), distinct, with the
empty set. (#90 r35, H4) Each record's remaining TTL `0`. -/
theorem recover_all (γl : GName) (γr : LessorRdNames) (hs : List LSnap) (mt : w64) (E : CoPset)
    (hE : ↑lessorRdN ⊆ E) :
    ∀ (xs : List ((w64 × w64 × w64) × Loc)) (Sm : GMap Loc (GMap LeaseItem Unit)), (∀ p ∈ xs, p.1.2.2 = W64 0) →
    lessorRdInv (GF := GF) γl ∗ lessorPinR γl γr ∗ monoListAuthOwn γr.1 (1 : Qp).half hs ∗
      ghostMapAuth γr.2.1 (1 : Qp).half Sm ∗ ([∗list] p ∈ xs, recLease γl mt p.1 p.2) ⊢
    |={E}=> ∃ Sm' : GMap Loc (GMap LeaseItem Unit),
      ⌜(∀ l, (Sm.lookup l).isSome → Sm'.lookup l = Sm.lookup l) ∧
        (∀ (l : Loc) (S : GMap LeaseItem Unit), Sm'.lookup l = some S →
          Sm.lookup l = some S ∨ (l ∈ xs.map (·.2) ∧ S = ∅)) ∧
        (∀ p ∈ xs, Sm.lookup p.2 = none ∧ Sm'.lookup p.2 = some ∅ ∧
          ∀ (k : Nat) (τ : LSnap) (id' : w64), hs[k]? = some τ → τ.1.lookup id' ≠ some p.2) ∧
        (xs.map (·.2)).Nodup⌝ ∗
      monoListAuthOwn γr.1 (1 : Qp).half hs ∗ ghostMapAuth γr.2.1 (1 : Qp).half Sm' ∗
      [∗list] p ∈ xs, recDone γl mt p.1 p.2
  | [], Sm, _ => by
    iintro ⟨-, -, Ho, HSo, -⟩
    imodintro
    iexists Sm
    iframe Ho HSo
    isplitr
    · ipureintro
      refine ⟨fun _ _ => rfl, fun _ _ h => Or.inl h, fun _ h => by simp at h, List.nodup_nil⟩
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
  | x :: xs, Sm, hrem => by
    iintro ⟨#Hrd, #Hp, Ho, HSo, Hl⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hl with ⟨Hx, Hl⟩
    imod recover_one γl γr hs Sm mt x.1 x.2 E hE (hrem x List.mem_cons_self) $$ [$Hrd $Hp $Ho $HSo $Hx]
      with ⟨⟨%Hfr, %Hnew⟩, Ho, HSo, Hx⟩
    imod recover_all γl γr hs mt E hE xs (Sm.insert x.2 ∅) (fun p hp => hrem p (List.mem_cons_of_mem _ hp))
      $$ [$Hrd $Hp $Ho $HSo $Hl]
      with ⟨%Sm', ⟨%H1, %H2, %H3, %H4⟩, Ho, HSo, Hl⟩
    imodintro
    iexists Sm'
    iframe Ho HSo
    isplitr
    · ipureintro
      have hx2 : Sm'.lookup x.2 = some ∅ := by
        rw [H1 x.2 (by rw [GMap.lookup_insert]; rfl), GMap.lookup_insert]
      refine ⟨fun l hl => ?_, fun l S hS => ?_, fun p hp => ?_, ?_⟩
      · have hne : x.2 ≠ l := fun h => by subst h; rw [Hfr] at hl; cases hl
        rw [H1 l (by rw [GMap.lookup_insert_ne _ _ hne]; exact hl), GMap.lookup_insert_ne _ _ hne]
      · rcases H2 l S hS with h | ⟨h1, h2⟩
        · rcases (GMap.lookup_insert_Some _ _ _ _ _).1 h with ⟨rfl, rfl⟩ | ⟨_, h⟩
          · exact Or.inr ⟨List.mem_cons_self .., rfl⟩
          · exact Or.inl h
        · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨Hfr, hx2, Hnew⟩
        · obtain ⟨h1, h2, h3⟩ := H3 p hp
          refine ⟨?_, h2, h3⟩
          have hne : x.2 ≠ p.2 := fun h => by rw [← h, GMap.lookup_insert] at h1; cases h1
          rw [GMap.lookup_insert_ne _ _ hne] at h1; exact h1
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, H4⟩
        obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hm
        have h1 := (H3 p hp).1
        rw [hpx, GMap.lookup_insert] at h1; cases h1
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    iframe Hx Hl

/-- **The requests of the ids `Un` issued** (the lease-expiry plan's S2–S4 Probe, 2026-11-05;
`recover_hist`'s step): from the requested TTLs' authority at `Q` (whose ids are among `U0`, the
ids the lessor ever had), each id of `Un` either new to `U0` or already requested at `rq id`, an
authority at some `Q'` whose new entries are `Un`'s new ids at `rq`, every id of `Un` requested at
`rq` (`acc`: the ids done so far). Duplicates in `Un` are allowed (an id already done is found in
`acc`). -/
theorem req_issue (γq : GName) (U0 : List w64) (rq : w64 → w64) (Q0 : GMap w64 w64)
    (hQ0 : ∀ id r, Q0.lookup id = some r → id ∈ U0) :
    ∀ (Un acc : List w64) (Q : GMap w64 w64),
    (∀ id r, Q.lookup id = some r → Q0.lookup id = some r ∨ (id ∉ U0 ∧ id ∈ acc ∧ r = rq id)) →
    (∀ id ∈ acc, Q.lookup id = some (rq id)) →
    ghostMapAuth (GF := GF) γq 1 Q ∗ □ ([∗list] id ∈ acc, id ↪[γq]□ rq id) ∗
      □ ([∗list] id ∈ Un, ⌜id ∉ U0⌝ ∨ id ↪[γq]□ rq id) ==∗
    ∃ Q' : GMap w64 w64, ghostMapAuth γq 1 Q' ∗
      ⌜(∀ id r, Q'.lookup id = some r →
          Q0.lookup id = some r ∨ (id ∉ U0 ∧ id ∈ acc ++ Un ∧ r = rq id)) ∧
        ∀ id ∈ acc ++ Un, Q'.lookup id = some (rq id)⌝ ∗
      □ ([∗list] id ∈ acc ++ Un, id ↪[γq]□ rq id)
  | [], acc, Q, h1, h2 => by
    iintro ⟨Ha, #Hacc, -⟩
    imodintro
    iexists Q
    simp only [List.append_nil]
    iframe Ha Hacc
    ipureintro; exact ⟨h1, h2⟩
  | x :: xs, acc, Q, h1, h2 => by
    iintro ⟨Ha, #Hacc, #Hl⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hl with ⟨#Hx, #Hl⟩
    have happ : acc ++ x :: xs = (acc ++ [x]) ++ xs := by simp
    rw [happ]
    have hkeep : ∀ id r, Q.lookup id = some r →
        Q0.lookup id = some r ∨ (id ∉ U0 ∧ id ∈ acc ++ [x] ∧ r = rq id) := fun id r hr => by
      rcases h1 id r hr with h | ⟨a, b, c⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, List.mem_append_left _ b, c⟩
    ihave HQx : iprop(|==> ∃ Q1 : GMap w64 w64, ghostMapAuth (GF := GF) γq 1 Q1 ∗
        ⌜(∀ id r, Q1.lookup id = some r →
            Q0.lookup id = some r ∨ (id ∉ U0 ∧ id ∈ acc ++ [x] ∧ r = rq id)) ∧
          ∀ id ∈ acc ++ [x], Q1.lookup id = some (rq id)⌝ ∗ x ↪[γq]□ rq x) $$ [Ha]
    · icases Hx with (%Hn | #He)
      · cases hq : Q.lookup x with
        | none =>
          imod ghost_map_insert_persist x (rq x) hq $$ Ha with ⟨Ha, #He⟩
          imodintro; iexists Q.insert x (rq x); iframe Ha He
          ipureintro
          refine ⟨fun id r hr => ?_, fun id hid => ?_⟩
          · by_cases hxi : x = id
            · subst hxi; rw [GMap.lookup_insert] at hr; cases hr
              exact Or.inr ⟨Hn, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
            · rw [GMap.lookup_insert_ne _ _ hxi] at hr
              exact hkeep id r hr
          · by_cases hxi : x = id
            · subst hxi; rw [GMap.lookup_insert]
            · rw [GMap.lookup_insert_ne _ _ hxi]
              rcases List.mem_append.1 hid with h | h
              · exact h2 id h
              · exact absurd (List.mem_singleton.1 h).symm hxi
        | some v =>
          rcases h1 x v hq with h | ⟨-, hxa, -⟩
          · exact absurd (hQ0 x v h) Hn
          · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hxa
            ihave #He := BigSepL.bigSepL_lookup (PROP := IProp GF)
              (Φ := fun _ id => iprop(id ↪[γq]□ rq id)) hk $$ Hacc
            imodintro; iexists Q; iframe Ha He
            ipureintro
            refine ⟨hkeep, fun id hid => ?_⟩
            rcases List.mem_append.1 hid with h | h
            · exact h2 id h
            · rw [List.mem_singleton.1 h]; exact h2 x hxa
      · ihave %Hq := ghost_map_lookup $$ Ha He
        imodintro; iexists Q; iframe Ha He
        ipureintro
        refine ⟨hkeep, fun id hid => ?_⟩
        rcases List.mem_append.1 hid with h | h
        · exact h2 id h
        · rw [List.mem_singleton.1 h]; exact Hq
    imod HQx with ⟨%Q1, Ha, %HH, #He⟩
    ihave #Hacc' : iprop([∗list] id ∈ acc ++ [x], id ↪[γq]□ rq id) $$ []
    · iapply (BigSepL.bigSepL_snoc (PROP := IProp GF)).2; iframe Hacc He
    iapply req_issue γq U0 rq Q0 hQ0 xs (acc ++ [x]) Q1 HH.1 HH.2 $$ [$Ha $Hacc' $Hl]

/-- **The owner appends a snapshot whose TTLs are tied** (`Recover`: the snapshot is not derived
from the last one, so its tie is given, `ttlTie σ'`; the item sets unchanged). (The lease-expiry
plan's S2–S4, 2026-11-05) Each of its ids is new to `U` or live in the last snapshot (`histOnce`
ids only); its ids `Un` are requested at `rq` (`leaseReqIs`: inserted for an id new to `U`, the
caller's for the others), below their TTLs (`reqOk`). -/
theorem recover_hist (γl : GName) (γr : LessorRdNames) (hs : List LSnap)
    (Sm : GMap Loc (GMap LeaseItem Unit)) (σ' : LSnap) (E : CoPset) (hE : ↑lessorRdN ⊆ E)
    (hstep : setsOk hs Sm → histOk (receiptBound GF) hs →
      setsOk (hs ++ [σ']) Sm ∧ histOk (receiptBound GF) (hs ++ [σ']))
    (hmono : γr.2.2.1 = true → histMono hs → histMono (hs ++ [σ'])) (U Un : List w64)
    (hfresh : ∀ τ : LSnap, hs.getLast? = some τ → ∀ id : w64, (σ'.1.lookup id).isSome → id ∈ U →
      (τ.1.lookup id).isSome)
    (hin : ∀ id : w64, snapHas σ' id → id ∈ Un) (hUn : ∀ id ∈ Un, (σ'.1.lookup id).isSome)
    (rq : w64 → w64) (hrq : ∀ (id t : w64), (σ'.1.lookup id).isSome → σ'.2.2.lookup id = some t →
      sint.Z (rq id) ≤ sint.Z t) (w : Option LWin)
    (hwstep : ∀ τ : LSnap, hs.getLast? = some τ → winStep w τ.2.1 σ'.2.1) (hlive : itemsLive σ') :
    lessorRdInv (GF := GF) γl ∗ lessorPinR γl γr ∗ monoListAuthOwn γr.1 (1 : Qp).half hs ∗
      monoListAuthOwn γr.1 (1 : Qp).half.half hs ∗ ghostMapAuth γr.2.1 (1 : Qp).half Sm ∗
      ttlTie γl σ' ∗ (⌜∀ id : w64, ¬ snapHas σ' id⌝ ∨ leaseEver γl U) ∗
      □ ([∗list] id ∈ Un, ⌜id ∉ U⌝ ∨ leaseReqIs γl id (rq id)) ∗ winOwn γr w ⊢
    |={E}=> winOwn γr w ∗ monoListAuthOwn γr.1 (1 : Qp).half (hs ++ [σ']) ∗
      monoListAuthOwn γr.1 (1 : Qp).half.half (hs ++ [σ']) ∗ ghostMapAuth γr.2.1 (1 : Qp).half Sm ∗
      (⌜∀ id : w64, ¬ snapHas σ' id⌝ ∨ leaseEver γl (U ++ Un)) ∗
      □ ([∗list] id ∈ Un, leaseReqIs γl id (rq id)) := by
  unfold lessorRdInv
  iintro ⟨⟨%γr1, #Hp1, #Hinv, -⟩, #Hp, Ho, Hl, HSo, #Hσ', HUo, #Hrq, Hwo⟩
  ihave %H1 := lessorPinR_agree γl γr γr1 $$ [$Hp $Hp1]
  subst H1
  iinv Hinv with Hb Hclose
  iunfold lessorRdBody at Hb
  icases Hb with ⟨%hs0, %Sm0, >Ha, >HS, >%Hok, >%Hmono, >HU, #Htie, #>Hids, >HW, >HQ⟩
  icases HU with ⟨%U0, HU, %HUi⟩
  ihave %Hh := monoListAuthOwn_agree γr.1 _ _ hs hs0 $$ Ho Ha
  obtain ⟨-, rfl⟩ := Hh
  -- the ids: the owner's half updated, or none in the new snapshot (`U` as it was)
  ihave HUx : iprop(|==> ∃ U1 : List w64,
      dghostVar (GF := GF) γr.2.2.2.1 (DFrac.own (1 : Qp).half) U1 ∗
      (⌜∀ id : w64, ¬ snapHas σ' id⌝ ∨ leaseEver γl (U ++ Un)) ∗
      ⌜(∀ id : w64, snapHas σ' id → id ∈ U1) ∧ (∀ x, x ∈ U0 → x ∈ U1) ∧
        ∀ τ : LSnap, hs.getLast? = some τ → ∀ id : w64, (σ'.1.lookup id).isSome → id ∈ U0 →
          (τ.1.lookup id).isSome⌝ ∗ ⌜Un = [] ∨ ∀ x : w64, x ∉ U → x ∉ U0⌝ ∗
      ⌜∀ x ∈ U1, x ∈ U0 ∨ (σ'.1.lookup x).isSome⌝) $$ [HU HUo]
  · icases HUo with (%Hno | HUo)
    · imodintro; iexists U0; iframe HU
      isplitr
      · ileft; ipureintro; exact Hno
      isplitr
      · ipureintro
        exact ⟨fun id h => absurd h (Hno id), fun _ h => h,
          fun _ _ id h => absurd (Or.inl h) (Hno id)⟩
      isplitr
      · ipureintro; left
        exact List.eq_nil_iff_forall_not_mem.2 fun id h => Hno id (Or.inl (hUn id h))
      ipureintro; exact fun x hx => Or.inl hx
    · iunfold leaseEver at HUo
      icases HUo with ⟨%γr2, #Hp2, HUo⟩
      ihave %H2 := lessorPinR_agree γl γr γr2 $$ [$Hp $Hp2]
      subst H2
      ihave %HUe := dghostVar_agree γr.2.2.2.1 _ _ _ _ $$ HUo HU
      subst HUe
      imod dghostVar_update_halves (U ++ Un) γr.2.2.2.1 U U $$ HUo HU with ⟨HUo, HU⟩
      imodintro
      iexists U ++ Un; iframe HU
      isplitl
      · iright; iunfold leaseEver; iexists γr; iframe Hp HUo
      isplitr
      · ipureintro
        exact ⟨fun id h => List.mem_append_right _ (hin id h), fun x hx => List.mem_append_left _ hx,
          hfresh⟩
      isplitr
      · ipureintro; right; exact fun _ h => h
      ipureintro
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact Or.inl h
      · exact Or.inr (hUn x h)
  imod HUx with ⟨%U1, HU, HUo, %HUi1, %HUU, %HUc⟩
  -- the requests (S2–S4 Probe): the ids of `Un` new to `U0` inserted at `rq`, the others already
  -- requested at `rq` (the caller's `leaseReqIs`), every one's request issued (`req_issue`)
  have hUU : ∀ x ∈ Un, x ∉ U → x ∉ U0 := by
    rcases HUU with h | h
    · intro x hx; rw [h] at hx; cases hx
    · exact fun x _ => h x
  icases HQ with ⟨%Q, HQa, %HQok⟩
  ihave #HrqE : iprop([∗list] id ∈ Un, ⌜id ∉ U0⌝ ∨ id ↪[γr.2.2.2.2.1]□ rq id) $$ []
  · iapply (BigSepL.bigSepL_impl (PROP := IProp GF)) $$ Hrq
    iintro !> %k %x %hk Hx
    icases Hx with (%Hn | Hx)
    · ileft; ipureintro; exact hUU x (List.mem_of_getElem? hk) Hn
    · iunfold leaseReqIs at Hx
      icases Hx with ⟨%γr3, #Hp3, #He⟩
      ihave %H3 := lessorPinR_agree γl γr γr3 $$ [$Hp $Hp3]
      subst H3; iright; iexact He
  ihave #Hnil : iprop([∗list] id ∈ ([] : List w64), id ↪[γr.2.2.2.2.1]□ rq id) $$ []
  · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
  have hQ0 : ∀ id r, Q.lookup id = some r → id ∈ U0 := fun id r hr => by
    obtain ⟨i, σ, hi, hl⟩ := HQok.2 id r hr
    exact HUi.2.1 i σ id hi (Or.inl hl)
  imod req_issue γr.2.2.2.2.1 U0 rq Q hQ0 Un [] Q (fun id r hr => Or.inl hr)
    (fun _ h => by cases h) $$ [$HQa $Hnil $HrqE] with ⟨%Q', HQa, %HQ', #HeOut⟩
  simp only [List.nil_append] at HQ' ⊢
  have HQok' : reqOk (hs ++ [σ']) Q' := by
    obtain ⟨H1, H2⟩ := HQ'
    refine reqOk_snoc_gen HQok (fun id r hr => ?_) (fun id t r hl ht hr => ?_)
    · rcases H1 id r hr with h | ⟨hn, hm, _⟩
      · exact Or.inl h
      · exact Or.inr ⟨hUn id hm, not_everIn_of_histIn HUi.2.1 hn⟩
    · have hm := hin id (Or.inl hl)
      rw [H2 id hm] at hr; cases hr
      exact hrq id t hl ht
  ihave #HrqOut : iprop([∗list] id ∈ Un, leaseReqIs (GF := GF) γl id (rq id)) $$ []
  · iapply (BigSepL.bigSepL_impl (PROP := IProp GF)) $$ HeOut
    iintro !> %k %x %_ He
    iunfold leaseReqIs; iexists γr; iframe Hp He
  ihave HQ : iprop(∃ Q : GMap w64 w64, ghostMapAuth (GF := GF) γr.2.2.2.2.1 (1 : Qp) Q ∗
      ⌜reqOk (hs ++ [σ']) Q⌝) $$ [HQa]
  · iexists Q'; iframe HQa; ipureintro; exact HQok'
  ihave %HSm := ghostMapAuth_agree γr.2.1 _ _ Sm Sm0 $$ HSo HS
  subst HSm
  ihave #Htie' := (sep_mono_right later_intro).trans (ties_snoc γl hs σ') $$ [$Htie $Hσ']
  ihave Hfull := (hist_full γr.1 hs).2 $$ [$Ho $Hl $Ha]
  imod monoListAuthOwn_update_app [σ'] $$ Hfull with ⟨Hfull, -⟩
  icases (hist_full γr.1 _).1 $$ Hfull with ⟨Ho, Hl, Ha⟩
  ihave ⟨HW, Hwo⟩ : iprop(lessorWinBody γr (hs ++ [σ']) ∗ winOwn γr w) $$ [HW Hwo]
  · rcases hsl : hs.getLast? with _ | τ
    · have : hs ≠ [] := Hok.2.1
      rw [List.getLast?_eq_none_iff] at hsl; exact absurd hsl this
    · iapply winBody_push γr hs τ σ' w hsl (hwstep τ hsl) (fun _ => hlive); iframe
  imod Hclose $$ [Ha HS HU HQ HW] with -
  · inext; iunfold lessorRdBody; iexists hs ++ [σ'], Sm; iframe Ha HS Htie' Hids HQ HW
    isplitr
    · ipureintro; exact hstep Hok.1 Hok.2
    isplitr
    · ipureintro; exact fun h => hmono h (Hmono h)
    iexists U1; iframe HU; ipureintro
    refine ⟨?_, histIn_snoc_new (histIn_mono HUi.2.1 HUi1.2.1) HUi1.1, fun u hu => ?_⟩
    rotate_left
    · rcases HUc u hu with h | h
      · exact everIn_snoc_of σ' (HUi.2.2 u h)
      · exact everIn_last hs σ' u h
    rcases hsl : hs.getLast? with _ | τ
    · rw [List.getLast?_eq_none_iff] at hsl; subst hsl; exact histOnce_single σ'
    · refine histOnce_recover hsl (fun id h => ?_) HUi.1
      by_cases hU0 : id ∈ U0
      · exact Or.inl (HUi1.2.2 τ hsl id h hU0)
      · exact Or.inr (not_everIn_of_histIn HUi.2.1 hU0)
  imodintro
  iframe Ho Hl HSo HUo HrqOut Hwo

/-- **The closers' map replaced** (`Recover`): the old leases' elements, both halves, deleted; the
recovered ones', both halves, inserted. -/
theorem closers_swap (γcl : GName) (M M' : GMap w64 Loc) :
    ghostMapAuth (GF := GF) γcl 1 M ∗
      ([∗map] id ↦ l ∈ M, ghostMapElem γcl id (DFrac.own (1 : Qp).half) l) ∗
      ([∗map] id ↦ l ∈ M, ghostMapElem γcl id (DFrac.own (1 : Qp).half) l) ==∗
    ghostMapAuth γcl 1 M' ∗
      ([∗map] id ↦ l ∈ M', ghostMapElem γcl id (DFrac.own (1 : Qp).half) l) ∗
      ([∗map] id ↦ l ∈ M', ghostMapElem γcl id (DFrac.own (1 : Qp).half) l) := by
  iintro ⟨Ha, H1, H2⟩
  ihave H : iprop([∗map] id ↦ l ∈ M, iprop(ghostMapElem (GF := GF) γcl id (DFrac.own (1 : Qp).half) l ∗
      ghostMapElem γcl id (DFrac.own (1 : Qp).half) l)) $$ [H1 H2]
  · rw [BigSepM.bigSepM_sep_eq]; iframe
  ihave H : iprop([∗map] id ↦ l ∈ M, ghostMapElem (GF := GF) γcl id (DFrac.own 1) l) $$ [H]
  · iapply BigSepM.bigSepM_impl $$ H
    iintro !> %k %v %_ H
    iapply (ghostMapElem_halves γcl k v).2 $$ H
  imod ghost_map_delete_big M $$ Ha H with Ha
  have hdisj : GMap.Disjoint M' (M \ M) := by
    intro k _ h2
    rw [gmap_lookup_difference] at h2
    cases h : M.lookup k <;> simp [h] at h2
  imod ghost_map_insert_big M' hdisj $$ Ha with ⟨Ha, H⟩
  have heq : M' ∪ (M \ M) = M' := by
    apply GMap.ext; intro k
    rw [gmap_lookup_union, gmap_lookup_difference]
    cases h : M.lookup k <;> cases M'.lookup k <;> simp
  rw [heq]
  ihave H : iprop([∗map] id ↦ l ∈ M', iprop(ghostMapElem (GF := GF) γcl id (DFrac.own (1 : Qp).half) l ∗
      ghostMapElem γcl id (DFrac.own (1 : Qp).half) l)) $$ [H]
  · iapply BigSepM.bigSepM_impl $$ H
    iintro !> %k %v %_ H
    iapply (ghostMapElem_halves γcl k v).1 $$ H
  ihave ⟨H1, H2⟩ : iprop(([∗map] id ↦ l ∈ M', ghostMapElem (GF := GF) γcl id (DFrac.own (1 : Qp).half) l) ∗
      [∗map] id ↦ l ∈ M', ghostMapElem γcl id (DFrac.own (1 : Qp).half) l) $$ [H]
  · rw [← BigSepM.bigSepM_sep_eq]; iexact H
  imodintro
  iframe

/-- **The live set replaced** (`Recover`), with both halves (the lessor's under `le.mu`, the
owner's), by a set every lease of which may be granted. -/
theorem lessor_live_set (γl : GName) (lp : Loc) (L L' : List w64) (M : GMap w64 Loc) :
    lessorAuth (GF := GF) γl 1 lp L M ∗ leaseFrag γl (1 : Qp).half L ∗
      leaseFrag γl (1 : Qp).half L ∗ □ ([∗list] id ∈ L', leaseGranted γl id) ==∗
      lessorAuth γl 1 lp L' M ∗ leaseFrag γl (1 : Qp).half L' ∗
        leaseFrag γl (1 : Qp).half L' := by
  unfold lessorAuth leaseFrag
  iintro ⟨⟨%γga, %γcl, %γr, Ha, Hcl, -⟩, H1, H2, #Hl⟩
  icases ghostMapElem_combine true γl _ _ _ _ $$ H1 H2 with ⟨H, -⟩
  ihave H : ghostMapElem (GF := GF) γl true (DFrac.own 1) (Sum.inr L : LessorGV) $$ [H]
  · rw [dfrac_own_half_half 1]; iexact H
  imod ghost_map_update (Sum.inr L' : LessorGV) $$ Ha H with ⟨Ha, H⟩
  rw [lessorGhost_insert]
  isplitl [Ha Hcl]
  · iexists γga, γcl, γr
    iframe Ha Hcl
    iframe Hl
  ihave H : ghostMapElem (GF := GF) γl true (DFrac.own ((1 : Qp).half + (1 : Qp).half))
      (Sum.inr L' : LessorGV) $$ [H]
  · rw [Qp.half_add_half]; iexact H
  iapply ((ghostMapElem_fractional (GF := GF) true γl (Sum.inr L' : LessorGV)).fractional
    (1 : Qp).half (1 : Qp).half).1 $$ H

/-- **`Recover`'s ghost step, the recovered leases replacing the lessor's** (the lease-expiry plan's
S1): from the lessor's authority at the live set `L` and lease map `M` (the lock's), both halves of
the live set, the owner's closers (unfolded: its pin, its closers `C`, its half of the history and
of the item sets' map; the old item map's half is the caller's), the lock's share of the history
(at `M`), the revokers, the owner's half of the new, empty item map, the recovered ids' grant
guard and the leases `initAndRecover` made: each recovered lease set up (`recover_all`), the
closers' map replaced (`closers_swap`), the live set the records' ids (`lessor_live_set`), the
recovered snapshot appended (`recover_hist`; in the monotone mode every live id recovered keeps
`histMono`). After: the lessor's authority and its half of the live set at the recovered map,
the owner's resource at the empty item map, the revokers, the lock's share of the history, every
recovered lease's object and state, and the snapshot's index. (#90 keepAliveOnce LT A7) The recovered snapshot's
anchor `(|hs|, a, ids)` (`ids` the records'), with the apply thread's half of the anchors (`ltOwn`) and the caller's
certificate (`lessorLtMu_snoc_new`). -/
theorem closers_recover (γl : GName) (lp lp' : Loc) (L : List w64) (M C : GMap w64 Loc)
    (I I0 : GMap LeaseItem w64) (mono : Bool) (mt : w64) (xs : List ((w64 × w64 × w64) × Loc))
    (im : Loc) (γga γcl : GName) (E : CoPset) (hE : ↑lessorRdN ⊆ E)
    (hL : ∀ x : w64, x ∈ L ↔ (M.lookup x).isSome)
    (hnd : (xs.map (·.1.1)).Nodup)
    (hmono : mono = true → ∀ id ∈ L, id ∈ xs.map (·.1.1)) (U : List w64)
    (hfresh : ∀ id ∈ xs.map (·.1.1), id ∈ U → id ∈ L) (rq : w64 → w64)
    (hrq : ∀ p ∈ xs, sint.Z (rq p.1.1) ≤ sint.Z p.1.2.1) (hrem : ∀ p ∈ xs, p.1.2.2 = W64 0)
    (a : Nat) (ans : List LtAnc) (ha : ∀ x, ans.getLast? = some x → x.2.1 < a) :
    lessorRdInv (GF := GF) γl ∗ lessorModeIs γl mono ∗ (⌜xs = []⌝ ∨ leaseEver γl U) ∗
      □ ([∗list] id ∈ xs.map (·.1.1), ⌜id ∉ U⌝ ∨ leaseReqIs γl id (rq id)) ∗
      lessorAuth γl 1 lp L M ∗
      leaseFrag γl (1 : Qp).half L ∗ leaseFrag γl (1 : Qp).half L ∗
      lessorPinG γl lp' γga γcl ∗ ([∗map] id ↦ l ∈ C, closerAt γl γcl I id l) ∗
      (∃ (γr : LessorRdNames) (hs : List LSnap) (Sm : GMap Loc (GMap LeaseItem Unit)),
        lessorPinR γl γr ∗ monoListAuthOwn γr.1 (1 : Qp).half hs ∗
        ⌜∃ T, hs.getLast? = some (C, I, T)⌝ ∗ ghostMapAuth γr.2.1 (1 : Qp).half Sm ∗ winOwn γr none) ∗
      (∃ (γr : LessorRdNames) (hs : List LSnap), lessorPinR γl γr ∗
        monoListAuthOwn γr.1 (1 : Qp).half.half hs ∗ ⌜∃ T, hs.getLast? = some (M, I0, T)⌝ ∗
        lessorLtMu γl 1 hs) ∗
      ltOwn γl ans ∗ ltCertAt γl (a, xs.map (·.1.1)) ∗
      leaseRevokers γl L ∗
      lF go!"itemMap" lp ↦{DFrac.own (1 : Qp).half} im ∗
      im ↦${DFrac.own (1 : Qp).half} (∅ : GMap LeaseItem w64) ∗
      □ ([∗list] id ∈ xs.map (·.1.1), leaseGranted γl id) ∗
      □ (∀ p : (w64 × w64 × w64) × Loc, ⌜p ∈ xs⌝ -∗ ttlRec γl p.1.1 (sint.Z (grantTTL mt p.1.2.1))) ∗
      ([∗list] p ∈ xs, recLease γl mt p.1 p.2) ⊢
    |={E}=> lessorAuth γl 1 lp (xs.map (·.1.1)) (recMap xs) ∗
      leaseFrag γl (1 : Qp).half (xs.map (·.1.1)) ∗ leaseOwn γl (xs.map (·.1.1)) ∅ ∗
      leaseRevokers γl (xs.map (·.1.1)) ∗
      (∃ (γr : LessorRdNames) (hs : List LSnap), lessorPinR γl γr ∗
        monoListAuthOwn γr.1 (1 : Qp).half.half hs ∗ ⌜∃ T, hs.getLast? = some (recMap xs, ∅, T)⌝ ∗
        lessorLtMu γl 1 hs) ∗
      ([∗map] _id ↦ l ∈ recMap xs, isLeaseObj γl l) ∗
      ([∗map] id ↦ l ∈ recMap xs, leaseMeta0 γl id l 1) ∗
      (⌜xs = []⌝ ∨ leaseEver γl (U ++ xs.map (·.1.1))) ∗
      □ ([∗list] id ∈ xs.map (·.1.1), leaseReqIs γl id (rq id)) ∗
      ([∗list] p ∈ xs, lsF go!"ttl" p.2 ↦□ grantTTL mt p.1.2.1) ∗
      (∃ j : Nat, ltOwn γl (ans ++ [(j, a, xs.map (·.1.1))])) ∗
      ∃ i : Nat, lessorAt γl i (recSnap mt xs) := by
  iintro ⟨#Hrd, #Hmode, HUo, #Hrq, Ha, Hg1, Hg2, #Hp, Hcs, ⟨%γr, %hs, %Sm, #Hpr, Ho, %Hlast, HSo, Hwo⟩,
    ⟨%γrl, %hsl, #Hprl, Hl, %Hlastl, HLt⟩, HltO, #Hcert, Hrvk, Him, HI, #Hgr, #HttlRs, Hrec⟩
  obtain ⟨T, Hlast⟩ := Hlast
  obtain ⟨T', Hlastl⟩ := Hlastl
  ihave %Hr := lessorPinR_agree γl γr γrl $$ [$Hpr $Hprl]
  subst Hr
  ihave %Hh := monoListAuthOwn_agree γr.1 _ _ hs hsl $$ Ho Hl
  obtain ⟨-, rfl⟩ := Hh
  have hCM : C = M := by
    rw [Hlast] at Hlastl
    simp only [Option.some.injEq, Prod.mk.injEq] at Hlastl
    exact Hlastl.1
  subst hCM
  -- the revokers' closers are the lessor's map
  iunfold leaseRevokers at Hrvk
  icases Hrvk with ⟨%lp'', %γga', %γcl', %C', #Hp', %HC', Hrs⟩
  ihave %Hpp := lessorPinG_agree γl lp' lp'' γga γga' γcl γcl' $$ [$Hp $Hp']
  obtain ⟨rfl, rfl, rfl⟩ := Hpp
  icases lessorAuth_pin γl 1 lp lp' L C γga γcl $$ [$Ha $Hp] with ⟨%Hlp, Hcl, Hback⟩
  subst Hlp
  ihave HcsE : iprop([∗map] id ↦ l ∈ C, ghostMapElem (GF := GF) γcl id
      (DFrac.own (1 : Qp).half) l) $$ [Hcs]
  · iapply BigSepM.bigSepM_impl $$ Hcs
    iintro !> %k %v %_ H
    iunfold closerAt at H
    icases H with ⟨H, -, -⟩
    iexact H
  ihave HrsE : iprop([∗map] id ↦ l ∈ C', ghostMapElem (GF := GF) γcl id
      (DFrac.own (1 : Qp).half) l) $$ [Hrs]
  · iapply BigSepM.bigSepM_impl $$ Hrs
    iintro !> %k %v %_ ⟨H, -⟩
    iexact H
  ihave %Hsub := ghost_map_lookup_big C' $$ Hcl HrsE
  have Hsub' : ∀ k v, C'.lookup k = some v → C.lookup k = some v := Hsub
  have hC' : C' = C := by
    apply GMap.ext; intro k
    cases h : C'.lookup k with
    | some v => exact (Hsub' k v h).symm
    | none =>
      cases h2 : C.lookup k with
      | none => rfl
      | some v =>
        have := (HC' k).1 ((hL k).2 (by rw [h2]; rfl))
        rw [h] at this; cases this
  ihave HrsE : iprop([∗map] id ↦ l ∈ C, ghostMapElem (GF := GF) γcl id
      (DFrac.own (1 : Qp).half) l) $$ [HrsE]
  · rw [← hC']; iexact HrsE
  -- the closers' map and the live set replaced
  imod closers_swap γcl C (recMap xs) $$ [$Hcl $HcsE $HrsE] with ⟨Hcl, Hn1, Hn2⟩
  ihave Ha := Hback $$ %(recMap xs) Hcl
  imod lessor_live_set γl lp L (xs.map (·.1.1)) (recMap xs) $$ [$Ha $Hg1 $Hg2 $Hgr]
    with ⟨Ha, Hg1, Hg2⟩
  -- each recovered lease set up
  imod recover_all γl γr hs mt E hE xs Sm hrem $$ [$Hrd $Hpr $Ho $HSo $Hrec]
    with ⟨%Sm', ⟨%H1, %H2, %H3, %H4⟩, Ho, HSo, Hd⟩
  ihave Hd : iprop([∗list] p ∈ xs, iprop(lsF go!"ttl" p.2 ↦□ grantTTL mt p.1.2.1 ∗
      recCore γl p.1.1 p.2)) $$ [Hd]
  · iunfold recDone at Hd; iexact Hd
  icases (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).1 $$ Hd with ⟨#Httls, Hd⟩
  -- the recovered snapshot's TTLs are its leases' `ttl` fields
  ihave #Htie : ttlTie (GF := GF) γl (recSnap mt xs) $$ []
  · iunfold ttlTie
    isplitr
    · ipureintro; intro id
      show ((recTTLs mt (xs.map Prod.fst)).lookup id).isSome ↔ ((recMap xs).lookup id).isSome
      rw [recTTLs_isSome, recMap_isSome, List.map_map]; exact Iff.rfl
    iapply (recMap_bigSepM (fun id l => iprop(∃ t : w64,
      ⌜(recTTLs mt (xs.map Prod.fst)).lookup id = some t⌝ ∗ lsF go!"ttl" l ↦□ t ∗
        ttlRec γl id (sint.Z t))) xs hnd).2
    iapply (BigSepL.bigSepL_impl (PROP := IProp GF)) $$ Httls
    iintro !> %k %p %hk #Ht
    ihave #Hr := HttlRs $$ %p %(List.mem_of_getElem? hk)
    iexists grantTTL mt p.1.2.1
    iframe Ht Hr
    ipureintro
    exact recTTLs_lookup mt _ p.1 (List.mem_map_of_mem (List.mem_of_getElem? hk))
      (by rw [List.map_map]; exact hnd)
  -- the snapshot appended
  iunfold lessorModeIs at Hmode
  icases Hmode with ⟨%γrm, #Hprm, %Hm⟩
  ihave %Hrm := lessorPinR_agree γl γr γrm $$ [$Hpr $Hprm]
  subst Hrm
  have hsub : γr.2.2.1 = true → ∀ id : w64, ((C, I, T).1.lookup id).isSome →
      ((recSnap mt xs).1.lookup id).isSome := fun hb id h => by
    show ((recMap xs).lookup id).isSome
    rw [recMap_isSome]
    exact hmono (Hm ▸ hb) id ((hL id).2 h)
  ihave HUo : iprop(⌜∀ id : w64, ¬ snapHas (recSnap mt xs) id⌝ ∨ leaseEver (GF := GF) γl U)
      $$ [HUo]
  · icases HUo with (%Hx | HUo)
    · ileft; ipureintro; intro id h; subst Hx
      rcases h with h | ⟨it, h⟩
      · have := (recMap_isSome [] id).1 h; simp at this
      · simp [recSnap, GMap.lookup_empty] at h
    · iright; iexact HUo
  imod recover_hist γl γr hs Sm' (recSnap mt xs) E hE
      (recover_step_ok mt xs Hlast hnd (fun p hp => ⟨(H3 p hp).2.1, (H3 p hp).2.2⟩) H4
        (receiptBound_pos (GF := GF)))
      (fun h hm => histMono_snoc Hlast (hsub h) hm) U (xs.map (·.1.1))
      (fun τ hτ id h hU => by
        rw [Hlast] at hτ; cases hτ
        exact (hL id).1 (hfresh id ((recMap_isSome xs id).1 h) hU))
      (fun id h => by
        rcases h with h | ⟨it, h⟩
        · exact (recMap_isSome xs id).1 h
        · simp [recSnap, GMap.lookup_empty] at h)
      (fun id h => (recMap_isSome xs id).2 h) rq
      (fun id t h ht => by
        obtain ⟨p, hp, hpid⟩ := List.mem_map.1 ((recMap_isSome xs id).1 h)
        have hl := recTTLs_lookup mt (xs.map Prod.fst) p.1 (List.mem_map_of_mem hp)
          (by rw [List.map_map]; exact hnd)
        change (recTTLs mt (xs.map Prod.fst)).lookup id = some t at ht
        rw [← hpid, hl] at ht
        cases ht
        rw [← hpid]
        exact Int.le_trans (hrq p hp) (grantTTL_ge mt p.1.2.1)) none
      (fun _ _ => winStep_none _ _) (fun it x h => by simp [recSnap, GMap.lookup_empty] at h)
    $$ [$Hrd $Hpr $Ho $Hl $HSo $Htie $HUo $Hrq $Hwo] with ⟨Hwo, Ho, Hl, HSo, HUo, #HrqOut⟩
  ihave HUo : iprop(⌜xs = []⌝ ∨ leaseEver (GF := GF) γl (U ++ xs.map (·.1.1))) $$ [HUo]
  · icases HUo with (%Hx | HUo)
    · ileft; ipureintro
      cases xs with
      | nil => rfl
      | cons p xs' =>
        exact absurd (Or.inl ((recMap_isSome (p :: xs') p.1.1).2 (by simp))) (Hx p.1.1)
    · iright; iexact HUo
  ihave #Hlb0 := monoListLbOwn_get γr.1 _ _ $$ Ho
  ihave #Hidx0 := monoListIdxOwn_get hs.length (recSnap mt xs) (getElem?_snoc_len hs _) $$ Hlb0
  have hlast' : (hs ++ [recSnap mt xs]).getLast? = some (recMap xs, ∅, recTTLs mt (xs.map Prod.fst)) := by
    simp
  -- (LT A7) the recovered snapshot's anchor: its domain is the records' ids
  imod lessorLtMu_snoc_new γl E (σ := recSnap mt xs) ha (fun k => recMap_isSome xs k) $$ [$HLt $HltO $Hcert]
    with ⟨HLt, HltO⟩
  -- the recovered leases' resources, split by owner
  ihave Hd := (recMap_bigSepM (fun id l => recCore (GF := GF) γl id l) xs hnd).2 $$ Hd
  ihave Hall : iprop([∗map] id ↦ l ∈ recMap xs, iprop(recCore (GF := GF) γl id l ∗
      ghostMapElem γcl id (DFrac.own (1 : Qp).half) l ∗
      ghostMapElem γcl id (DFrac.own (1 : Qp).half) l)) $$ [Hd Hn1 Hn2]
  · rw [BigSepM.bigSepM_sep_eq, BigSepM.bigSepM_sep_eq]; iframe
  ihave Hall : iprop([∗map] id ↦ l ∈ recMap xs, iprop(closerAt (GF := GF) γl γcl ∅ id l ∗
      ((ghostMapElem γcl id (DFrac.own (1 : Qp).half) l ∗
        ∃ c : GoChan, lsF go!"revokec" l ↦□ c ∗ revokeCloser c (ltRevAnc γl id)) ∗
      (isLeaseObj γl l ∗ leaseMeta0 γl id l 1)))) $$ [Hall]
  · iapply BigSepM.bigSepM_impl $$ Hall
    iintro !> %k %v %_ ⟨Hc, He1, He2⟩
    iunfold recCore at Hc
    icases Hc with ⟨#Hlo, Hm, Hio, Hmu, Hrc⟩
    iunfold closerAt
    iframe
    iexact Hlo
  ihave ⟨Hcls, Hall⟩ : iprop(([∗map] id ↦ l ∈ recMap xs, closerAt (GF := GF) γl γcl ∅ id l) ∗
      [∗map] id ↦ l ∈ recMap xs, iprop((ghostMapElem (GF := GF) γcl id (DFrac.own (1 : Qp).half) l ∗
        ∃ c : GoChan, lsF go!"revokec" l ↦□ c ∗ revokeCloser c (ltRevAnc γl id)) ∗
      (isLeaseObj γl l ∗ leaseMeta0 γl id l 1))) $$ [Hall]
  · rw [← BigSepM.bigSepM_sep_eq]; iexact Hall
  ihave ⟨Hrv, Hall⟩ : iprop(([∗map] id ↦ l ∈ recMap xs,
      iprop(ghostMapElem (GF := GF) γcl id (DFrac.own (1 : Qp).half) l ∗
        ∃ c : GoChan, lsF go!"revokec" l ↦□ c ∗ revokeCloser c (ltRevAnc γl id))) ∗
      [∗map] id ↦ l ∈ recMap xs, iprop(isLeaseObj (GF := GF) γl l ∗ leaseMeta0 γl id l 1)) $$ [Hall]
  · rw [← BigSepM.bigSepM_sep_eq]; iexact Hall
  ihave ⟨Hlos, Hmetas⟩ : iprop(([∗map] _id ↦ l ∈ recMap xs, isLeaseObj (GF := GF) γl l) ∗
      [∗map] id ↦ l ∈ recMap xs, leaseMeta0 (GF := GF) γl id l 1) $$ [Hall]
  · rw [← BigSepM.bigSepM_sep_eq]; iexact Hall
  imodintro
  iframe Ha Hg1 Hlos Hmetas HUo HrqOut
  isplitl [Hg2 Hcls Him HI Ho HSo Hwo]
  · iunfold leaseOwn; iunfold leaseOwnW; iframe Hg2
    iunfold leaseClosers
    iexists lp, γga, γcl, recMap xs, im
    iframe Hp Him HI Hcls
    isplitr
    · ipureintro; intro x; exact (recMap_isSome xs x).symm
    isplitr
    · ipureintro; intro it x h; simp at h
    isplitr
    · ipureintro; exact itemCostLt_empty (receiptBound_pos (GF := GF))
    iexists γr, hs ++ [recSnap mt xs], Sm'
    iframe Hpr Ho HSo Hwo
    ipureintro; exact ⟨_, hlast'⟩
  isplitl [Hrv]
  · iunfold leaseRevokers
    iexists lp, γga, γcl, recMap xs
    iframe Hp Hrv
    ipureintro; intro x; exact (recMap_isSome xs x).symm
  isplitl [Hl HLt]
  · iexists γr, hs ++ [recSnap mt xs]; iframe Hpr Hl HLt; ipureintro; exact ⟨_, hlast'⟩
  iframe Httls
  isplitl [HltO]
  · iexists hs.length; iframe HltO
  iexists hs.length
  iunfold lessorAt
  iexists γr; iframe Hpr Hidx0

/-- (#90 r38) **The recovered leases' TTLs in `ttlInv`** (`lessorTtls`): each record's TTL in the cap, raised to the
lessor's `minLeaseTTL` `mt`. -/
theorem lessorTtls_rec (lp : Loc) (mt : w64) (xs : List ((w64 × w64 × w64) × Loc))
    (hnd : (xs.map (·.1.1)).Nodup) (hcap : ∀ p ∈ xs, sint.Z p.1.2.1 ≤ 946080000) (h1 : 1 ≤ sint.Z mt) :
    ([∗list] p ∈ xs, lsF go!"ttl" p.2 ↦□ grantTTL mt p.1.2.1) ∗ lF go!"minLeaseTTL" lp ↦□ mt ⊢
      lessorTtls (GF := GF) lp (recMap xs) := by
  iintro ⟨#Hl, #Hm⟩
  unfold lessorTtls
  iapply (recMap_bigSepM (fun _ l => iprop(∃ tw mt : w64, lsF go!"ttl" l ↦□ tw ∗
    lF go!"minLeaseTTL" lp ↦□ mt ∗ ⌜ttlInv mt tw⌝)) xs hnd).2
  iapply (BigSepL.bigSepL_impl (PROP := IProp GF)) $$ Hl
  iintro !> %k %p %hk #Ht
  iexists grantTTL mt p.1.2.1, mt
  iframe Ht Hm
  ipureintro
  exact ttlInv_raise mt _ (hcap p (List.mem_of_getElem? hk)) h1

/-- **The live set reordered** (the lease-expiry plan's S2–S4, Q-S7, 2026-11-05: `Recover`'s
caller picks the order of the recovered live set): the lessor's authority, the lock's half of the
live set, the owner's resource and the revokers at a permutation `Lr` of `L` (each says only which
ids are live: `lessor_live_set` for the live set, membership for the rest). -/
theorem lessor_live_perm (γl : GName) (lp : Loc) (L Lr : List w64) (M : GMap w64 Loc)
    (I : GMap LeaseItem w64) (hp : Lr.Perm L) :
    lessorAuth (GF := GF) γl 1 lp L M ∗ leaseFrag γl (1 : Qp).half L ∗ leaseOwn γl L I ∗
      leaseRevokers γl L ==∗
    lessorAuth γl 1 lp Lr M ∗ leaseFrag γl (1 : Qp).half Lr ∗ leaseOwn γl Lr I ∗
      leaseRevokers γl Lr := by
  have hm : ∀ id : w64, (id ∈ Lr) = (id ∈ L) := fun id => propext hp.mem_iff
  have hc : leaseClosers (GF := GF) γl Lr I none = leaseClosers γl L I none := by
    unfold leaseClosers; simp only [hm]
  have hr : leaseRevokers (GF := GF) γl Lr = leaseRevokers γl L := by
    unfold leaseRevokers; simp only [hm]
  iintro ⟨Ha, Hf, Ho, Hr⟩
  iunfold leaseOwn at Ho; iunfold leaseOwnW at Ho
  icases Ho with ⟨Hf2, Hc⟩
  ihave ⟨Ha, #Hg⟩ : lessorAuth (GF := GF) γl 1 lp L M ∗ □ ([∗list] id ∈ Lr, leaseGranted γl id) $$ [Ha]
  · unfold lessorAuth
    icases Ha with ⟨%γga, %γcl, %γr, Ha, Hcl, #Hl⟩
    isplitl
    · iexists γga, γcl, γr; iframe Ha Hcl; iexact Hl
    imodintro
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) (Φ := fun id => leaseGranted (GF := GF) γl id) hp).2
    iexact Hl
  imod lessor_live_set γl lp L Lr M $$ [$Ha $Hf $Hf2 $Hg] with ⟨Ha, Hf, Hf2⟩
  imodintro
  iframe Ha Hf
  unfold leaseOwn leaseOwnW
  rw [hc, hr]
  iframe Hf2 Hc Hr

end lemmas

end lease
end EtcdGrove
end Perennial
