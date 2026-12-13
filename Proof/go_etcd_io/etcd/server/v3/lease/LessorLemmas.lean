/-
The lessor's proofs' lemmas (2026-10-13, unit 8). Lean-first (no Rocq counterpart).

A `LeaseItem` is a safe map key (comparing it with itself does not panic: a struct of a
string).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LessorHist
public import Perennial.Proof.sync.RWMutexThreads
public import Perennial.Proof.time
public import Perennial.Golang.Theory.Map
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.GhostMap
public import Perennial.IrisLib.BI

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lease

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

instance leaseItem_safeMapKey (k : LeaseItem) : SafeMapKey (GF := GF) LeaseItem.ty k where
  key_ok := trivial
  wp_go_eq_map_key k' _ s E Φ := by
    iintro HΦ
    wp_pures
    rw [show decide (k.Key' = k'.Key') = decide (k = k') by cases k; cases k'; simp]
    iapply HΦ

/-- `(*Time).Before` on a fractional points-to (2026-10-13, unit 9: the queue's `Less` reads the
items' times at the lock's share; Perennial's `Time.wp_ptr_Before` takes the whole). -/
theorem Time.wp_ptr_Before_dq (l : Loc) (t u : _root_.Perennial.time.Time) (dq : DFrac) :
    {{ (l ↦{dq} t : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType _root_.Perennial.time.Time.ty @!! go!"Before"))
        (Val #u))
    {{ (b : Bool), RET #b; l ↦{dq} t }} := by
  wp_start as Hl
  wp_auto
  wp_apply _root_.Perennial.time.Time.wp_Before
  iapply HΦ $$ Hl

/-- Two halves of a points-to agree and make the whole. -/
theorem ptsto_halves_combine {V : Type} [TypedPointsto (GF := GF) V] (l : Loc) (v w : V) :
    typedPointsto (GF := GF) l v (DFrac.own (1 : Qp).half) ∗
      typedPointsto (GF := GF) l w (DFrac.own (1 : Qp).half) ⊢
      ⌜v = w⌝ ∗ typedPointsto (GF := GF) l v (DFrac.own 1) := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %Heq
  subst Heq
  isplitr
  · ipureintro; rfl
  rw [dfrac_own_half_half 1]
  iapply ((typedPointsto_dfractional (GF := GF) l v).dfractional _ _).2
  iframe

/-- Two halves of a map points-to agree and make the whole (unit T3, L2b: the item map and the
item sets, half the lock's, half the lease owner's). -/
theorem ownMap_halves_combine {K V : Type} [ZeroVal K] [DecidableEq K] [ZeroVal V]
    [go.IntoValInj K] [go.IntoValInj V] (m : Loc) (A B : GMap K V) :
    ownMap (GF := GF) m (DFrac.own (1 : Qp).half) A ∗ ownMap (GF := GF) m (DFrac.own (1 : Qp).half) B ⊢
      ⌜A = B⌝ ∗ ownMap (GF := GF) m (DFrac.own 1) A := by
  iintro ⟨H1, H2⟩
  ihave %Heq := ownMap_agree m _ _ A B $$ [$H1 $H2]
  subst Heq
  isplitr
  · ipureintro; rfl
  have h := (ownMap_fractional (GF := GF) m A).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  iapply h.2
  iframe

/-- A map points-to in two halves. -/
theorem ownMap_halves_split {K V : Type} [ZeroVal K] [DecidableEq K] [ZeroVal V]
    [go.IntoValInj K] (m : Loc) (A : GMap K V) :
    ownMap (GF := GF) m (DFrac.own 1) A ⊢
      ownMap (GF := GF) m (DFrac.own (1 : Qp).half) A ∗ ownMap (GF := GF) m (DFrac.own (1 : Qp).half) A := by
  have h := (ownMap_fractional (GF := GF) m A).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h.1

/-- A points-to in two halves. -/
theorem ptsto_halves_split {V : Type} [TypedPointsto (GF := GF) V] (l : Loc) (v : V) :
    typedPointsto (GF := GF) l v (DFrac.own 1) ⊢
      typedPointsto (GF := GF) l v (DFrac.own (1 : Qp).half) ∗
        typedPointsto (GF := GF) l v (DFrac.own (1 : Qp).half) := by
  iintro H
  rw [dfrac_own_half_half 1]
  iapply ((typedPointsto_dfractional (GF := GF) l v).dfractional _ _).1 $$ H

/-- What a lease's `mu` guards is fractional. -/
instance leaseItems_fractional (γl : GName) (l : Loc) : Fractional (leaseItems (GF := GF) γl l) where
  fractional q1 q2 := by
    unfold leaseItems
    rw [Qp_half_add]
    constructor
    · iintro ⟨%sm, %S, %γr, #Hp, Hsm, HS, He⟩
      icases (typedPointsto_frac_add _ _ q1.half q2.half).1 $$ Hsm with ⟨Hs1, Hs2⟩
      icases ((ownMap_fractional (GF := GF) sm S).fractional q1.half q2.half).1 $$ HS with ⟨HS1, HS2⟩
      icases ((ghostMapElem_fractional (GF := GF) l γr.2.1 S).fractional q1 q2).1 $$ He with ⟨He1, He2⟩
      isplitl [Hs1 HS1 He1]
      · iexists sm, S, γr; iframe; iframe #
      · iexists sm, S, γr; iframe; iframe #
    · iintro ⟨⟨%sm1, %S1, %γr1, #Hp1, Hsm1, HS1, He1⟩, ⟨%sm2, %S2, %γr2, #Hp2, Hsm2, HS2, He2⟩⟩
      ihave %Hr := lessorPinR_agree γl γr1 γr2 $$ [$Hp1 $Hp2]
      subst Hr
      icombine Hsm1 Hsm2 gives %Hsm
      subst Hsm
      ihave %HS := ownMap_agree sm1 _ _ S1 S2 $$ [$HS1 $HS2]
      subst HS
      iexists sm1, S1, γr1
      iframe Hp1
      isplitl [Hsm1 Hsm2]
      · iapply (typedPointsto_frac_add _ _ q1.half q2.half).2; iframe
      isplitl [HS1 HS2]
      · iapply ((ownMap_fractional (GF := GF) sm1 S1).fractional q1.half q2.half).2; iframe
      · iapply ((ghostMapElem_fractional (GF := GF) l γr1.2.1 S1).fractional q1 q2).2; iframe

/-- What a lease's `expiryMu` guards is fractional. -/
instance leaseExpiry_fractional (l : Loc) : Fractional (leaseExpiry (GF := GF) l) where
  fractional q1 q2 := by
    unfold leaseExpiry
    rw [Qp_half_add]
    constructor
    · iintro ⟨%e, He⟩
      icases (typedPointsto_frac_add _ _ _ _).1 $$ He with ⟨H1, H2⟩
      isplitl [H1]
      · iexists e; iframe
      · iexists e; iframe
    · iintro ⟨⟨%e1, H1⟩, ⟨%e2, H2⟩⟩
      icombine H1 H2 gives %He
      subst He
      iexists e1
      iapply (typedPointsto_frac_add _ _ _ _).2; iframe

theorem lessorGhost_insert (lp : Loc) (γga γcl : GName) (γr : LessorRdNames) (L L' : List w64) :
    (lessorGhost lp γga γcl γr L).insert true (Sum.inr L' : LessorGV) =
      lessorGhost lp γga γcl γr L' := by
  apply GMap.ext
  intro k
  unfold lessorGhost
  cases k <;> simp [GMap.lookup_insert_eq_iff]

/-- **The live set grows by a lease that may be granted** (`leaseGranted`, D19n), with both
halves (the lessor's under `le.mu`, the owner's). -/
theorem lessor_live_grant (γl : GName) (lp : Loc) (L : List w64) (M : GMap w64 Loc) (id : w64) :
    lessorAuth (GF := GF) γl 1 lp L M ∗ leaseFrag γl (1 : Qp).half L ∗
      leaseFrag γl (1 : Qp).half L ∗ leaseGranted γl id ==∗
      lessorAuth γl 1 lp (L ++ [id]) M ∗ leaseFrag γl (1 : Qp).half (L ++ [id]) ∗
        leaseFrag γl (1 : Qp).half (L ++ [id]) := by
  unfold lessorAuth leaseFrag
  iintro ⟨⟨%γga, %γcl, %γr, Ha, Hcl, #Hgr⟩, H1, H2, #Hid⟩
  ihave #Hl : iprop([∗list] x ∈ L ++ [id], leaseGranted (GF := GF) γl x) $$ []
  · iapply BigSepL.bigSepL_snoc.2
    iframe Hgr Hid
  icases ghostMapElem_combine true γl _ _ _ _ $$ H1 H2 with ⟨H, -⟩
  ihave H : ghostMapElem (GF := GF) γl true (DFrac.own 1) (Sum.inr L : LessorGV) $$ [H]
  · rw [dfrac_own_half_half 1]; iexact H
  imod ghost_map_update (Sum.inr (L ++ [id]) : LessorGV) $$ Ha H with ⟨Ha, H⟩
  rw [lessorGhost_insert]
  isplitl [Ha Hcl]
  · iexists γga, γcl, γr
    iframe Ha Hcl
    iframe Hl
  ihave H : ghostMapElem (GF := GF) γl true (DFrac.own ((1 : Qp).half + (1 : Qp).half))
      (Sum.inr (L ++ [id]) : LessorGV) $$ [H]
  · rw [Qp.half_add_half]; iexact H
  iapply ((ghostMapElem_fractional (GF := GF) true γl (Sum.inr (L ++ [id]) : LessorGV)).fractional
    (1 : Qp).half (1 : Qp).half).1 $$ H

/-- A conjunction over a list gives the one over a filter of it. -/
theorem bigSepL_filter (P : w64 → IProp GF) (p : w64 → Bool) :
    ∀ L : List w64, ([∗list] x ∈ L, P x) ⊢ [∗list] x ∈ L.filter p, P x
  | [] => by simp only [List.filter_nil]; exact .rfl
  | x :: L => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hx, H⟩
    ihave H := bigSepL_filter P p L $$ H
    rw [List.filter_cons]
    split
    · iapply BigSepL.bigSepL_cons.2; iframe Hx H
    · iexact H

/-- **The live set loses a lease** (`Revoke`), with both halves (the lessor's under `le.mu`, the
owner's): the live set without `id`. -/
theorem lessor_live_revoke (γl : GName) (lp : Loc) (L : List w64) (M : GMap w64 Loc) (id : w64) :
    lessorAuth (GF := GF) γl 1 lp L M ∗ leaseFrag γl (1 : Qp).half L ∗
      leaseFrag γl (1 : Qp).half L ==∗
      lessorAuth γl 1 lp (L.filter (· != id)) M ∗ leaseFrag γl (1 : Qp).half (L.filter (· != id)) ∗
        leaseFrag γl (1 : Qp).half (L.filter (· != id)) := by
  unfold lessorAuth leaseFrag
  iintro ⟨⟨%γga, %γcl, %γr, Ha, Hcl, #Hgr⟩, H1, H2⟩
  ihave #Hl := bigSepL_filter (fun x => leaseGranted (GF := GF) γl x) (· != id) L $$ Hgr
  icases ghostMapElem_combine true γl _ _ _ _ $$ H1 H2 with ⟨H, -⟩
  ihave H : ghostMapElem (GF := GF) γl true (DFrac.own 1) (Sum.inr L : LessorGV) $$ [H]
  · rw [dfrac_own_half_half 1]; iexact H
  imod ghost_map_update (Sum.inr (L.filter (· != id)) : LessorGV) $$ Ha H with ⟨Ha, H⟩
  rw [lessorGhost_insert]
  isplitl [Ha Hcl]
  · iexists γga, γcl, γr
    iframe Ha Hcl
    iframe Hl
  ihave H : ghostMapElem (GF := GF) γl true (DFrac.own ((1 : Qp).half + (1 : Qp).half))
      (Sum.inr (L.filter (· != id)) : LessorGV) $$ [H]
  · rw [Qp.half_add_half]; iexact H
  iapply ((ghostMapElem_fractional (GF := GF) true γl
    (Sum.inr (L.filter (· != id)) : LessorGV)).fractional (1 : Qp).half (1 : Qp).half).1 $$ H

/-- The lessor's authority names the pin's closers' map. -/
theorem lessorAuth_pin (γl : GName) (q : Qp) (lp lp' : Loc) (L : List w64) (M : GMap w64 Loc)
    (γga γcl : GName) :
    lessorAuth (GF := GF) γl q lp L M ∗ lessorPinG γl lp' γga γcl ⊢
      ⌜lp = lp'⌝ ∗ ghostMapAuth γcl q M ∗
        (∀ M' : GMap w64 Loc, ghostMapAuth γcl q M' -∗ lessorAuth γl q lp L M') := by
  unfold lessorAuth lessorPinG lessorPinAll
  iintro ⟨⟨%γa, %γc, %γr, Ha, Hcl, #Hgr⟩, %γr', #Hp⟩
  ihave %Hl := ghost_map_lookup $$ Ha Hp
  have hl : (lessorGhost lp γa γc γr L).lookup false = some (Sum.inl (lp, γa, γc, γr)) := by
    unfold lessorGhost; simp [GMap.lookup_insert_eq_iff]
  rw [hl] at Hl
  cases Hl
  iframe Hcl
  isplitr
  · ipureintro; rfl
  iintro %M' Hcl
  iexists γga, γcl, γr
  iframe Ha Hcl Hgr

/-! ### The history's steps (Part B, 2026-10-31)

The owner appends to the lessor's history under `le.mu`'s write lock: with its half
(`leaseClosers`), the lock's quarter (`lessorMu` at fraction 1) and the invariant's quarter
(`lessorRdInv`, opened for the step). -/

/-- The history's whole authority: the owner's half, the lock's quarter, the invariant's. -/
theorem hist_full (γ : GName) (hs : List LSnap) :
    monoListAuthOwn (GF := GF) γ 1 hs ⊣⊢
      monoListAuthOwn γ (1 : Qp).half hs ∗ monoListAuthOwn γ (1 : Qp).half.half hs ∗
        monoListAuthOwn γ Qp.quarter hs := by
  have h1 := (monoListAuthOwn_fractional (GF := GF) γ hs).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h1
  have h2 := (monoListAuthOwn_fractional (GF := GF) γ hs).fractional (1 : Qp).half.half Qp.quarter
  have hq : (1 : Qp).half.half + Qp.quarter = (1 : Qp).half :=
    Subtype.ext (by simp only [Qp.val_add, Qp.val_half, Qp.quarter]; grind)
  rw [hq] at h2
  constructor
  · iintro H
    icases h1.1 $$ H with ⟨Ho, H⟩
    icases h2.1 $$ H with ⟨Hl, Ha⟩
    iframe
  · iintro ⟨Ho, Hl, Ha⟩
    iapply h1.2
    iframe Ho
    iapply h2.2
    iframe

/-- **A reader under `le.mu` sees the history's last snapshot** (`Lookup`): the lock's share of
the history has it, at an index no earlier than the reader's lower bound. -/
theorem lockHist_at (γl : GName) (γr : LessorRdNames) (q : Qp) (hs : List LSnap) (σ : LSnap)
    (m : Nat) (hlast : hs.getLast? = some σ) :
    lessorLb (GF := GF) γl m ∗ lessorPinR γl γr ∗ monoListAuthOwn γr.1 q hs ⊢
      monoListAuthOwn γr.1 q hs ∗ ⌜m ≤ hs.length - 1⌝ ∗ lessorAt γl (hs.length - 1) σ := by
  unfold lessorLb lessorAt
  iintro ⟨⟨%γr', %hs', #Hpr', #Hlb, %Hm⟩, #Hpr, Ha⟩
  ihave %Hr := lessorPinR_agree γl γr γr' $$ [$Hpr $Hpr']
  subst Hr
  ihave %Hpre := mono_list_auth_lb_valid γr.1 q hs hs' $$ Ha Hlb
  ihave #Hlb' := monoListLbOwn_get γr.1 q hs $$ Ha
  have ⟨hσ, hpos⟩ := getLast?_getElem? hlast
  ihave #Hidx := monoListIdxOwn_get (hs.length - 1) σ hσ $$ Hlb'
  iframe Ha
  isplitr
  · ipureintro
    have := Hpre.2.length_le
    omega
  iexists γr; iframe Hpr Hidx

/-- The last snapshot of a tied history is tied (R5), under the readers' invariant's later (#90 pg76: `ttlTie`
holds TTL records, not timeless). -/
theorem ties_last (γl : GName) {hs : List LSnap} {τ : LSnap} (hlast : hs.getLast? = some τ) :
    (▷ [∗list] σ ∈ hs, ttlTie (GF := GF) γl σ) ⊢ ▷ ttlTie γl τ :=
  later_mono (BigSepL.bigSepL_lookup (Φ := fun _ σ => ttlTie (GF := GF) γl σ) (getLast?_getElem? hlast).1)

/-- A tied history with a tied snapshot appended (R5), under the later. -/
theorem ties_snoc (γl : GName) (hs : List LSnap) (σ' : LSnap) :
    (▷ [∗list] σ ∈ hs, ttlTie (GF := GF) γl σ) ∗ ▷ ttlTie γl σ' ⊢ ▷ [∗list] σ ∈ hs ++ [σ'], ttlTie γl σ :=
  later_sep.2.trans (later_mono BigSepL.bigSepL_snoc.2)

/-- `Grant`'s snapshot is tied (R5, `ttlTie_insert`), under the later. -/
theorem ttlTie_insertL (γl : GName) (M : GMap w64 Loc) (I I' : GMap LeaseItem w64) (T : GMap w64 w64)
    (id : w64) (l : Loc) (t : w64) (hid : M.lookup id = none) :
    (▷ ttlTie (GF := GF) γl (M, I, T)) ∗ lsF go!"ttl" l ↦□ t ∗ ttlRec γl id (sint.Z t) ⊢
      ▷ ttlTie γl ((M.insert id l, I', T.insert id t) : LSnap) :=
  (sep_mono_right (later_intro (P := iprop(lsF go!"ttl" l ↦□ t ∗ ttlRec γl id (sint.Z t))))).trans
    (later_sep.2.trans (later_mono (ttlTie_insert γl M I I' T id l t hid)))

/-- **The owner's snapshot has its items on live leases** (auth-lease S4 item 7b): every item's lease is in `L`,
the live set of the lease map `C`. -/
theorem itemsLive_of {C : GMap w64 Loc} {I : GMap LeaseItem w64} {L : List w64} (T : GMap w64 w64)
    (hIL : ∀ (it : LeaseItem) (id : w64), I.lookup it = some id → id ∈ L)
    (hC : ∀ id : w64, id ∈ L ↔ (C.lookup id).isSome) : itemsLive (C, I, T) :=
  fun it id h => (hC id).1 (hIL it id h)

/-- **A push keeps the windows** (auth-lease S4 item 7b, 2026-11-17): the owner's open window `w` is the list's,
the new snapshot a step of it from the last, its items live if the last one's are. -/
theorem winBody_push (γr : LessorRdNames) (hs : List LSnap) (τ σ' : LSnap) (w : Option LWin)
    (hlast : hs.getLast? = some τ) (hstep : winStep w τ.2.1 σ'.2.1) (hlive : itemsLive τ → itemsLive σ') :
    lessorWinBody (GF := GF) γr hs ∗ winOwn γr w ⊢ lessorWinBody γr (hs ++ [σ']) ∗ winOwn γr w := by
  unfold lessorWinBody winOwn
  iintro ⟨⟨%ws, Ha, %Hok⟩, %ws0, Ho, %Hw⟩
  ihave %Hag := monoListAuthOwn_agree γr.2.2.2.2.2.1 _ _ ws ws0 $$ Ha Ho
  obtain ⟨-, rfl⟩ := Hag
  isplitl [Ha]
  · iexists ws; iframe Ha; ipureintro
    refine ⟨winsOk_snoc Hok.1 hlast (by rw [Hw]; exact hstep), fun σ hσ => ?_⟩
    rcases List.mem_append.1 hσ with h | h
    · exact Hok.2 σ h
    · rw [List.mem_singleton] at h; subst h
      exact hlive (Hok.2 τ (List.mem_of_getLast? hlast))
  iexists ws; iframe Ho; ipureintro; exact Hw

/-- The windows' list's whole authority: the invariant's half, the owner's quarter, the tie's quarter. -/
theorem win_full (γ : GName) (ws : List LWinRec) :
    monoListAuthOwn (GF := GF) γ 1 ws ⊣⊢
      monoListAuthOwn γ (1 : Qp).half ws ∗ monoListAuthOwn γ Qp.quarter ws ∗
        monoListAuthOwn γ Qp.quarter ws := by
  have h1 := (monoListAuthOwn_fractional (GF := GF) γ ws).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h1
  have h2 := (monoListAuthOwn_fractional (GF := GF) γ ws).fractional Qp.quarter Qp.quarter
  have hq : Qp.quarter + Qp.quarter = (1 : Qp).half :=
    Subtype.ext (by simp only [Qp.val_add, Qp.val_half, Qp.val_quarter]; grind)
  rw [hq] at h2
  constructor
  · iintro H
    icases h1.1 $$ H with ⟨Hi, H⟩
    icases h2.1 $$ H with ⟨Ho, Ht⟩
    iframe
  · iintro ⟨Hi, Ho, Ht⟩
    iapply h1.2
    iframe Hi
    iapply h2.2
    iframe

/-- **A new entry of the windows' list** (auth-lease S4 item 7b, 2026-11-17): with the owner's resource and the tie's
quarter, the list gains an entry at the history's last index `s`, whose snapshot `σ` has the owner's item map: a
window with the target `T` (`x = some T`: `win_open`; the owner's open window is then `(s, T)`) or a free marker
(`x = none`: `win_free`; no window open). The tie learns the owner's previous window. -/
theorem win_push (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (w : Option LWin)
    (ws : List LWinRec) (x : Option (GMap LeaseItem w64)) (E : CoPset) (hE : ↑lessorRdN ⊆ E) :
    lessorRdInv (GF := GF) γl ∗ leaseOwnW γl L I w ∗ lessorWinTie γl ws ⊢
    |={E}=> ∃ (s : Nat) (σ : LSnap), ⌜σ.2.1 = I ∧ lastWin ws = w⌝ ∗ lessorAt γl s σ ∗
      leaseOwnW γl L I (x.map (fun T => (s, T))) ∗ lessorWinTie γl (ws ++ [(s, x)]) := by
  unfold lessorRdInv leaseOwnW leaseClosers lessorWinTie winOwn
  iintro ⟨⟨%γr1, #Hp1, #Hinv, -⟩, ⟨Hf, %lp, %γga, %γcl, %C, %im, #Hp, %HC, Him, HI, %HIL, %HIS, Hcs,
    %γr, %hs, %Sm, #Hpr, Ha, %Hlast, HSm, %ws0, Hwo, %Hw⟩, %γr2, #Hp2, Hwt⟩
  ihave %H1 := lessorPinR_agree γl γr γr1 $$ [$Hpr $Hp1]
  ihave %H2 := lessorPinR_agree γl γr γr2 $$ [$Hpr $Hp2]
  subst H1; subst H2
  ihave %Hag := monoListAuthOwn_agree γr.2.2.2.2.2.1 _ _ ws0 ws $$ Hwo Hwt
  obtain ⟨-, rfl⟩ := Hag
  obtain ⟨T, hT⟩ := Hlast
  obtain ⟨hσ, hlen⟩ := getLast?_getElem? hT
  ihave #Hlb := monoListLbOwn_get γr.1 _ hs $$ Ha
  ihave #Hidx := monoListIdxOwn_get (hs.length - 1) (C, I, T) hσ $$ Hlb
  iinv Hinv with Hb Hclose
  iunfold lessorRdBody at Hb
  icases Hb with ⟨%hs0, %Sm0, >Hh, >HS, >%Hok, >%Hmono, >HU, #Htie, #>Hids, >HW, >HQ⟩
  ihave %Hh := monoListAuthOwn_agree γr.1 _ _ hs hs0 $$ Ha Hh
  obtain ⟨-, rfl⟩ := Hh
  iunfold lessorWinBody at HW
  icases HW with ⟨%ws1, Hwi, %HWok⟩
  ihave %Hag := monoListAuthOwn_agree γr.2.2.2.2.2.1 _ _ ws0 ws1 $$ Hwo Hwi
  obtain ⟨-, rfl⟩ := Hag
  ihave Hfull := (win_full γr.2.2.2.2.2.1 ws0).2 $$ [$Hwi $Hwo $Hwt]
  imod monoListAuthOwn_update_app [(hs.length - 1, x)] $$ Hfull with ⟨Hfull, -⟩
  icases (win_full γr.2.2.2.2.2.1 _).1 $$ Hfull with ⟨Hwi, Hwo, Hwt⟩
  imod Hclose $$ [Hh HS HU HQ Hwi] with -
  · inext; iunfold lessorRdBody; iexists hs, Sm0; iframe Hh HS HU Htie Hids HQ
    isplitr
    · ipureintro; exact Hok
    isplitr
    · ipureintro; exact Hmono
    iunfold lessorWinBody
    iexists ws0 ++ [(hs.length - 1, x)]; iframe Hwi
    ipureintro; exact ⟨winsOk_open HWok.1 hlen x, HWok.2⟩
  imodintro
  iexists hs.length - 1, (C, I, T)
  isplitr
  · ipureintro; exact ⟨rfl, Hw⟩
  isplitr
  · iunfold lessorAt; iexists γr; iframe Hpr Hidx
  isplitl [Hf Him HI Hcs Ha HSm Hwo]
  · iframe Hf
    iexists lp, γga, γcl, C, im
    iframe Hp Him HI Hcs
    isplitr; · ipureintro; exact HC
    isplitr; · ipureintro; exact HIL
    isplitr; · ipureintro; exact HIS
    iexists γr, hs, Sm; iframe Hpr Ha HSm
    isplitr; · ipureintro; exact ⟨T, hT⟩
    iexists ws0 ++ [(hs.length - 1, x)]; iframe Hwo
    ipureintro; exact lastWin_snoc ws0 _ x
  iexists γr; iframe Hpr Hwt

/-- **The owner's witness** (auth-lease S4 item 7b F1, 2026-11-17): the history's last index, whose snapshot has the
owner's item map, is in the owner's open window (its start is an index of the history, `winsOk`). -/
theorem win_wit (γl : GName) (L : List w64) (I : GMap LeaseItem w64) (w : Option LWin) (E : CoPset)
    (hE : ↑lessorRdN ⊆ E) :
    lessorRdInv (GF := GF) γl ∗ leaseOwnW γl L I w ⊢ |={E}=> leaseOwnW γl L I w ∗ winWit γl w I := by
  cases w with
  | none => iintro ⟨-, H⟩; iframe H; unfold winWit; imodintro; itrivial
  | some v =>
  obtain ⟨s, T0⟩ := v
  unfold lessorRdInv leaseOwnW leaseClosers winOwn
  iintro ⟨⟨%γr1, #Hp1, #Hinv, -⟩, ⟨Hf, %lp, %γga, %γcl, %C, %im, #Hp, %HC, Him, HI, %HIL, %HIS, Hcs,
    %γr, %hs, %Sm, #Hpr, Ha, %Hlast, HSm, %ws0, Hwo, %Hw⟩⟩
  ihave %H1 := lessorPinR_agree γl γr γr1 $$ [$Hpr $Hp1]
  subst H1
  obtain ⟨T, hT⟩ := Hlast
  obtain ⟨hσ, hlen⟩ := getLast?_getElem? hT
  ihave #Hlb := monoListLbOwn_get γr.1 _ hs $$ Ha
  ihave #Hidx := monoListIdxOwn_get (hs.length - 1) (C, I, T) hσ $$ Hlb
  iinv Hinv with Hb Hclose
  iunfold lessorRdBody at Hb
  icases Hb with ⟨%hs0, %Sm0, >Hh, >HS, >%Hok, >%Hmono, >HU, #Htie, #>Hids, >HW, >HQ⟩
  ihave %Hh := monoListAuthOwn_agree γr.1 _ _ hs hs0 $$ Ha Hh
  obtain ⟨-, rfl⟩ := Hh
  iunfold lessorWinBody at HW
  icases HW with ⟨%ws1, Hwi, %HWok⟩
  ihave %Hag := monoListAuthOwn_agree γr.2.2.2.2.2.1 _ _ ws0 ws1 $$ Hwo Hwi
  obtain ⟨-, rfl⟩ := Hag
  have hs_lt : s < hs.length := by
    unfold lastWin at Hw
    split at Hw
    · rename_i s' T' hl
      simp only [Option.some.injEq, Prod.mk.injEq] at Hw
      obtain ⟨rfl, -⟩ := Hw
      exact HWok.1.1 _ _ (List.getLast?_eq_getElem? ▸ hl)
    · cases Hw
  imod Hclose $$ [Hh HS HU HQ Hwi] with -
  · inext; iunfold lessorRdBody; iexists hs, Sm0; iframe Hh HS HU Htie Hids HQ
    isplitr
    · ipureintro; exact Hok
    isplitr
    · ipureintro; exact Hmono
    iunfold lessorWinBody
    iexists ws0; iframe Hwi
    ipureintro; exact HWok
  imodintro
  isplitl [Hf Him HI Hcs Ha HSm Hwo]
  · iframe Hf
    iexists lp, γga, γcl, C, im
    iframe Hp Him HI Hcs
    isplitr; · ipureintro; exact HC
    isplitr; · ipureintro; exact HIL
    isplitr; · ipureintro; exact HIS
    iexists γr, hs, Sm; iframe Hpr Ha HSm
    isplitr; · ipureintro; exact ⟨T, hT⟩
    iexists ws0; iframe Hwo
    ipureintro; exact Hw
  unfold winWit
  iexists hs.length - 1, (C, I, T)
  isplitr
  · iunfold lessorAt; iexists γr; iframe Hpr Hidx
  ipureintro; exact ⟨by omega, rfl⟩

/-- **The owner appends a snapshot** (`Revoke`, the item sets unchanged). -/
theorem hist_append (γl : GName) (γr : LessorRdNames) (hs : List LSnap)
    (Sm : GMap Loc (GMap LeaseItem Unit)) (τ σ' : LSnap) (E : CoPset) (hE : ↑lessorRdN ⊆ E)
    (hlast : hs.getLast? = some τ)
    (htie : (∀ id : w64, (τ.2.2.lookup id).isSome ↔ (τ.1.lookup id).isSome) → tieSub τ σ')
    (hstep : setsOk hs Sm → histOk (receiptBound GF) hs → setsOk (hs ++ [σ']) Sm ∧ histOk (receiptBound GF) (hs ++ [σ']))
    (hmono : γr.2.2.1 = true → histMono hs → histMono (hs ++ [σ']))
    (honce : histOnce hs → histOnce (hs ++ [σ'])) (hhas : ∀ id : w64, snapHas σ' id → snapHas τ id)
    (w : Option LWin) (hwstep : winStep w τ.2.1 σ'.2.1) (hlive : itemsLive τ → itemsLive σ') :
    lessorRdInv (GF := GF) γl ∗ lessorPinR γl γr ∗ monoListAuthOwn γr.1 (1 : Qp).half hs ∗
      monoListAuthOwn γr.1 (1 : Qp).half.half hs ∗ ghostMapAuth γr.2.1 (1 : Qp).half Sm ∗ winOwn γr w ⊢
    |={E}=> monoListAuthOwn γr.1 (1 : Qp).half (hs ++ [σ']) ∗
      monoListAuthOwn γr.1 (1 : Qp).half.half (hs ++ [σ']) ∗ ghostMapAuth γr.2.1 (1 : Qp).half Sm ∗
      winOwn γr w := by
  unfold lessorRdInv
  iintro ⟨⟨%γr1, #Hp1, #Hinv, -⟩, #Hp, Ho, Hl, HSo, Hwo⟩
  ihave %H1 := lessorPinR_agree γl γr γr1 $$ [$Hp $Hp1]
  subst H1
  iinv Hinv with Hb Hclose
  iunfold lessorRdBody at Hb
  icases Hb with ⟨%hs0, %Sm0, >Ha, >HS, >%Hok, >%Hmono, >HU, #Htie, #>Hids, >HW, >HQ⟩
  icases HU with ⟨%U, HU, %HUo⟩
  icases HQ with ⟨%Q, HQ, %HQo⟩
  ihave %Hh := monoListAuthOwn_agree γr.1 _ _ hs hs0 $$ Ho Ha
  obtain ⟨-, rfl⟩ := Hh
  ihave %HSm := ghostMapAuth_agree γr.2.1 _ _ Sm Sm0 $$ HSo HS
  subst HSm
  ihave #Hτ := ties_last γl hlast $$ Htie
  ihave HτD := later_mono (ttlTie_dom γl τ) $$ Hτ
  icases HτD with >%HτD
  ihave #Hσ' := later_mono (ttlTie_sub γl (htie HτD)) $$ Hτ
  ihave #Htie' := ties_snoc γl hs σ' $$ [$Htie $Hσ']
  ihave Hfull := (hist_full γr.1 hs).2 $$ [$Ho $Hl $Ha]
  imod monoListAuthOwn_update_app [σ'] $$ Hfull with ⟨Hfull, -⟩
  icases (hist_full γr.1 _).1 $$ Hfull with ⟨Ho, Hl, Ha⟩
  ihave ⟨HW, Hwo⟩ := winBody_push γr hs τ σ' w hlast hwstep hlive $$ [$HW $Hwo]
  imod Hclose $$ [Ha HS HU HQ HW] with -
  · inext; iunfold lessorRdBody; iexists hs ++ [σ'], Sm; iframe Ha HS Htie' Hids HW
    isplitr
    · ipureintro; exact hstep Hok.1 Hok.2
    isplitr
    · ipureintro; exact fun h => hmono h (Hmono h)
    isplitl [HU]
    · iexists U; iframe HU; ipureintro; exact ⟨honce HUo.1, histIn_snoc hlast hhas HUo.2.1, histCover_snoc σ' HUo.2.2⟩
    iexists Q; iframe HQ; ipureintro; exact reqOk_snoc_sub hlast (htie HτD) HQo
  imodintro
  iframe

/-- **The owner appends a snapshot and changes the lease `l`'s item set** (`Attach`,
`Detach`: under `l.mu`'s write lock too, whose element of the item sets' map it holds whole). -/
theorem hist_append_set (γl : GName) (γr : LessorRdNames) (hs : List LSnap)
    (Sm : GMap Loc (GMap LeaseItem Unit)) (τ σ' : LSnap) (l : Loc) (S S' : GMap LeaseItem Unit)
    (E : CoPset) (hE : ↑lessorRdN ⊆ E) (hlast : hs.getLast? = some τ)
    (htie : (∀ id : w64, (τ.2.2.lookup id).isSome ↔ (τ.1.lookup id).isSome) → tieSub τ σ')
    (hstep : setsOk hs Sm → histOk (receiptBound GF) hs → Sm.lookup l = some S →
      setsOk (hs ++ [σ']) (Sm.insert l S') ∧ histOk (receiptBound GF) (hs ++ [σ']))
    (hmono : γr.2.2.1 = true → histMono hs → histMono (hs ++ [σ']))
    (honce : histOnce hs → histOnce (hs ++ [σ'])) (hhas : ∀ id : w64, snapHas σ' id → snapHas τ id)
    (w : Option LWin) (hwstep : winStep w τ.2.1 σ'.2.1) (hlive : itemsLive τ → itemsLive σ') :
    lessorRdInv (GF := GF) γl ∗ lessorPinR γl γr ∗ monoListAuthOwn γr.1 (1 : Qp).half hs ∗
      monoListAuthOwn γr.1 (1 : Qp).half.half hs ∗ ghostMapAuth γr.2.1 (1 : Qp).half Sm ∗
      ghostMapElem γr.2.1 l (DFrac.own 1) S ∗ winOwn γr w ⊢
    |={E}=> monoListAuthOwn γr.1 (1 : Qp).half (hs ++ [σ']) ∗
      monoListAuthOwn γr.1 (1 : Qp).half.half (hs ++ [σ']) ∗
      ghostMapAuth γr.2.1 (1 : Qp).half (Sm.insert l S') ∗ ghostMapElem γr.2.1 l (DFrac.own 1) S' ∗
      winOwn γr w := by
  unfold lessorRdInv
  iintro ⟨⟨%γr1, #Hp1, #Hinv, -⟩, #Hp, Ho, Hl, HSo, He, Hwo⟩
  ihave %H1 := lessorPinR_agree γl γr γr1 $$ [$Hp $Hp1]
  subst H1
  iinv Hinv with Hb Hclose
  iunfold lessorRdBody at Hb
  icases Hb with ⟨%hs0, %Sm0, >Ha, >HS, >%Hok, >%Hmono, >HU, #Htie, #>Hids, >HW, >HQ⟩
  icases HU with ⟨%U, HU, %HUo⟩
  icases HQ with ⟨%Q, HQ, %HQo⟩
  ihave %Hh := monoListAuthOwn_agree γr.1 _ _ hs hs0 $$ Ho Ha
  obtain ⟨-, rfl⟩ := Hh
  ihave %HSm := ghostMapAuth_agree γr.2.1 _ _ Sm Sm0 $$ HSo HS
  subst HSm
  ihave #Hτ := ties_last γl hlast $$ Htie
  ihave HτD := later_mono (ttlTie_dom γl τ) $$ Hτ
  icases HτD with >%HτD
  ihave #Hσ' := later_mono (ttlTie_sub γl (htie HτD)) $$ Hτ
  ihave #Htie' := ties_snoc γl hs σ' $$ [$Htie $Hσ']
  ihave %HlS := ghost_map_lookup $$ HSo He
  ihave Hfull := (hist_full γr.1 hs).2 $$ [$Ho $Hl $Ha]
  imod monoListAuthOwn_update_app [σ'] $$ Hfull with ⟨Hfull, -⟩
  icases (hist_full γr.1 _).1 $$ Hfull with ⟨Ho, Hl, Ha⟩
  ihave HSf := (ghostMapAuth_halves γr.2.1 Sm).2 $$ [$HSo $HS]
  imod ghost_map_update S' $$ HSf He with ⟨HSf, He⟩
  icases (ghostMapAuth_halves γr.2.1 _).1 $$ HSf with ⟨HSo, HS⟩
  ihave ⟨HW, Hwo⟩ := winBody_push γr hs τ σ' w hlast hwstep hlive $$ [$HW $Hwo]
  imod Hclose $$ [Ha HS HU HQ HW] with -
  · inext; iunfold lessorRdBody; iexists hs ++ [σ'], Sm.insert l S'; iframe Ha HS Htie' HW
    isplitr
    · ipureintro; exact hstep Hok.1 Hok.2 HlS
    isplitr
    · ipureintro; exact fun h => hmono h (Hmono h)
    isplitl [HU]
    · iexists U; iframe HU; ipureintro; exact ⟨honce HUo.1, histIn_snoc hlast hhas HUo.2.1, histCover_snoc σ' HUo.2.2⟩
    isplitr
    · iapply (BigSepM.bigSepM_insert_exist_elim (Φ := fun l _ => iprop(∃ id : w64, lsF go!"ID" l ↦□ id))
        (x' := S') (show Iris.Std.PartialMap.get? Sm l = some S from HlS) .rfl)
      iexact Hids
    iexists Q; iframe HQ; ipureintro; exact reqOk_snoc_sub hlast (htie HτD) HQo
  imodintro
  iframe

/-- (#90 pg95, ledger pg93 (c′)) **A fresh grant's id is in no snapshot** (`Grant`, before its reader append): the
id is not in the last snapshot's map `M`, and either the lessor is monotone (`histMono`: no id leaves the maps) or the
id is not in `U` (`histIn`). Read under the reader invariant; the caller's resources come back. -/
theorem lessor_fresh_absent (γl : GName) (γr : LessorRdNames) (hs : List LSnap) (M : GMap w64 Loc)
    (I : GMap LeaseItem w64) (T : GMap w64 w64) (id : w64) (U : List w64) (E : CoPset) (hE : ↑lessorRdN ⊆ E)
    (hlast : hs.getLast? = some (M, I, T)) (hM : M.lookup id = none) :
    lessorRdInv (GF := GF) γl ∗ lessorPinR γl γr ∗ monoListAuthOwn γr.1 (1 : Qp).half.half hs ∗
      (lessorModeIs γl true ∨ ⌜id ∉ U⌝) ∗ leaseEver γl U ⊢
    |={E}=> monoListAuthOwn γr.1 (1 : Qp).half.half hs ∗ (lessorModeIs γl true ∨ ⌜id ∉ U⌝) ∗
      leaseEver γl U ∗ ⌜¬ everIn hs id⌝ := by
  iintro ⟨#Hri, #Hp, Hl, #Hfr, HUo⟩
  iunfold lessorRdInv at Hri
  icases Hri with ⟨%γr1, #Hp1, #Hinv, -⟩
  iunfold leaseEver at HUo
  icases HUo with ⟨%γr2, #Hp2, HUo⟩
  ihave %H1 := lessorPinR_agree γl γr γr1 $$ [$Hp $Hp1]
  subst H1
  ihave %H2 := lessorPinR_agree γl γr γr2 $$ [$Hp $Hp2]
  subst H2
  ihave %Hfr' : ⌜γr.2.2.1 = true ∨ id ∉ U⌝ $$ []
  · icases Hfr with (#Hmode | %Hn)
    · ihave %Hm := lessorModeIs_pin γl true γr $$ [$Hmode $Hp]
      ipureintro; exact Or.inl Hm
    · ipureintro; exact Or.inr Hn
  iinv Hinv with Hb Hclose
  iunfold lessorRdBody at Hb
  icases Hb with ⟨%hs0, %Sm0, >Ha, >HS, >%Hok, >%Hmono, >HU, #Htie, #>Hids, >HW, >HQ⟩
  icases HU with ⟨%U0, HU, %HUi⟩
  ihave %HUe := dghostVar_agree γr.2.2.2.1 _ _ _ _ $$ HUo HU
  subst HUe
  ihave %Hh := monoListAuthOwn_agree γr.1 _ _ hs hs0 $$ Hl Ha
  obtain ⟨-, rfl⟩ := Hh
  have hev : ¬ everIn hs id := by
    rcases Hfr' with h | h
    · exact not_everIn_of_mono hlast (Hmono h) hM
    · exact not_everIn_of_histIn HUi.2.1 h
  imod Hclose $$ [Ha HS HU HQ HW] with -
  · inext
    iunfold lessorRdBody
    iexists hs, Sm0
    iframe Ha HS Htie Hids HW HQ
    isplitr
    · ipureintro; exact Hok
    isplitr
    · ipureintro; exact Hmono
    iexists U
    iframe HU
    ipureintro; exact HUi
  imodintro
  iframe Hl Hfr
  isplitl [HUo]
  · iunfold leaseEver
    iexists γr
    iframe Hp HUo
  ipureintro; exact hev

/-- **`Grant`'s step**: a fresh `*Lease` `l` of `id` (its `ID` owned whole, so not in the item
sets' map, so in no snapshot) is registered with the empty set, its `ID` made read-only, and the
snapshot with `l` in the lease map appended. -/
theorem grant_hist (γl : GName) (γr : LessorRdNames) (hs : List LSnap)
    (Sm : GMap Loc (GMap LeaseItem Unit)) (M : GMap w64 Loc) (I : GMap LeaseItem w64)
    (T : GMap w64 w64) (id : w64) (t : w64)
    (l : Loc) (E : CoPset) (hE : ↑lessorRdN ⊆ E) (hlast : hs.getLast? = some (M, I, T))
    (hM : M.lookup id = none) (hI : ∀ it : LeaseItem, I.lookup it ≠ some id) (U : List w64)
    (hfresh : γr.2.2.1 = true ∨ id ∉ U) (r : w64) (hrt : sint.Z r ≤ sint.Z t) (w : Option LWin) :
    lessorRdInv (GF := GF) γl ∗ lessorPinR γl γr ∗ monoListAuthOwn γr.1 (1 : Qp).half hs ∗
      monoListAuthOwn γr.1 (1 : Qp).half.half hs ∗ ghostMapAuth γr.2.1 (1 : Qp).half Sm ∗
      lsF go!"ID" l ↦ id ∗ lsF go!"ttl" l ↦□ t ∗ ttlRec γl id (sint.Z t) ∗ leaseEver γl U ∗ winOwn γr w ⊢
    |={E}=> winOwn γr w ∗ monoListAuthOwn γr.1 (1 : Qp).half (hs ++ [(M.insert id l, I, T.insert id t)]) ∗
      monoListAuthOwn γr.1 (1 : Qp).half.half (hs ++ [(M.insert id l, I, T.insert id t)]) ∗
      ghostMapAuth γr.2.1 (1 : Qp).half (Sm.insert l (∅ : GMap LeaseItem Unit)) ∗
      ghostMapElem γr.2.1 l (DFrac.own 1) (∅ : GMap LeaseItem Unit) ∗ lsF go!"ID" l ↦□ id ∗
      leaseEver γl (U ++ [id]) ∗ leaseReqIs γl id r := by
  unfold lessorRdInv leaseEver leaseReqIs
  iintro ⟨⟨%γr1, #Hp1, #Hinv, -⟩, #Hp, Ho, Hl, HSo, HID, #Httl, #HttlR, ⟨%γr2, #Hp2, HUo⟩, Hwo⟩
  ihave %H1 := lessorPinR_agree γl γr γr1 $$ [$Hp $Hp1]
  subst H1
  ihave %H2 := lessorPinR_agree γl γr γr2 $$ [$Hp $Hp2]
  subst H2
  iinv Hinv with Hb Hclose
  iunfold lessorRdBody at Hb
  icases Hb with ⟨%hs0, %Sm0, >Ha, >HS, >%Hok, >%Hmono, >HU, #Htie, #>Hids, >HW, >HQ⟩
  icases HU with ⟨%U0, HU, %HUi⟩
  icases HQ with ⟨%Q, HQ, %HQo⟩
  ihave %HUe := dghostVar_agree γr.2.2.2.1 _ _ _ _ $$ HUo HU
  subst HUe
  ihave %Hh := monoListAuthOwn_agree γr.1 _ _ hs hs0 $$ Ho Ha
  obtain ⟨-, rfl⟩ := Hh
  ihave %HSm := ghostMapAuth_agree γr.2.1 _ _ Sm Sm0 $$ HSo HS
  subst HSm
  cases Hfresh : Sm.lookup l with
  | some S =>
    ihave ⟨%id', HID'⟩ := BigSepM.bigSepM_lookup Hfresh $$ Hids
    iexfalso
    iapply w64_own_discard_false _ id id' $$ [$HID $HID']
  | none =>
  have hnew : ∀ (k : Nat) (τ : LSnap) (id' : w64), hs[k]? = some τ → τ.1.lookup id' ≠ some l :=
    fun k τ id' hk h => by have := Hok.1.1 k τ id' l hk h; rw [Hfresh] at this; cases this
  ihave #Hτ := ties_last γl hlast $$ Htie
  ihave #Hσ' := ttlTie_insertL γl M I I T id l t hM $$ [$Hτ $Httl $HttlR]
  ihave #Htie' := ties_snoc γl hs _ $$ [$Htie $Hσ']
  ihave Hfull := (hist_full γr.1 hs).2 $$ [$Ho $Hl $Ha]
  imod monoListAuthOwn_update_app [(M.insert id l, I, T.insert id t)] $$ Hfull with ⟨Hfull, -⟩
  icases (hist_full γr.1 _).1 $$ Hfull with ⟨Ho, Hl, Ha⟩
  ihave HSf := (ghostMapAuth_halves γr.2.1 Sm).2 $$ [$HSo $HS]
  imod ghost_map_insert l (∅ : GMap LeaseItem Unit) Hfresh $$ HSf with ⟨HSf, He⟩
  icases (ghostMapAuth_halves γr.2.1 _).1 $$ HSf with ⟨HSo, HS⟩
  ipersist HID
  imod dghostVar_update_halves (U ++ [id]) γr.2.2.2.1 U U $$ HUo HU with ⟨HUo, HU⟩
  have hev : ¬ everIn hs id := by
    rcases hfresh with h | h
    · exact not_everIn_of_mono hlast (Hmono h) hM
    · exact not_everIn_of_histIn HUi.2.1 h
  have hQn : Q.lookup id = none := by
    cases hq : Q.lookup id with
    | none => rfl
    | some r' => exact absurd (HQo.2 id r' hq) hev
  imod ghost_map_insert id r hQn $$ HQ with ⟨HQ, Hqe⟩
  imod ghostMapElem_persist id γr.2.2.2.2.1 _ r $$ Hqe with #Hqe
  ihave ⟨HW, Hwo⟩ := winBody_push γr hs (M, I, T) (M.insert id l, I, T.insert id t) w hlast
    (winStep_same w I) (fun hl it x hx => by
      have := hl it x hx
      show ((M.insert id l).lookup x).isSome
      rw [GMap.lookup_insert_is_Some]
      by_cases h : id = x
      · exact Or.inl h
      · exact Or.inr ⟨h, this⟩) $$ [$HW $Hwo]
  imod Hclose $$ [Ha HS HU HQ HW] with -
  · inext; iunfold lessorRdBody; iexists hs ++ [(M.insert id l, I, T.insert id t)], Sm.insert l ∅
    iframe Ha HS Htie' HW
    isplitr
    · ipureintro; exact setsOk_grant hlast Hok.1 Hok.2 hM hI hnew
    isplitr
    · ipureintro
      exact fun h => histMono_snoc hlast (fun k hk => by
        rw [GMap.lookup_insert_is_Some]
        by_cases hk' : id = k
        · exact Or.inl hk'
        · exact Or.inr ⟨hk', hk⟩) (Hmono h)
    isplitl [HU]
    · iexists U ++ [id]; iframe HU; ipureintro
      refine ⟨histOnce_grant hlast hev HUi.1, ?_, fun u hu => ?_⟩
      rotate_left
      · rcases List.mem_append.1 hu with hu | hu
        · exact everIn_snoc_of _ (HUi.2.2 u hu)
        · rw [List.mem_singleton] at hu; subst hu
          exact everIn_last hs _ _ (by simp [GMap.lookup_insert])
      apply histIn_snoc_new (histIn_mono HUi.2.1 (fun x hx => List.mem_append_left _ hx))
      intro x hx
      by_cases hxi : id = x
      · subst hxi; exact List.mem_append_right _ (List.mem_singleton_self _)
      · apply List.mem_append_left
        apply HUi.2.1 _ (M, I, T) x (getLast?_getElem? hlast).1
        rcases hx with hx | ⟨it, hx⟩
        · left; dsimp only at hx ⊢; rw [GMap.lookup_insert_ne _ _ hxi] at hx; exact hx
        · right; exact ⟨it, hx⟩
    isplitr
    · iapply (BigSepM.bigSepM_insert (Φ := fun l _ => iprop(∃ id : w64, lsF go!"ID" l ↦□ id))
        (show Iris.Std.PartialMap.get? Sm l = none from Hfresh)).2
      isplitr
      · iexists id; iexact HID
      iexact Hids
    iexists Q.insert id r; iframe HQ; ipureintro; exact reqOk_grant hlast hev hrt HQo
  imodintro
  iframe Ho Hl HSo He HID Hwo
  isplitl [HUo]
  · iexists γr; iframe Hp HUo
  iexists γr; iframe Hp Hqe

/-- **A lock's spare reader slots make a thread pool** (Part B; the lease-read plan): the
`actualMaxReaders - 1 = 2^30 - 2` slots `init_RWMutex` leaves after one, a level-`leaseLvl` (0) pool, under
`threadBound GF ≤ 2^30 - 1`. -/
theorem slotsPool (N : Namespace) (Q : IProp GF) (E : CoPset) :
    ([∗list] _x ∈ List.replicate (sync.rwmutex.actualMaxReaders.toNat - 1) (), Q) ⊢
      |={E}=> □ (⌜threadBound GF ≤ 2 ^ 30 - 1⌝ → ∃ γp : GName, threadPool.isThreadPoolL N leaseLvl γp Q) := by
  iintro Hrest
  by_cases hb : threadBound GF ≤ 2 ^ 30 - 1
  · have hn : threadBound GF ≤ (sync.rwmutex.actualMaxReaders.toNat - 1) + 1 := by
      rw [sync.rwmutex.actualMaxReaders_unseal]; simp; omega
    imod threadPool.initL N leaseLvl Q E _ hn $$ Hrest with ⟨%γp, #Hpool⟩
    imodintro
    iintro !> %_
    iexists γp; iexact Hpool
  · imodintro
    iintro !> %h
    iexfalso; ipureintro; exact hb h

/-- **`Grant`'s ghost step, a granted lease joining the lessor and the owner** (unit T3; Part B):
the closers' map gains the lease (with the lessor's map), the owner its element (half in
`leaseOwn`'s closers, half in the revokers, with the right to close its `revokec`) and (L2b) its
half of the lease's item set, empty (no item of the item map is on a lease not yet live); (Part
B) the lease's empty set registered, its `ID` read-only, the snapshot with it appended to the
history (`grant_hist`), and its lock made: one reader slot to the owner (`closerAt`), the others in
the lease's pool under `threadBound GF ≤ 2^30 - 1` (`isLeaseObj`); (the lease-read plan) its
`expiryMu`'s spare slots, from the lock `Grant` made, in the lease's other pool; (#90 keepAliveOnce LT A5) the
new snapshot's anchor `(|hs|, a, id :: D)` (`D` the last anchor's domain), with the apply thread's half of the anchors
(`ltOwn`) and the caller's certificate (`lessorLtMu_snoc_new`). -/
theorem closers_grant (γl : GName) (lp : Loc) (L : List w64) (M : GMap w64 Loc) (id : w64)
    (l : Loc) (c : GoChan) (I I0 : GMap LeaseItem w64) (sm : Loc) (t : w64) (E : CoPset)
    (hE : ↑lessorRdN ⊆ E) (hl : l ≠ null) (hM : M.lookup id = none)
    (hL : ∀ x : w64, x ∈ L ↔ (M.lookup x).isSome) (U : List w64) (r : w64)
    (hrt : sint.Z r ≤ sint.Z t) (w : Option LWin) (a : Nat) (ans : List LtAnc)
    (ha : ∀ x, ans.getLast? = some x → x.2.1 < a) :
    lessorRdInv (GF := GF) γl ∗ (lessorModeIs γl true ∨ ⌜id ∉ U⌝) ∗ leaseEver γl U ∗
        lessorAuth γl 1 lp L M ∗
        leaseClosers γl L I0 w ∗
        leaseRevokers γl L ∗
        (∃ (γr : LessorRdNames) (hs : List LSnap), lessorPinR γl γr ∗
          monoListAuthOwn γr.1 (1 : Qp).half.half hs ∗ ⌜∃ T, hs.getLast? = some (M, I, T)⌝ ∗
          lessorLtMu γl 1 hs) ∗
        ltOwn γl ans ∗ □ (∀ (x : LtAnc) (D : List w64), ⌜ans.getLast? = some x ∧ D = x.2.2⌝ -∗
          ltCertAt γl (a, id :: D)) ∗
        lsF go!"ttl" l ↦□ t ∗ ttlRec γl id (sint.Z t) ∗ lsF go!"revokec" l ↦□ c ∗ revokeCloser c (ltRevAnc γl id) ∗
        lsF go!"itemSet" l ↦ sm ∗
        sm ↦$ (∅ : GMap LeaseItem Unit) ∗
        lsF go!"mu" l ↦ (zero_val _root_.Perennial.sync.RWMutex) ∗ lsF go!"ID" l ↦ id ∗
        sync.isRWMutexGuard (lsF go!"expiryMu" l) (leaseExpiry l) ∗
        ([∗list] _x ∈ List.replicate (sync.rwmutex.actualMaxReaders.toNat - 1) (),
          sync.ownRWMutex (lsF go!"expiryMu" l) (leaseExpiry l)) ⊢
      |={E}=> lessorAuth γl 1 lp L (M.insert id l) ∗ leaseClosers γl (L ++ [id]) I0 w ∗
        leaseRevokers γl (L ++ [id]) ∗
        (∃ (γr : LessorRdNames) (hs : List LSnap), lessorPinR γl γr ∗
          monoListAuthOwn γr.1 (1 : Qp).half.half hs ∗
          ⌜∃ T, hs.getLast? = some (M.insert id l, I, T)⌝ ∗ lessorLtMu γl 1 hs) ∗
        isLeaseObj γl l ∗ lsF go!"ID" l ↦□ id ∗ leaseLiveFrom γl 0 id l ∗ leaseEver γl (U ++ [id]) ∗
        leaseReqIs γl id r ∗ ∃ (j : Nat) (x : LtAnc), ⌜ans.getLast? = some x⌝ ∗
          ltOwn γl (ans ++ [(j, a, id :: x.2.2)]) := by
  iintro ⟨#Hrd, Hfr, HUo, Ha, Hcls, Hrvk, ⟨%γrl, %hsl, #Hprl, Hl, %Hlastl, HLt⟩, HltO, #Hcw, #Httl, #HttlR, #Hrc,
    Hrcl, HiS, Hsm, Hmu0, HID, #HexG, HexRest⟩
  iunfold leaseClosers at Hcls
  icases Hcls with ⟨%lp', %γga, %γcl, %C, %im, #Hp, %HC, Him, HI, %HIL, %HIS, Hcs, %γr, %hs, %Sm,
    #Hpr, Ho, %Hlast, HSo, Hwo⟩
  obtain ⟨T, Hlast⟩ := Hlast
  obtain ⟨T', Hlastl⟩ := Hlastl
  ihave %Hr := lessorPinR_agree γl γr γrl $$ [$Hpr $Hprl]
  subst Hr
  ihave %Hh := monoListAuthOwn_agree γr.1 _ _ hs hsl $$ Ho Hl
  obtain ⟨-, rfl⟩ := Hh
  rw [Hlast] at Hlastl
  cases Hlastl
  iunfold leaseRevokers at Hrvk
  icases Hrvk with ⟨%lp'', %γga', %γcl', %C', #Hp', %HC', Hrs⟩
  ihave %Hpp := lessorPinG_agree γl lp' lp'' γga γga' γcl γcl' $$ [$Hp $Hp']
  obtain ⟨rfl, rfl, rfl⟩ := Hpp
  icases lessorAuth_pin γl 1 lp lp' L M γga γcl $$ [$Ha $Hp] with ⟨%Hlp, Hcl, Hback⟩
  subst Hlp
  have hnotL : id ∉ L := by
    intro h; have := (hL id).1 h; rw [hM] at this; cases this
  have hC' : C'.lookup id = none := by
    cases h : C'.lookup id with
    | none => rfl
    | some _ => exact absurd ((HC' id).2 (by rw [h]; rfl)) hnotL
  have hI : ∀ it : LeaseItem, I.lookup it ≠ some id := fun it h => hnotL (HIL it id h)
  -- the history: `l` registered, the snapshot with it appended
  ihave %Hfr : ⌜γr.2.2.1 = true ∨ id ∉ U⌝ $$ [Hfr]
  · icases Hfr with (#Hmode | %Hn)
    · ihave %Hm := lessorModeIs_pin γl true γr $$ [$Hmode $Hpr]
      ipureintro; exact Or.inl Hm
    · ipureintro; exact Or.inr Hn
  imod grant_hist γl γr hs Sm M I T id t l E hE Hlast hM hI U Hfr r hrt w
    $$ [$Hrd $Hpr $Ho $Hl $HSo $HID $Httl $HttlR $HUo $Hwo] with ⟨Hwo, Ho, Hl, HSo, He, #HID, HUo, #Hreq⟩
  -- (the lease-grant plan's D2) the new snapshot, with the lease, at the history's last index
  ihave #Hlb0 := monoListLbOwn_get γr.1 _ _ $$ Ho
  ihave #Hidx0 := monoListIdxOwn_get hs.length (M.insert id l, I, T.insert id t)
    (getElem?_snoc_len hs _) $$ Hlb0
  ihave #Hlive : leaseLiveFrom γl 0 id l $$ []
  · iunfold leaseLiveFrom
    iexists hs.length, (M.insert id l, I, T.insert id t)
    isplitr
    · ipureintro; exact ⟨Nat.zero_le _, by simp [GMap.lookup_insert_eq_iff]⟩
    iunfold lessorAt; iexists γr; iframe Hpr Hidx0
  -- the expiry lock's spare slots, in the lease's other pool
  imod leaseExpPool_init γl (sync.ownRWMutex (lsF go!"expiryMu" l) (leaseExpiry l)) E $$ [$Hrd $HexRest]
    with #Hpe
  -- the lease's lock, its slots: the owner's and the pool's
  icases ptsto_halves_split _ sm $$ HiS with ⟨HiS, HiS'⟩
  icases ownMap_halves_split sm (∅ : GMap LeaseItem Unit) $$ Hsm with ⟨Hsm, Hsm'⟩
  imod (sync.init_RWMutex (leaseItems γl l) (E := E) (lsF go!"mu" l)) $$ [HiS Hsm He] Hmu0
    with HmuRs
  · inext; iunfold leaseItems; iexists sm, ∅, γr; iframe; iframe #
  have hmax : sync.rwmutex.actualMaxReaders.toNat =
      (sync.rwmutex.actualMaxReaders.toNat - 1) + 1 := by
    rw [sync.rwmutex.actualMaxReaders_unseal]; decide
  rw [hmax, List.replicate_succ]
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ HmuRs with ⟨HmuR, HmuRest⟩
  icases sync.ownRWMutex_guard _ _ $$ HmuR with ⟨HmuR, #HmuG⟩
  imod slotsPool leasePoolN (sync.ownRWMutex (lsF go!"mu" l) (leaseItems γl l)) E $$ HmuRest
    with #Hpo
  ihave #Hlo : isLeaseObj γl l $$ []
  · iunfold isLeaseObj; iframe HmuG Hrd HexG Hpo Hpe; ipureintro; exact hl
  -- the closers' map
  imod ghost_map_insert id l hM $$ Hcl with ⟨Hcl, He2⟩
  icases (ghostMapElem_fractional (GF := GF) id γcl l).fractional (1 : Qp).half (1 : Qp).half |>.1
    $$ [He2] with ⟨He2, He2'⟩
  · rw [Qp.half_add_half]; iexact He2
  ihave Ha := Hback $$ %(M.insert id l) Hcl
  have hlast' : (hs ++ [(M.insert id l, I, T.insert id t)]).getLast? =
      some (M.insert id l, I, T.insert id t) := by simp
  -- (LT A5) the new snapshot's anchor: its domain is the last anchor's with `id`
  ihave ⟨HLt, HltO, %Hok⟩ := lessorLtMu_ltOwn_agree γl 1 hs ans $$ [$HLt $HltO]
  obtain ⟨x, hx⟩ : ∃ x, ans.getLast? = some x := by
    cases h : ans.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) Hok.1
    | some x => exact ⟨x, rfl⟩
  have hD := ltOk_last_dom Hok Hlast hx
  have hdom : ∀ k : w64, ((M.insert id l, I, T.insert id t).1.lookup k).isSome ↔ k ∈ id :: x.2.2 := by
    intro k
    show ((M.insert id l).lookup k).isSome ↔ _
    rw [List.mem_cons, ← hD k]
    by_cases hk : id = k
    · subst hk; simp [GMap.lookup_insert_eq_iff]
    · rw [GMap.lookup_insert_ne M l hk]
      constructor
      · intro h; exact Or.inr h
      · rintro (h | h)
        · exact absurd h.symm hk
        · exact h
  have hxD : ans.getLast? = some x ∧ x.2.2 = x.2.2 := ⟨hx, rfl⟩
  ihave #Hcert := Hcw $$ %x %(x.2.2) %hxD
  imod lessorLtMu_snoc_new γl E (σ := (M.insert id l, I, T.insert id t)) ha hdom $$ [$HLt $HltO $Hcert]
    with ⟨HLt, HltO⟩
  imodintro
  iframe Ha Hlo HID Hlive HUo Hreq
  isplitl [Him HI Hcs He2 HiS' Hsm' HmuR Ho HSo Hwo]
  · iunfold leaseClosers
    iexists lp, γga, γcl, (M.insert id l), im
    iframe Hp Him HI
    isplitr
    · ipureintro
      intro x
      rw [List.mem_append, List.mem_singleton, HC x]
      by_cases hx : id = x
      · subst hx; simp [GMap.lookup_insert_eq_iff, hM]
      · have : (M.insert id l).lookup x = M.lookup x := GMap.lookup_insert_ne M l hx
        rw [this]
        constructor
        · rintro (h | h)
          · exact h
          · exact absurd h.symm hx
        · intro h; exact Or.inl h
    isplitr
    · ipureintro
      intro it x h
      exact List.mem_append_left _ (HIL it x h)
    isplitr
    · ipureintro; exact HIS
    isplitl [Hcs He2 HiS' Hsm' HmuR]
    · iapply (BigSepM.bigSepM_insert (Φ := fun (i : w64) (x : Loc) =>
        closerAt (GF := GF) γl γcl I i x) hM).2
      iframe Hcs
      iunfold closerAt
      iframe He2 HmuR
      iunfold leaseItemsOwn
      iexists sm, ∅
      iframe HiS' Hsm'
      ipureintro
      intro it
      simp only [GMap.lookup_empty, reduceCtorEq, false_iff]
      exact hI it
    iexists γr, hs ++ [(M.insert id l, I, T.insert id t)], Sm.insert l ∅
    iframe Hpr Ho HSo Hwo
    ipureintro; exact ⟨_, hlast'⟩
  isplitl [Hrs He2' Hrcl]
  · iunfold leaseRevokers
    iexists lp, γga, γcl, (C'.insert id l)
    iframe Hp
    isplitr
    · ipureintro
      intro x
      rw [List.mem_append, List.mem_singleton, HC' x]
      by_cases hx : id = x
      · subst hx; simp [GMap.lookup_insert_eq_iff, hC']
      · have : (C'.insert id l).lookup x = C'.lookup x := GMap.lookup_insert_ne C' l hx
        rw [this]
        constructor
        · rintro (h | h)
          · exact h
          · exact absurd h.symm hx
        · intro h; exact Or.inl h
    iapply (BigSepM.bigSepM_insert (Φ := fun (i : w64) (x : Loc) =>
      iprop(ghostMapElem (GF := GF) γcl i (DFrac.own (1 : Qp).half) x ∗
        ∃ c : GoChan, lsF go!"revokec" x ↦□ c ∗ revokeCloser c (ltRevAnc γl i))) hC').2
    iframe Hrs He2'
    iexists c; iframe Hrc Hrcl
  isplitl [Hl HLt]
  · iexists γr, hs ++ [(M.insert id l, I, T.insert id t)]
    iframe Hpr Hl HLt
    ipureintro; exact ⟨_, hlast'⟩
  iexists hs.length, x
  iframe HltO
  ipureintro; exact hx

/-- **The owner's resource of one live lease, taken out** (unit T3, L2b): its closers' map's
element and its half of the item set, and back with the item map changed from `I` to any `I'`
that attaches the same items to every other lease. -/
theorem closers_items (γl γcl : GName) (C : GMap w64 Loc) (id : w64) (l : Loc)
    (I : GMap LeaseItem w64) (hC : C.lookup id = some l) :
    ([∗map] i ↦ x ∈ C, closerAt (GF := GF) γl γcl I i x) ⊢
      ghostMapElem γcl id (DFrac.own (1 : Qp).half) l ∗ leaseItemsOwn l I id ∗
      ∀ I' : GMap LeaseItem w64,
        ⌜∀ id' : w64, id' ≠ id → ∀ it : LeaseItem, I'.lookup it = some id' ↔ I.lookup it = some id'⌝ -∗
        ghostMapElem γcl id (DFrac.own (1 : Qp).half) l -∗ leaseItemsOwn l I' id -∗
        [∗map] i ↦ x ∈ C, closerAt γl γcl I' i x := by
  iintro H
  icases (BigSepM.bigSepM_delete (Φ := fun i x => closerAt (GF := GF) γl γcl I i x) hC).1 $$ H
    with ⟨Hc, Hrest⟩
  iunfold closerAt at Hc
  icases Hc with ⟨He, Hit, Hslot⟩
  iframe He Hit
  iintro %I' %Hoth He Hit
  iapply (BigSepM.bigSepM_delete (Φ := fun i x => closerAt (GF := GF) γl γcl I' i x) hC).2
  isplitl [He Hit Hslot]
  · iunfold closerAt; iframe
  iapply BigSepM.bigSepM_impl $$ Hrest
  iintro !> %k %v %hk Hc
  have hne : k ≠ id := fun h => (Iris.Std.LawfulPartialMap.get?_delete_some_iff.1 hk).1 h.symm
  iunfold closerAt at Hc
  iunfold closerAt
  icases Hc with ⟨He, Hit, Hslot⟩
  iframe He Hslot
  iunfold leaseItemsOwn at Hit
  iunfold leaseItemsOwn
  icases Hit with ⟨%sm, %S, Hsm, HS, %HSI⟩
  iexists sm, S
  iframe Hsm HS
  ipureintro
  intro it
  rw [HSI it, Hoth k hne it]

theorem insertAll_snoc {K V : Type} [DecidableEq K] (m : GMap K V) (xs : List K) (x : K) (v : V) :
    insertAll m (xs ++ [x]) v = (insertAll m xs v).insert x v := by
  unfold insertAll; rw [List.foldl_append]; rfl

theorem deleteAll_snoc {K V : Type} [DecidableEq K] (m : GMap K V) (xs : List K) (x : K) :
    deleteAll m (xs ++ [x]) = (deleteAll m xs).delete x := by
  unfold deleteAll; rw [List.foldl_append]; rfl

/-- `Attach`'s loop keeps the lease's item set the item map's. -/
theorem itemsFor_attach (I : GMap LeaseItem w64) (id : w64) (S : GMap LeaseItem Unit)
    (xs : List LeaseItem) (h : itemsFor I id S) :
    itemsFor (insertAll I xs id) id (insertAll S xs ()) := by
  intro it
  rw [insertAll_lookup, insertAll_lookup]
  by_cases hi : it ∈ xs <;> simp [hi, h it]

/-- `Attach`'s loop changes no other lease's items (no item of `xs` is on another lease). -/
theorem attach_other (I : GMap LeaseItem w64) (id id' : w64) (xs : List LeaseItem)
    (hxs : ∀ it ∈ xs, I.lookup it = none ∨ I.lookup it = some id) (hne : id' ≠ id)
    (it : LeaseItem) : (insertAll I xs id).lookup it = some id' ↔ I.lookup it = some id' := by
  rw [insertAll_lookup]
  by_cases hi : it ∈ xs
  · simp only [hi, ↓reduceIte, Option.some.injEq]
    constructor
    · intro h; exact absurd h.symm hne
    · intro h
      rcases hxs it hi with h' | h' <;> rw [h'] at h
      · cases h
      · cases h; exact absurd rfl hne
  · simp [hi]

/-- `Detach`'s loop keeps the lease's item set the item map's. -/
theorem itemsFor_detach (I : GMap LeaseItem w64) (id : w64) (S : GMap LeaseItem Unit)
    (xs : List LeaseItem) (h : itemsFor I id S) :
    itemsFor (deleteAll I xs) id (deleteAll S xs) := by
  intro it
  rw [deleteAll_lookup, deleteAll_lookup]
  by_cases hi : it ∈ xs <;> simp [hi, h it]

/-- `Detach`'s loop changes no other lease's items (every item of `xs` is on the lease). -/
theorem detach_other (I : GMap LeaseItem w64) (id id' : w64) (xs : List LeaseItem)
    (hxs : ∀ it ∈ xs, I.lookup it = some id) (hne : id' ≠ id)
    (it : LeaseItem) : (deleteAll I xs).lookup it = some id' ↔ I.lookup it = some id' := by
  rw [deleteAll_lookup]
  by_cases hi : it ∈ xs
  · simp only [hi, ↓reduceIte, reduceCtorEq, false_iff]
    rw [hxs it hi]; intro h; cases h; exact hne rfl
  · simp [hi]

/-- **The owner's whole resource of one live lease, taken out** (unit T3: `Revoke`), and back at
any item map attaching the same items to every other lease. -/
theorem closers_take (γl γcl : GName) (C : GMap w64 Loc) (id : w64) (l : Loc)
    (I : GMap LeaseItem w64) (hC : C.lookup id = some l) :
    ([∗map] i ↦ x ∈ C, closerAt (GF := GF) γl γcl I i x) ⊢
      closerAt γl γcl I id l ∗
      ∀ I' : GMap LeaseItem w64,
        ⌜∀ id' : w64, id' ≠ id → ∀ it : LeaseItem, I'.lookup it = some id' ↔ I.lookup it = some id'⌝ -∗
        closerAt γl γcl I' id l -∗ [∗map] i ↦ x ∈ C, closerAt γl γcl I' i x := by
  iintro H
  icases (BigSepM.bigSepM_delete (Φ := fun i x => closerAt (GF := GF) γl γcl I i x) hC).1 $$ H
    with ⟨Hc, Hrest⟩
  iframe Hc
  iintro %I' %Hoth Hc
  iapply (BigSepM.bigSepM_delete (Φ := fun i x => closerAt (GF := GF) γl γcl I' i x) hC).2
  iframe Hc
  iapply BigSepM.bigSepM_impl $$ Hrest
  iintro !> %k %v %hk Hc
  have hne : k ≠ id := fun h => (Iris.Std.LawfulPartialMap.get?_delete_some_iff.1 hk).1 h.symm
  iunfold closerAt at Hc
  iunfold closerAt
  icases Hc with ⟨He, Hit, Hslot⟩
  iframe He Hslot
  iunfold leaseItemsOwn at Hit
  iunfold leaseItemsOwn
  icases Hit with ⟨%sm, %S, Hsm, HS, %HSI⟩
  iexists sm, S
  iframe Hsm HS
  ipureintro
  intro it
  rw [HSI it, Hoth k hne it]

/-- Two whole points-to of one `int` field contradict. -/
theorem w64Field_excl (a : Loc) (v w : w64) :
    a ↦ v ∗ a ↦ w ⊢ (False : IProp GF) := by
  rw [typedPointsto_unseal]; unfold typedPointstoWrap
  iintro ⟨⟨H1, _⟩, ⟨H2, _⟩⟩
  -- an integer's points-to is its bytes: the first byte's points-tos clash
  simp only [typedPointstoDef_w64, natBytes, bytesPointsto]
  icases H1 with ⟨H1, _⟩
  icases H2 with ⟨H2, _⟩
  icombine H1 H2 gives % ⟨Hbad, _⟩
  exfalso
  have : (1 + 1 : Rat) ≤ 1 := Hbad
  grind

/-- Setting a position whose body is `emp` does not change a big separating conjunction. -/
theorem bigSepL_set_emp {A : Type} (C : Nat → A → IProp GF) (l : List A) (i : Nat) (v : A)
    (hi : i < l.length) (hC : ∀ y, C i y = iprop(emp)) :
    ([∗list] k ↦ y ∈ l.set i v, C k y) ⊣⊢ [∗list] k ↦ y ∈ l, C k y := by
  have hv : (l.set i v)[i]? = some v := by simp [hi]
  have hl : l[i]? = some l[i] := List.getElem?_eq_getElem hi
  constructor
  · refine (BigSepL.bigSepL_lookup_acc hv).1.trans ?_
    refine sep_elim_right.trans ((forall_elim l[i]).trans ?_)
    rw [hC, List.set_set, List.set_getElem_self hi]
    exact emp_wand.1
  · refine (BigSepL.bigSepL_lookup_acc hl).1.trans ?_
    refine sep_elim_right.trans ((forall_elim v).trans ?_)
    rw [hC]
    exact emp_wand.1

/-- The swapped list's elements: `b` at `i`, `a` at `j` (`a`, `b` the elements at `i`, `j`). -/
theorem listSwap_eq {A : Type} (xs : List A) (i j : Nat) (a b : A) (ha : xs[i]? = some a)
    (hb : xs[j]? = some b) : listSwap xs i j = (xs.set i b).set j a := by
  unfold listSwap; rw [ha, hb]

/-- (#90 pg76, S8c (B)) **A lease of the lessor's current map has its TTL record**, at the `ttl` field's value: the
last snapshot's `ttlTie`, under the readers' invariant's later (`Renew`'s nil arm, which strips it with its credit). -/
theorem lessor_ttlRec (γl : GName) (γr : LessorRdNames) (q : Qp) (hs : List LSnap) (M : GMap w64 Loc)
    (I : GMap LeaseItem w64) (id : w64) (l : Loc) (t : w64) (E : CoPset) (hE : ↑lessorRdN ⊆ E)
    (hlast : ∃ T, hs.getLast? = some (M, I, T)) (hM : M.lookup id = some l) :
    lessorRdInv (GF := GF) γl ∗ lessorPinR γl γr ∗ monoListAuthOwn γr.1 q hs ∗ lsF go!"ttl" l ↦□ t ⊢
      |={E}=> monoListAuthOwn γr.1 q hs ∗ ▷ ttlRec γl id (sint.Z t) := by
  unfold lessorRdInv
  iintro ⟨⟨%γr1, #Hp1, #Hinv, -⟩, #Hp, Ho, #Httl⟩
  ihave %H1 := lessorPinR_agree γl γr γr1 $$ [$Hp $Hp1]
  subst H1
  obtain ⟨T, hT⟩ := hlast
  iinv Hinv with Hb Hclose
  iunfold lessorRdBody at Hb
  icases Hb with ⟨%hs0, %Sm0, >Hh, >HS, >%Hok, >%Hmono, >HU, #Htie, #>Hids, >HW, >HQ⟩
  ihave %Hh := monoListAuthOwn_agree γr.1 _ _ hs hs0 $$ Ho Hh
  obtain ⟨-, rfl⟩ := Hh
  ihave #Hτ := ties_last γl hT $$ Htie
  ihave #Hrec : iprop(▷ ttlRec (GF := GF) γl id (sint.Z t)) $$ []
  · inext
    iunfold ttlTie at Hτ
    icases Hτ with ⟨-, #Hm⟩
    ihave ⟨%t', %Ht', #Ht2, #Hr⟩ := BigSepM.bigSepM_lookup (Φ := fun i x => (iprop(∃ t' : w64,
      ⌜T.lookup i = some t'⌝ ∗ lsF go!"ttl" x ↦□ t' ∗ ttlRec γl i (sint.Z t')) : IProp GF))
      (show Iris.Std.PartialMap.get? M id = some l from hM) $$ Hm
    icombine Httl Ht2 gives %Heq
    subst Heq
    iexact Hr
  imod Hclose $$ [Hh HS HU HQ HW] with -
  · inext; iunfold lessorRdBody; iexists hs, Sm0; iframe Hh HS HU Htie Hids HQ HW
    isplitr
    · ipureintro; exact Hok
    ipureintro; exact Hmono
  imodintro
  iframe Ho Hrec

/-- (#90 pg91, ledger pg90 U1) **Every lease of the lessor's current map has its TTL record** (`lessor_ttlRec` for all
of them at once, persistent): what `Promote`'s appends give their entries (`xhistOk`'s `ttlRec`). -/
theorem lessor_ttlRecs (γl : GName) (γr : LessorRdNames) (q : Qp) (hs : List LSnap) (M : GMap w64 Loc)
    (I : GMap LeaseItem w64) (E : CoPset) (hE : ↑lessorRdN ⊆ E)
    (hlast : ∃ T, hs.getLast? = some (M, I, T)) :
    lessorRdInv (GF := GF) γl ∗ lessorPinR γl γr ∗ monoListAuthOwn γr.1 q hs ⊢
      |={E}=> monoListAuthOwn γr.1 q hs ∗
        □ (∀ id : w64, ∀ l : Loc, ∀ t : w64, ⌜M.lookup id = some l⌝ -∗ lsF go!"ttl" l ↦□ t -∗
          ▷ ttlRec γl id (sint.Z t)) := by
  unfold lessorRdInv
  iintro ⟨⟨%γr1, #Hp1, #Hinv, -⟩, #Hp, Ho⟩
  ihave %H1 := lessorPinR_agree γl γr γr1 $$ [$Hp $Hp1]
  subst H1
  obtain ⟨T, hT⟩ := hlast
  iinv Hinv with Hb Hclose
  iunfold lessorRdBody at Hb
  icases Hb with ⟨%hs0, %Sm0, >Hh, >HS, >%Hok, >%Hmono, >HU, #Htie, #>Hids, >HW, >HQ⟩
  ihave %Hh := monoListAuthOwn_agree γr.1 _ _ hs hs0 $$ Ho Hh
  obtain ⟨-, rfl⟩ := Hh
  ihave #Hτ := ties_last γl hT $$ Htie
  imod Hclose $$ [Hh HS HU HQ HW] with -
  · inext; iunfold lessorRdBody; iexists hs, Sm0; iframe Hh HS HU Htie Hids HQ HW
    isplitr
    · ipureintro; exact Hok
    ipureintro; exact Hmono
  imodintro
  iframe Ho
  imodintro
  iintro %id %l %t %hM #Httl
  inext
  iunfold ttlTie at Hτ
  icases Hτ with ⟨-, #Hm⟩
  ihave ⟨%t', %Ht', #Ht2, #Hr⟩ := BigSepM.bigSepM_lookup (Φ := fun i x => (iprop(∃ t' : w64,
    ⌜T.lookup i = some t'⌝ ∗ lsF go!"ttl" x ↦□ t' ∗ ttlRec γl i (sint.Z t')) : IProp GF))
    (show Iris.Std.PartialMap.get? M id = some l from hM) $$ Hm
  icombine Httl Ht2 gives %Heq
  subst Heq
  iexact Hr

end lemmas

section closeLemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The lessor's current `demotec`** `dc` (not nil) **is a close-once channel** (prove-ps2-renew,
2026-11-21; `Renew`, under the read lock): with the lock's share of `demotec`'s ghost variable `γd`,
which agrees with the outer invariant's half, its persistent `onceRecv`, out of `demoteOuter`. -/
theorem demote_recv (γd : GName) (q : Qp) (dc : GoChan) (hdc : dc ≠ chan.nil) :
    £ 1 ∗ ghostVar (GF := GF) γd q dc ∗ inv demoteOuterN (demoteOuter γd) ⊢
      |={⊤}=> ghostVar γd q dc ∗ ∃ γt : GName, onceRecv dc γt := by
  iintro ⟨Hlc, Hv, #Hout⟩
  iinv Hout with Ho Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑demoteOuterN) $$ Hlc Ho with Ho
  iunfold demoteOuter at Ho
  icases Ho with ⟨%dc', Hv', Hor⟩
  ihave %Heq := ghostVar_agree _ _ _ _ _ $$ Hv Hv'
  subst Heq
  icases Hor with (%Hnil | ⟨%γt, #Hrecv, Htok⟩)
  · exact absurd Hnil hdc
  imod Hclose $$ [Hv' Htok] with -
  · inext; iunfold demoteOuter; iexists _; iframe Hv'; iright; iexists γt; iframe Hrecv Htok
  imodintro
  iframe Hv
  iexists γt; iexact Hrecv

/-- **`close(c)` of a close-once channel** with its token (prove-ps2-renew, 2026-11-21): the
channel's invariant, open, takes the token at the close; closed, it holds the token already, which
refutes the second close. (#90 keepAliveOnce R (2)) The invariant takes the payload `□ P` too. -/
theorem wp_once_closeP {ty : go.GoType} {dir : go.ChanDir}
    [ty ↓u go.ChannelType dir (go.StructType [])] (c : GoChan) (γt : GName) (P : IProp GF) :
    {{ onceRecv (GF := GF) c γt P ∗ token γt ∗ □ P }} (App (Val #(functions go.close [ty])) (Val #c))
    {{ RET #(); True }} := by
  iintro %Φ ⟨#Hr, Htok, #HP⟩ HΦ
  iunfold onceRecv at Hr
  icases Hr with ⟨%γc, #Hch, #Hci⟩
  iapply chan.wp_close (ct := ty) (V := Unit) c γc $$ Hch
  iintro _
  unfold closeAu
  iapply ncfupd_of_fupd
  iinv Hci with Hi Hclose2
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iunfold onceChanInv at Hi
  icases Hi with ⟨%st, Hc, Hs⟩
  iexists st
  iframe Hc
  rcases st with _ | _ | _ | _ | _ | _ | (_ | ⟨_, _⟩)
  all_goals dsimp only
  case Idle =>
    iintro Hc
    imod Hmask with -
    imod Hclose2 $$ [Hc Htok] with -
    · inext; iunfold onceChanInv; iexists .Closed []; dsimp only; iframe Hc Htok HP
    imodintro
    iapply HΦ
    itrivial
  case Closed.nil =>
    icases Hs with ⟨Hs, -⟩
    iapply (token_exclusive γt) $$ Htok Hs
  all_goals first | itrivial | (iexfalso; iexact Hs)

/-- `wp_once_closeP` at the payload `True` (`demotec`'s, `stopC`'s and the server's claim channels). -/
theorem wp_once_close {ty : go.GoType} {dir : go.ChanDir}
    [ty ↓u go.ChannelType dir (go.StructType [])] (c : GoChan) (γt : GName) :
    {{ onceRecv (GF := GF) c γt ∗ token γt }} (App (Val #(functions go.close [ty])) (Val #c))
    {{ RET #(); True }} := by
  iintro %Φ ⟨#Hr, Htok⟩ HΦ
  iapply (wp_once_closeP (ty := ty) c γt iprop(True)) $$ [$Hr $Htok]
  · imodintro; itrivial
  iexact HΦ

/-- **`close(c)` by the closer of a lease's `revokec`** (unit T3: `Revoke`'s deferred close): a
close-once channel and its token (`wp_once_closeP`), at its payload. -/
theorem wp_revokec_close {ty : go.GoType} {dir : go.ChanDir}
    [ty ↓u go.ChannelType dir (go.StructType [])] (c : GoChan) (P : IProp GF) :
    {{ revokeCloser (GF := GF) c P ∗ □ P }} (App (Val #(functions go.close [ty])) (Val #c))
    {{ RET #(); True }} := by
  iintro %Φ ⟨Hcl, #HP⟩ HΦ
  iunfold revokeCloser at Hcl
  icases Hcl with ⟨%γt, #Hr, Htok⟩
  iapply (wp_once_closeP (ty := ty) c γt P) $$ [$Hr $Htok $HP]
  iexact HΦ

/-- **A receive on a close-once channel** (prove-ps2-renew, 2026-11-21; a `select` case's
`recvAu`): it completes only once the channel is closed (nothing is ever sent), with `ok = false`.
The channel's state is stepped inside its invariant (an idle channel to a waiting receiver, which
waits until it is closed). (#90 keepAliveOnce R (2)) The receiver gets the closer's payload `□ P`. -/
theorem once_recvAuP (γc : ChanNames) (γt : GName) (P : IProp GF) (Φ : Unit → Bool → IProp GF) :
    inv onceChanN (onceChanInv (GF := GF) γc γt P) ⊢ (∀ v : Unit, □ P -∗ Φ v false) -∗ recvAu γc Unit Φ := by
  iintro #Hci HΦ
  unfold recvAu
  iapply ncfupd_of_fupd
  iinv Hci with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iunfold onceChanInv at Hi
  icases Hi with ⟨%st, Hc, Hs⟩
  iexists st
  iframe Hc
  rcases st with (_ | ⟨_, _⟩) | _ | _ | _ | _ | _ | (_ | ⟨_, _⟩)
  all_goals dsimp only
  case Idle =>
    iintro Hc
    imod Hmask with -
    imod Hclose $$ [Hc] with -
    · inext; iunfold onceChanInv; iexists .RcvPending; dsimp only; iframe
    imodintro
    unfold recvNestedAu
    iapply ncfupd_of_fupd
    iinv Hci with Hi Hclose
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iunfold onceChanInv at Hi
    icases Hi with ⟨%st, Hc, Hs⟩
    iexists st
    iframe Hc
    rcases st with (_ | ⟨_, _⟩) | _ | _ | _ | _ | _ | (_ | ⟨_, _⟩)
    all_goals dsimp only
    case Closed.nil =>
      iintro Hc
      icases Hs with ⟨Hs, #HP⟩
      imod Hmask with -
      imod Hclose $$ [Hc Hs] with -
      · inext; iunfold onceChanInv; iexists .Closed []; dsimp only; iframe Hc Hs HP
      imodintro
      iapply HΦ $$ HP
    all_goals first | itrivial | (iexfalso; iexact Hs)
  case Closed.nil =>
    iintro Hc
    icases Hs with ⟨Hs, #HP⟩
    imod Hmask with -
    imod Hclose $$ [Hc Hs] with -
    · inext; iunfold onceChanInv; iexists .Closed []; dsimp only; iframe Hc Hs HP
    imodintro
    iapply HΦ $$ HP
  all_goals first | itrivial | (iexfalso; iexact Hs)

/-- `once_recvAuP` at the payload `True` (`demotec`, `stopC`, the server's claim channels). -/
theorem once_recvAu (γc : ChanNames) (γt : GName) (Φ : Unit → Bool → IProp GF) :
    inv onceChanN (onceChanInv (GF := GF) γc γt) ⊢ (∀ v : Unit, Φ v false) -∗ recvAu γc Unit Φ := by
  iintro #Hci HΦ
  iapply (once_recvAuP γc γt iprop(True) Φ) $$ Hci
  iintro %v -
  iapply HΦ

end closeLemmas

end lease
end EtcdGrove
end Perennial
