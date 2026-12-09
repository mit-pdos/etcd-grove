/-
**Appending to a lease's expiry history** (lease timing stage B, #90, milestone 2e; `notes/lease-stage-b.md`
§1.2, §5). Lean-first (no Rocq counterpart). Under the write lock (`le.mu`'s whole time share,
`lessorTimeMu … 1`) and the time invariant (`lessorTimeInv`, through `lessorRdInv`):

- `lessorTime_hist`: the lease `id` has a history (made empty if it had none), `xhistLb γl id []`;
- `xhist_new_core`, `xhist_append_core`: the time invariant's side of a new history and of an append (what the
  invariant keeps of every entry, its epoch's growth and floor, no seal of its segment: refuted by the caller, or,
  for `Renew`, by the seal freeze it holds, `fzOk`, which the append lifts), for `lessorTimeMuT`'s writers
  (`LessorTimeTie.lean`). (`lessorTime_append`, over `lessorTimeMu`, unused, went with the freeze, 2026-12-08.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LessorMuFrac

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

/-- (#90 r23) `le.mu`'s primacy elements' share at a larger bound. -/
theorem epochEeMu_weaken (γt : LessorTimeNames) (q : Qp) {b b' : Nat} (hb : b ≤ b') :
    epochEeMu (GF := GF) γt q b ⊢ epochEeMu γt q b' := by
  unfold epochEeMu
  iintro ⟨%Ee, Ha, %HEe⟩
  iexists Ee; iframe Ha; ipureintro
  intro k u hk; exact Nat.lt_of_lt_of_le (HEe k u hk) hb

/-- The time names a reader-side pin gives are the lessor's time names. -/
theorem lessorPinR_T (γl : GName) (γr : LessorRdNames) (γt : LessorTimeNames) :
    lessorPinR (GF := GF) γl γr ∗ lessorPinT γl γt ⊢ ⌜lrnTime γr = γt⌝ := by
  unfold lessorPinT
  iintro ⟨#H1, ⟨%γr', #H2, %E⟩⟩
  ihave %E2 := lessorPinR_agree γl γr γr' $$ [$H1 $H2]
  ipureintro; subst E2; exact E

/-- The empty history's facts. -/
theorem xhistOk_nil (γl : GName) (id : w64) (Es : GMap Nat (Rat × Int × Int)) :
    ⊢ xhistOk (GF := GF) γl id [] Es := by
  unfold xhistOk
  isplitr
  · ipureintro
    refine ⟨fun ε _ _ => by simp [segIn, entriesIn, lastSeg_nil], fun ε τs ms D _ hp => ?_,
      fun ε x hx => by simp [firstInEpoch, entriesIn] at hx⟩
    obtain ⟨y, hy, -⟩ := hp
    simp [segFirst, segIn, entriesIn, lastSeg_nil] at hy
  isplitl
  · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
  · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial

/-- (#90 r29) **A start's values are a reading's** (persistent): what `Promote`'s first reading gives the start it
records (`epochStart`'s anchor, without the element). -/
def startAnch (S : Rat × Int × Int) : IProp GF :=
  iprop(∃ a : w64 × Nat, xAnchor a ∗ ⌜(a.2 : Rat) = S.1 ∧ sint.Z a.1 = S.2.1⌝)

instance startAnch_persistent (S : Rat × Int × Int) : Persistent (startAnch (GF := GF) S) := by
  unfold startAnch; infer_instance

/-- (#90 r29) An entry's `xStartA` at a start recorded: an entry of another epoch, or not a `.promote`, keeps it; a
`.promote` entry of the epoch takes the start's reading. -/
theorem xStartA_insert (Es : GMap Nat (Rat × Int × Int)) (ε : Nat) (S : Rat × Int × Int) (x : XEntry) :
    (⌜x.ep ≠ ε ∨ x.kind ≠ .promote⌝ ∨ startAnch S) ∗ xStartA Es x ⊢ xStartA (GF := GF) (Es.insert ε S) x := by
  unfold xStartA startAnch
  iintro ⟨#Hc, #Hx⟩
  by_cases hε : x.ep = ε
  · by_cases hk : x.kind = .promote
    · icases Hc with (%hc | ⟨%a, #Ha, %ha⟩)
      · exfalso; rcases hc with hc | hc <;> contradiction
      · iright
        iexists S.1, S.2.1, S.2.2, a
        iframe Ha
        ipureintro
        refine ⟨?_, ha⟩
        rw [hε]; simp [GMap.lookup_insert]
    · ileft; ipureintro; exact Or.inl hk
  · have hl : (Es.insert ε S).lookup x.ep = Es.lookup x.ep := GMap.lookup_insert_ne _ _ (fun h => hε h.symm)
    rw [hl]
    iexact Hx

/-- (#90 r29) `xStartA_insert` over a history. -/
theorem xStartAs_insert (Es : GMap Nat (Rat × Int × Int)) (ε : Nat) (S : Rat × Int × Int) (h : List XEntry) :
    (⌜∀ x ∈ h, x.ep ≠ ε ∨ x.kind ≠ .promote⌝ ∨ startAnch S) ∗ ([∗list] x ∈ h, xStartA Es x) ⊢
      [∗list] x ∈ h, xStartA (GF := GF) (Es.insert ε S) x := by
  iintro ⟨#Hc, Hl⟩
  iapply (BigSepL.bigSepL_impl (PROP := IProp GF)) $$ Hl
  imodintro
  iintro %k %x %hk Hx
  iapply xStartA_insert Es ε S x
  iframe Hx
  icases Hc with (%hc | #Hc)
  · ileft; ipureintro; exact hc x (List.mem_of_getElem? hk)
  · iright; iexact Hc

/-- (#90 r22) An append keeps (mono) at the started epochs when the new entry is a grant, or at least its epoch's
last one, or of an epoch with no recorded start. -/
theorem epochMonoS_snoc (Es : GMap Nat (Rat × Int × Int)) (h : List XEntry) (x : XEntry) (hm : epochMonoS Es h)
    (hx : ∀ S, Es.lookup x.ep = some S → x.kind ≠ .grant → ∀ y, lastInEpoch h x.ep = some y → y.E ≤ x.E) :
    epochMonoS Es (h ++ [x]) := by
  intro ε S hS
  by_cases hne : x.ep = ε
  · subst hne
    have hseg : segIn (h ++ [x]) x.ep = if x.kind = .grant then [x] else segIn h x.ep ++ [x] := by
      simp only [segIn]; rw [entriesIn_snoc_eq, lastSeg_snoc]
    rw [hseg]
    split
    · exact List.pairwise_singleton _ _
    · rename_i hk
      rw [List.pairwise_append]
      refine ⟨hm x.ep S hS, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      rw [hb]
      cases hl : (segIn h x.ep).getLast? with
      | none =>
        have : segIn h x.ep = [] := List.getLast?_eq_none_iff.mp hl
        rw [this] at ha; cases ha
      | some y =>
        have hyx : y.E ≤ x.E := hx S hS hk y (by rw [← segIn_getLast]; exact hl)
        have hay : a.E ≤ y.E := pw_le_last (hm x.ep S hS) ha hl
        grind
  · rw [segIn_snoc_ne h x ε hne]; exact hm ε S hS

/-- (#90 r22) **A start recorded** keeps (mono) at the started epochs when the epoch's current segment grows. -/
theorem epochMonoS_insert (Es : GMap Nat (Rat × Int × Int)) (h : List XEntry) (ε : Nat) (S : Rat × Int × Int)
    (hm : epochMonoS Es h) (hs : (segIn h ε).Pairwise (fun x y => x.E ≤ y.E)) : epochMonoS (Es.insert ε S) h := by
  intro ε' S' hS'
  by_cases hε : ε = ε'
  · subst hε; exact hs
  · rw [GMap.lookup_insert_ne _ _ hε] at hS'; exact hm ε' S' hS'

/-- (#90 r22) A history with no entry of `ε` has an empty segment of `ε`. -/
theorem segIn_below {h : List XEntry} {ε : Nat} (hb : epochBelow ε h) : segIn h ε = [] := by
  have he : entriesIn h ε = [] :=
    List.filter_eq_nil_iff.2 (fun y hy => by simpa using (Nat.ne_of_lt (hb y hy)))
  simp only [segIn, he, lastSeg_nil]

/-- (#90 r26) The time invariant's seal conjunct survives a start recorded (`Es` only grows). -/
theorem sealStart_insert {Sl : GMap (w64 × Nat × Nat) XEntry} {H : GMap w64 GName} {Es : GMap Nat (Rat × Int × Int)}
    {ε : Nat} {S : Rat × Int × Int}
    (h : ∀ (k : w64 × Nat × Nat) (x : XEntry), Sl.lookup k = some x →
      (H.lookup k.1).isSome ∧ (x.kind = .promote → (Es.lookup k.2.1).isSome)) :
    ∀ (k : w64 × Nat × Nat) (x : XEntry), Sl.lookup k = some x →
      (H.lookup k.1).isSome ∧ (x.kind = .promote → ((Es.insert ε S).lookup k.2.1).isSome) := by
  intro k x hk
  refine ⟨(h k x hk).1, fun hp => ?_⟩
  by_cases hε : ε = k.2.1
  · rw [← hε]; simp [GMap.lookup_insert]
  · rw [GMap.lookup_insert_ne _ _ hε]; exact (h k x hk).2 hp

/-- **A new, empty history for the lease `id`** (the core of `lessorTime_hist` and `lessorTimeMuT_hist`): from the
half `H` of the histories' names' authority (`id` not in it), under the time invariant; the invariant and the
caller each get half of the new history's authority. -/
theorem xhist_new_core (γl : GName) (γt : LessorTimeNames) (H : GMap w64 GName) (id : w64) (E : CoPset)
    (hE : ↑lessorTimeN ⊆ E) (hid : H.lookup id = none) :
    lessorRdInv (GF := GF) γl ∗ lessorPinT γl γt ∗ ghostMapAuth γt.xh (1 : Qp).half H ⊢
      |={E}=> ∃ γh : GName, ghostMapAuth γt.xh (1 : Qp).half (H.insert id γh) ∗ id ↪[γt.xh]□ γh ∗
        monoListAuthOwn γh (1 : Qp).half ([] : List XEntry) ∗ monoListLbOwn γh ([] : List XEntry) := by
  unfold lessorRdInv
  iintro ⟨⟨%γr, #HpR, -, -, #Hti⟩, #Hp, Hxh⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H', %Sl, %Ee, %Es, %f, >Hxh', >Hsl, >Hee, >Hes, >Hfz', Hbs, >%HSlH, Hsls⟩
  icases ghostMapAuth_agree_k (lrnTime γr).xh (1 : Qp).half (1 : Qp).half H H' $$ [$Hxh $Hxh'] with
    ⟨%EH, Hxh, Hxh'⟩
  subst EH
  have hgf := (ghostMapAuth_fractional (GF := GF) (lrnTime γr).xh H).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hgf
  ihave Hfull := hgf.2 $$ [$Hxh $Hxh']
  imod (mono_list_own_alloc (GF := GF) ([] : List XEntry)) with ⟨%γh, Ha, #Hlb⟩
  icases ((monoListAuthOwn_fractional (GF := GF) γh ([] : List XEntry)).fractional (1 : Qp).half
      (1 : Qp).half).1 $$ [Ha] with ⟨Ha1, Ha2⟩
  · rw [Qp.half_add_half]; iexact Ha
  imod (ghost_map_insert_persist (GF := GF) (γ := (lrnTime γr).xh) id γh hid) $$ Hfull with ⟨Hfull, #He⟩
  icases ((ghostMapAuth_fractional (GF := GF) (lrnTime γr).xh (H.insert id γh)).fractional (1 : Qp).half
      (1 : Qp).half).1 $$ [Hfull] with ⟨Hxh, Hxh'⟩
  · rw [Qp.half_add_half]; iexact Hfull
  ihave Hok0 := xhistOk_nil (GF := GF) γl id Es
  imod Hclose $$ [Hxh' Hsl Hee Hes Hfz' Hbs Hsls Ha1 Hok0] with -
  · inext
    iunfold lessorTimeInv
    iexists H.insert id γh, Sl, Ee, Es, f
    iframe Hxh' Hsl Hee Hes Hfz' Hsls
    isplitl [Hbs Ha1 Hok0]
    · iapply (BigSepM.bigSepM_insert (Φ := fun i γ => iprop(∃ h : List XEntry,
        monoListAuthOwn (GF := GF) γ (1 : Qp).half h ∗ xhistOk γl i h Es ∗
        ⌜sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧ fzOk f i h (fun ε n => Sl.lookup (i, ε, n))⌝)) hid).2
      iframe Hbs
      iexists []
      iframe Ha1 Hok0
      ipureintro
      refine ⟨?_, fun _ y hy => by simp at hy⟩
      apply sealOk_nil
      intro ε' n
      cases hx : Sl.lookup (id, ε', n) with
      | none => rfl
      | some x => have := (HSlH (id, ε', n) x hx).1; rw [hid] at this; cases this
    ipureintro
    intro k x hk
    refine ⟨?_, (HSlH k x hk).2⟩
    by_cases hki : id = k.1
    · subst hki; simp [GMap.lookup_insert]
    · rw [GMap.lookup_insert_ne _ _ hki]; exact (HSlH k x hk).1
  imodintro
  iexists γh
  iframe Hxh He Ha2 Hlb

/-- **The lease `id` has a history** (made empty if it had none: the names' map gains it, the time invariant and
`le.mu` each hold half of its authority). -/
theorem lessorTime_hist (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (E : CoPset)
    (hE : ↑lessorTimeN ⊆ E) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMu γl M dc 1 ⊢
      |={E}=> lessorTimeMu γl M dc 1 ∗ xhistLb γl id [] := by
  unfold lessorTimeMu
  iintro ⟨#Hri, ⟨%γt, %ε, %X, %H, #Hp, Hep, HX, %HXM, Hxh, Hhs, Hes⟩⟩
  cases hid : H.lookup id with
  | some γh =>
    icases (BigSepM.bigSepM_lookup_acc
      (Φ := fun i x => xhistMu (GF := GF) γt.xh (epochBelow (ε + 1)) i x 1) hid).1 $$ Hhs
      with ⟨Hb, Hacc⟩
    iunfold xhistMu at Hb
    icases Hb with ⟨#He, %h, Ha, %Hφ⟩
    imod (monoListLbOwn_nil (GF := GF) (A := XEntry) γh) with #Hlb
    ihave Hhs := Hacc $$ [Ha]
    · iunfold xhistMu; iframe He; iexists h
      isplitl [Ha]
      · iexact Ha
      ipureintro; exact Hφ
    imodintro
    isplitl [Hep HX Hxh Hhs Hes]
    · iexists γt, ε, X, H; iframe Hp Hep HX Hxh Hhs Hes; ipureintro; exact HXM
    iunfold xhistLb
    iexists γt, γh; iframe Hp He Hlb
  | none =>
    imod (xhist_new_core γl γt H id E hE hid) $$ [$Hri $Hp $Hxh] with ⟨%γh, Hxh, #He, Ha2, #Hlb⟩
    imodintro
    isplitl [Hep HX Hxh Hhs Ha2 Hes]
    · iexists γt, ε, X, H.insert id γh
      iframe Hp Hep HX Hxh Hes
      isplitr
      · ipureintro; exact HXM
      iapply (BigSepM.bigSepM_insert
        (Φ := fun i x => xhistMu (GF := GF) γt.xh (epochBelow (ε + 1)) i x 1) hid).2
      iframe Hhs
      iunfold xhistMu
      iframe He
      iexists []
      isplitl [Ha2]
      · iexact Ha2
      ipureintro; intro x hx; cases hx
    iunfold xhistLb
    iexists γt, γh; iframe Hp He Hlb

/-- The time invariant's per-history clauses, their pure part weakened (`P` to `Q`). -/
theorem xhistInvs_mono (γl : GName) (Es : GMap Nat (Rat × Int × Int)) (H : GMap w64 GName)
    (P Q : w64 → List XEntry → Prop) (hPQ : ∀ i l, P i l → Q i l) :
    ([∗map] i ↦ γ ∈ H, ∃ h : List XEntry, monoListAuthOwn (GF := GF) γ (1 : Qp).half h ∗ xhistOk γl i h Es ∗
        ⌜P i h⌝) ⊢
      [∗map] i ↦ γ ∈ H, ∃ h : List XEntry, monoListAuthOwn γ (1 : Qp).half h ∗ xhistOk γl i h Es ∗ ⌜Q i h⌝ :=
  BigSepM.bigSepM_mono_of_forall (fun {k _} => by
    iintro ⟨%h, Ha, Hok, %Hp⟩
    iexists h
    iframe Ha Hok
    ipureintro
    exact hPQ k h Hp)

/-- `xhistInvs_mono` on the clauses but `id`'s. -/
theorem xhistInvs_mono_del (γl : GName) (Es : GMap Nat (Rat × Int × Int)) (H : GMap w64 GName) (id : w64)
    (P Q : w64 → List XEntry → Prop) (hPQ : ∀ i l, id ≠ i → P i l → Q i l) :
    ([∗map] i ↦ γ ∈ H.delete id, ∃ h : List XEntry, monoListAuthOwn (GF := GF) γ (1 : Qp).half h ∗
        xhistOk γl i h Es ∗ ⌜P i h⌝) ⊢
      [∗map] i ↦ γ ∈ H.delete id, ∃ h : List XEntry, monoListAuthOwn γ (1 : Qp).half h ∗ xhistOk γl i h Es ∗
        ⌜Q i h⌝ :=
  BigSepM.bigSepM_mono (fun {k x} hk => by
    have hne : id ≠ k := by
      intro e; subst e
      have hk' : (H.delete id).lookup id = some x := hk
      simp at hk'
    iintro ⟨%h, Ha, Hok, %Hp⟩
    iexists h
    iframe Ha Hok
    ipureintro
    exact hPQ k h hne Hp)

theorem xhistMu_mono (γx : GName) (φ ψ : List XEntry → Prop) (id : w64) (γh : GName) (q : Qp)
    (h : ∀ l, φ l → ψ l) : xhistMu (GF := GF) γx φ id γh q ⊢ xhistMu γx ψ id γh q := by
  unfold xhistMu
  iintro ⟨#He, %l, Ha, %Hφ⟩
  iframe He; iexists l; iframe Ha; ipureintro; exact h l Hφ

theorem xhists_mono (γx : GName) (H : GMap w64 GName) (Φ Ψ : w64 → List XEntry → Prop) (q : Qp)
    (h : ∀ id l, Φ id l → Ψ id l) :
    ([∗map] id ↦ γh ∈ H, xhistMu (GF := GF) γx (Φ id) id γh q) ⊢
      [∗map] id ↦ γh ∈ H, xhistMu γx (Ψ id) id γh q :=
  BigSepM.bigSepM_mono_of_forall (fun {k x} => xhistMu_mono γx (Φ k) (Ψ k) k x q (h k))

/-- `xhists_mono` on the histories but `id`'s. -/
theorem xhists_mono_del (γx : GName) (H : GMap w64 GName) (id : w64) (Φ Ψ : w64 → List XEntry → Prop) (q : Qp)
    (h : ∀ k l, id ≠ k → Φ k l → Ψ k l) :
    ([∗map] k ↦ γh ∈ H.delete id, xhistMu (GF := GF) γx (Φ k) k γh q) ⊢
      [∗map] k ↦ γh ∈ H.delete id, xhistMu γx (Ψ k) k γh q :=
  BigSepM.bigSepM_mono (fun {k x} hk => by
    have hne : id ≠ k := by
      intro e; subst e
      have hk' : (H.delete id).lookup id = some x := hk
      simp at hk'
    exact xhistMu_mono γx (Φ k) (Ψ k) k x q (fun l => h k l hne))

/-- (Lease stage B step 4, #90 r7 (P1); `notes/lease-stage-b.md` §2.2) **The epoch `ε`'s start, if the caller has
it** (persistent): `none` says nothing, `some (τs, ms, D)` is `epochStart γl ε τs ms D`. What an append reads the
epoch's floor at (`xhist_append_core`): a writer with no start (`Grant`, `Renew`) proves the floor at every start; a
segment's first `.promote` entry (`Promote`) only at its epoch's own. -/
def epochStartO (γl : GName) (ε : Nat) : Option (Rat × Int × Int) → IProp GF
  | none => iprop(True)
  | some S => epochStart γl ε S.1 S.2.1 S.2.2

instance epochStartO_persistent (γl : GName) (ε : Nat) (oS : Option (Rat × Int × Int)) :
    Persistent (epochStartO (GF := GF) γl ε oS) := by
  cases oS <;> unfold epochStartO <;> infer_instance

/-- The caller's start of `ε`, if any, is the time invariant's (`Es`). -/
theorem epochStartO_agree (γl : GName) (γt : LessorTimeNames) (ε : Nat) (oS : Option (Rat × Int × Int))
    (Es : GMap Nat (Rat × Int × Int)) :
    lessorPinT (GF := GF) γl γt ∗ ghostMapAuth γt.es (1 : Qp).half Es ∗ epochStartO γl ε oS ⊢
      ghostMapAuth γt.es (1 : Qp).half Es ∗
        ⌜∀ (τs : Rat) (ms D : Int), Es.lookup ε = some (τs, ms, D) → oS = none ∨ oS = some (τs, ms, D)⌝ := by
  iintro ⟨#Hp, Ha, #Ho⟩
  cases oS with
  | none =>
    iframe Ha; ipureintro; intro _ _ _ _; exact .inl rfl
  | some S =>
    unfold epochStartO epochStart
    icases Ho with ⟨%γt', #Hp', #He, -⟩
    ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
    subst E
    ihave %Hl := ghost_map_lookup $$ Ha He
    iframe Ha
    ipureintro
    intro τs ms D h
    rw [Hl] at h
    exact .inr ((rfl : some S = some (S.1, S.2.1, S.2.2)).trans h)

/-- **The append core** (of `lessorTimeMuT`'s writers, `LessorTimeTie.lean`): under the time invariant, with the
half `H` of the histories' names' authority, the lease `id`'s history name `γh` and the other half of its authority,
at `h1`, and `le.mu`'s half of the freeze at `f0`, the entry `x` is appended, and the freeze is lifted (`none`). What
the invariant keeps of `x` (its anchor, its payload, its bound, and that it keeps `h1`'s epoch growing and its floor)
the caller gives from `h1`'s own facts (`Hx`, which reads them and gives them back: `Renew` anchors at the last
entry's anchor, `keepAnchor`). A seal of `x`'s segment (only for an entry that is not a grant, ruling 2 of #90
7522595641) is refuted: by the freeze (`f0 = some id`, `Renew`: `x` of the epoch of `h1`'s last entry, whose segment
the frozen invariant keeps unsealed, `fzOk`), or, unfrozen, by the caller (`Hns`, from the seal: the last entry of
`h1` in its epoch, the clock past it, `leasesNoExpiry` false). (#90 r7 (P1)) The floor is asked at the epoch's start
the invariant records (`Es`), read through the caller's `epochStartO γl x.ep oS`: with `oS = none` at every start
(`Grant`, `Renew`), with `oS = some S` only at `S` (a segment's first `.promote` entry, which meets `S`'s floor and
no other; until then `∀ τs D`, which such an entry cannot meet). (#90 r26) The wand also gives a pure fact `R` of
`h1`'s entries (it reads them under the invariant's `▷`; `R` comes out, being timeless): `lessorTimeMuQ_repromote`'s
growth over the last entry's anchor. -/
theorem xhist_append_coreR (γl : GName) (γt : LessorTimeNames) (H : GMap w64 GName) (id : w64) (γh : GName)
    (h1 : List XEntry) (x : XEntry) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hid : H.lookup id = some γh)
    (f0 : Option w64)
    (hfz : f0 = none ∨ (f0 = some id ∧ (x.kind ≠ .grant → ∃ y, h1.getLast? = some y ∧ y.ep = x.ep)))
    (Es0 : GMap Nat (Rat × Int × Int)) (R : Prop) (hpE : x.kind = .promote → Es0.lookup x.ep = none)
    (hren : x.kind = .renew → ∃ y ∈ h1, y.ep = x.ep) :
    lessorRdInv (GF := GF) γl ∗ lessorPinT γl γt ∗ ghostMapAuth γt.xh (1 : Qp).half H ∗
      monoListAuthOwn γh (1 : Qp).half h1 ∗ dghostVar γt.fz (DFrac.own (1 : Qp).half) f0 ∗
      ghostMapAuth γt.es (1 : Qp).half Es0 ∗
      (([∗list] y ∈ h1, ⌜entryOk y⌝ ∗ xAnchor y.a ∗ xPayload γl id y) -∗
        ([∗list] y ∈ h1, ⌜entryOk y⌝ ∗ xAnchor y.a ∗ xPayload γl id y) ∗ xAnchor x.a ∗ xPayload γl id x ∗
        ⌜entryOk x ∧ (∀ S, Es0.lookup x.ep = some S → x.kind ≠ .grant → ∀ y, lastInEpoch h1 x.ep = some y →
            y.E ≤ x.E) ∧
          ∀ (τs : Rat) (ms D : Int), Es0.lookup x.ep = some (τs, ms, D) →
            epochFloor h1 x.ep τs D → epochFloor (h1 ++ [x]) x.ep τs D⌝ ∗ ⌜R⌝) ∗
      (⌜f0 = none⌝ -∗ ∀ sx : XEntry, ⌜x.kind ≠ .grant⌝ -∗ ⌜lastInEpoch h1 x.ep = some sx⌝ -∗
        ⌜sx.kind = .promote → (Es0.lookup x.ep).isSome⌝ -∗ ⌜¬ leasesNoExpiry⌝ -∗ xClockPast sx.m -∗ False) ⊢
      |={E}=> ghostMapAuth γt.xh (1 : Qp).half H ∗ monoListAuthOwn γh (1 : Qp).half (h1 ++ [x]) ∗
        monoListLbOwn γh (h1 ++ [x]) ∗ dghostVar γt.fz (DFrac.own (1 : Qp).half) (none : Option w64) ∗
        ghostMapAuth γt.es (1 : Qp).half Es0 ∗ ⌜R⌝ := by
  unfold lessorRdInv
  iintro ⟨⟨%γr, #HpR, -, -, #Hti⟩, #Hp, Hxh, Hm, Hfz, Hes0, Hx, Hns⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H', %Sl, %Ee, %Es, %f, >Hxh', >Hsl, >Hee, >Hes, >Hfz', Hbs, >%HSlH, Hsls⟩
  icases ghostMapAuth_agree_k (lrnTime γr).xh (1 : Qp).half (1 : Qp).half H H' $$ [$Hxh $Hxh'] with
    ⟨%EH, Hxh, Hxh'⟩
  subst EH
  ihave %Ef := dghostVar_agree (GF := GF) (lrnTime γr).fz f0 _ f _ $$ Hfz Hfz'
  subst Ef
  icases ghostMapAuth_agree_k (lrnTime γr).es (1 : Qp).half (1 : Qp).half Es0 Es $$ [$Hes0 $Hes] with
    ⟨%EEs, Hes0, Hes⟩
  ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hbs
  icases (BigSepM.bigSepM_delete hid).1 $$ Hbs with ⟨Hb, Hbs⟩
  icases Hb with ⟨%h, >Hi, Hok, >%Hslf⟩
  iunfold xhistOk at Hok
  icases Hok with ⟨>%Hok1, Hl, Hsa⟩
  obtain ⟨Hmono, Hfl, Hfst⟩ := Hok1
  ihave %Eh := monoListAuthOwn_agree γh _ _ h1 h $$ Hm Hi
  obtain ⟨-, rfl⟩ := Eh
  -- no seal of `x`'s segment
  cases Hnone : (if x.kind = .grant then none else Sl.lookup (id, x.ep, segIdx h1 x.ep))
  case some sx =>
    have hk : x.kind ≠ .grant := by intro hk; rw [if_pos hk] at Hnone; cases Hnone
    rw [if_neg hk] at Hnone
    rcases hfz with hf0 | ⟨hf0, hy⟩
    · have hsp : sx.kind = .promote → (Es0.lookup x.ep).isSome := fun hp => by
        rw [EEs]; exact (HSlH _ sx Hnone).2 hp
      ihave Hsls := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hsls
      icases (BigSepM.bigSepM_lookup_acc Hnone).1 $$ Hsls with ⟨Hs, -⟩
      icases Hs with ⟨-, Hcp, Hsp⟩
      ihave Hf : ▷ (False : IProp GF) $$ [Hns Hcp Hsp]
      · inext
        icases Hsp with %Hsp
        iapply Hns $$ %hf0 %sx %hk %((Hslf.1 x.ep _ sx Hnone).2.1 rfl)
          %hsp %Hsp.1 Hcp
      icases Hf with >Hf
      iexfalso; iexact Hf
    · obtain ⟨y, hy1, hyep⟩ := hy hk
      have h0 : Sl.lookup (id, y.ep, segIdx h1 y.ep) = none := Hslf.2 hf0 y hy1
      rw [hyep, Hnone] at h0
      cases h0
  -- the append
  have hmf := (monoListAuthOwn_fractional (GF := GF) γh h1).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hmf
  ihave Hfull := hmf.2 $$ [$Hm $Hi]
  imod (monoListAuthOwn_update_app (GF := GF) [x]) $$ Hfull with ⟨Hfull, #Hlb⟩
  icases ((monoListAuthOwn_fractional (GF := GF) γh (h1 ++ [x])).fractional (1 : Qp).half
      (1 : Qp).half).1 $$ [Hfull] with ⟨Hm, Hi⟩
  · rw [Qp.half_add_half]; iexact Hfull
  -- the freeze lifted
  imod (dghostVar_update_halves (GF := GF) (none : Option w64) (lrnTime γr).fz f0 f0) $$ Hfz Hfz'
    with ⟨Hfz, Hfz'⟩
  ihave Hr : ▷ (([∗list] y ∈ h1, ⌜entryOk y⌝ ∗ xAnchor y.a ∗ xPayload γl id y) ∗ xAnchor x.a ∗
      xPayload γl id x ∗
      ⌜entryOk x ∧ (∀ S, Es0.lookup x.ep = some S → x.kind ≠ .grant → ∀ y, lastInEpoch h1 x.ep = some y →
          y.E ≤ x.E) ∧
        ∀ (τs : Rat) (ms D : Int), Es0.lookup x.ep = some (τs, ms, D) →
          epochFloor h1 x.ep τs D → epochFloor (h1 ++ [x]) x.ep τs D⌝ ∗ ⌜R⌝) $$ [Hx Hl]
  · inext; iapply Hx; iexact Hl
  icases Hr with ⟨Hl, Ha, Hpl, >%Hxok, >%HR⟩
  obtain ⟨hx, hgrow, hfloor⟩ := Hxok
  imod Hclose $$ [Hxh' Hsl Hee Hes Hfz' Hbs Hsls Hi Hl Ha Hpl Hsa] with -
  · inext
    ihave Hbs := xhistInvs_mono (GF := GF) γl Es (H.delete id)
      (fun i h => sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧ fzOk f0 i h (fun ε n => Sl.lookup (i, ε, n)))
      (fun i h => sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧ fzOk none i h (fun ε n => Sl.lookup (i, ε, n)))
      (fun i l hp => ⟨hp.1, fzOk_none i l _⟩) $$ Hbs
    iunfold lessorTimeInv
    iexists H, Sl, Ee, Es, none
    iframe Hxh' Hsl Hee Hes Hfz' Hsls
    isplitl [Hbs Hi Hl Ha Hpl Hsa]
    · iapply (BigSepM.bigSepM_delete (Φ := fun i γ => iprop(∃ h : List XEntry,
        monoListAuthOwn (GF := GF) γ (1 : Qp).half h ∗ xhistOk γl i h Es ∗
        ⌜sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧ fzOk none i h (fun ε n => Sl.lookup (i, ε, n))⌝)) hid).2
      iframe Hbs
      iexists h1 ++ [x]
      iframe Hi
      isplitl [Hl Ha Hpl Hsa]
      · iunfold xhistOk
        isplitr
        · ipureintro
          refine ⟨epochMonoS_snoc Es h1 x Hmono (fun S hS => hgrow S (by rw [EEs]; exact hS)),
            fun ε' τs ms D hEs => ?_, epochFirstOk_snoc Hfst hren⟩
          by_cases hε : x.ep = ε'
          · subst hε; exact hfloor τs ms D (by rw [EEs]; exact hEs) (Hfl x.ep τs ms D hEs)
          · exact epochFloor_snoc h1 x ε' τs D (Hfl ε' τs ms D hEs) (fun h' => absurd h' hε)
        isplitl [Hl Ha Hpl]
        · iapply (BigSepL.bigSepL_snoc (PROP := IProp GF)).2
          iframe Hl
          iframe Ha Hpl
          ipureintro; exact hx
        iapply (BigSepL.bigSepL_snoc (PROP := IProp GF)).2
        iframe Hsa
        iunfold xStartA
        ileft
        ipureintro
        by_cases hk : x.kind = .promote
        · right; rw [← EEs]; exact hpE hk
        · left; exact hk
      ipureintro
      refine ⟨sealOk_snoc _ h1 x Hslf.1 (fun hk => ?_), fzOk_none id _ _⟩
      rw [if_neg hk] at Hnone; exact Hnone
    ipureintro; exact HSlH
  imodintro
  iframe Hxh Hm Hlb Hfz Hes0
  ipureintro; exact HR

/-- **The append core** (of `lessorTimeMuT`'s writers): `xhist_append_coreR` with nothing returned. -/
theorem xhist_append_core (γl : GName) (γt : LessorTimeNames) (H : GMap w64 GName) (id : w64) (γh : GName)
    (h1 : List XEntry) (x : XEntry) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hid : H.lookup id = some γh)
    (f0 : Option w64)
    (hfz : f0 = none ∨ (f0 = some id ∧ (x.kind ≠ .grant → ∃ y, h1.getLast? = some y ∧ y.ep = x.ep)))
    (Es0 : GMap Nat (Rat × Int × Int)) (hpE : x.kind = .promote → Es0.lookup x.ep = none)
    (hren : x.kind = .renew → ∃ y ∈ h1, y.ep = x.ep) :
    lessorRdInv (GF := GF) γl ∗ lessorPinT γl γt ∗ ghostMapAuth γt.xh (1 : Qp).half H ∗
      monoListAuthOwn γh (1 : Qp).half h1 ∗ dghostVar γt.fz (DFrac.own (1 : Qp).half) f0 ∗
      ghostMapAuth γt.es (1 : Qp).half Es0 ∗
      (([∗list] y ∈ h1, ⌜entryOk y⌝ ∗ xAnchor y.a ∗ xPayload γl id y) -∗
        ([∗list] y ∈ h1, ⌜entryOk y⌝ ∗ xAnchor y.a ∗ xPayload γl id y) ∗ xAnchor x.a ∗ xPayload γl id x ∗
        ⌜entryOk x ∧ (∀ S, Es0.lookup x.ep = some S → x.kind ≠ .grant → ∀ y, lastInEpoch h1 x.ep = some y →
            y.E ≤ x.E) ∧
          ∀ (τs : Rat) (ms D : Int), Es0.lookup x.ep = some (τs, ms, D) →
            epochFloor h1 x.ep τs D → epochFloor (h1 ++ [x]) x.ep τs D⌝) ∗
      (⌜f0 = none⌝ -∗ ∀ sx : XEntry, ⌜x.kind ≠ .grant⌝ -∗ ⌜lastInEpoch h1 x.ep = some sx⌝ -∗
        ⌜¬ leasesNoExpiry⌝ -∗ xClockPast sx.m -∗ False) ⊢
      |={E}=> ghostMapAuth γt.xh (1 : Qp).half H ∗ monoListAuthOwn γh (1 : Qp).half (h1 ++ [x]) ∗
        monoListLbOwn γh (h1 ++ [x]) ∗ dghostVar γt.fz (DFrac.own (1 : Qp).half) (none : Option w64) ∗
        ghostMapAuth γt.es (1 : Qp).half Es0 := by
  iintro ⟨Hri, Hp, Hxh, Hm, Hfz, Hes0, Hx, Hns⟩
  imod (xhist_append_coreR γl γt H id γh h1 x E hE hid f0 hfz Es0 True hpE hren) $$ [$Hri $Hp $Hxh $Hm $Hfz $Hes0 Hx Hns]
    with ⟨Hxh, Hm, Hlb, Hfz, Hes0, -⟩
  · isplitl [Hx]
    · iintro Hl
      ihave Hr := Hx $$ Hl
      icases Hr with ⟨Hl, Ha, Hpl, %Hxok⟩
      iframe Hl Ha Hpl
      isplitr
      · ipureintro; exact Hxok
      ipureintro; trivial
    iintro %hf %sx %hk %hl %_ %hn Hc
    iapply Hns $$ %hf %sx %hk %hl %hn Hc
  imodintro
  iframe Hxh Hm Hlb Hfz Hes0

/-- **`Promote`'s epoch bump** (ruling 1 (a) of #90 7522595641; `notes/lease-stage-b.md` §1.2): under the write
lock (`le.mu`'s whole time share), with the apply thread's half at `ε`, the epoch moves to `ε + 1`; both halves
follow, and the new epoch's lower bound is minted. The lock's half was at `ε` too (the halves agree). For
`lessor.Promote`, whose spec takes the half once the server threads it (ledger entry first). (#90 r11) The share comes
back fresh at `ε + 1` (`lessorTimeMuFresh`): the histories' entries and the starts were of epochs `≤ ε`
(`epochBelow`, `epochEsMu`), so `ε + 1` has none yet, which its start's record needs (`lessorTimeMu_start`). -/
theorem lessorTimeMu_bump (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (ε : Nat) (E : CoPset) :
    lessorTimeMu (GF := GF) γl M dc 1 ∗ epochHalf γl ε ⊢
      |={E}=> lessorTimeMuFresh γl M (ε + 1) ∗ epochHalf γl (ε + 1) ∗ epochLb γl (ε + 1) := by
  unfold lessorTimeMu lessorTimeMuFresh epochHalf epochLb
  iintro ⟨⟨%γt, %ε0, %X, %H, #Hp, Hep, HX, %HXM, Hxh, Hhs, Hes⟩, ⟨%γt', #Hp', Ha⟩⟩
  ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E
  ihave %E2 := monoNatAuthOwn_agree γt.ep (1 : Qp).half (1 : Qp).half ε0 ε $$ Hep Ha
  obtain ⟨-, rfl⟩ := E2
  have hf := (monoNatAuthOwn_fractional (GF := GF) γt.ep ε0).fractional (1 : Qp).half (1 : Qp).half
  have hf' := (monoNatAuthOwn_fractional (GF := GF) γt.ep (ε0 + 1)).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hf hf'
  ihave Hfull := hf.2 $$ [Hep Ha]
  · iframe Hep Ha
  ihave Hup := mono_nat_own_update (GF := GF) (γ := γt.ep) (ε0 + 1) (by omega) $$ Hfull
  imod Hup with ⟨Hfull, #Hlb⟩
  icases hf'.1 $$ Hfull with ⟨H1, H2⟩
  imodintro
  isplitl [H1 HX Hxh Hhs Hes]
  · iexists γt, X, H; iframe Hp H1 HX Hxh Hhs Hes; ipureintro; exact HXM
  isplitl [H2]
  · iexists γt; iframe Hp H2
  · iexists γt; iframe Hp Hlb

/-- A history with no entry of `ε` meets every floor of `ε` (its segment of `ε` is empty). -/
theorem epochFloor_below {h : List XEntry} {ε : Nat} (hb : epochBelow ε h) (τs : Rat) (D : Int) :
    epochFloor h ε τs D := by
  intro _ x hx
  have he : entriesIn h ε = [] :=
    List.filter_eq_nil_iff.2 (fun y hy => by simpa using (Nat.ne_of_lt (hb y hy)))
  simp only [segIn, he, lastSeg_nil] at hx
  cases hx

/-- **The time invariant's histories at a new start** of an epoch `ε` none of them has an entry of (`le.mu`'s whole
shares, `epochBelow ε`, which they agree with): each history's facts hold at the starts `Es` with `ε`'s (its floor
of `ε` is vacuous, `epochFloor_below`). -/
theorem xhists_start (γl γx : GName) (ε : Nat) (S : Rat × Int × Int) (Es : GMap Nat (Rat × Int × Int))
    (P : w64 → List XEntry → Prop) (E : CoPset) (H : GMap w64 GName) :
    ([∗map] i ↦ γ ∈ H, xhistMu (GF := GF) γx (epochBelow ε) i γ 1) ∗
      ([∗map] i ↦ γ ∈ H, ▷ (∃ h : List XEntry, monoListAuthOwn γ (1 : Qp).half h ∗ xhistOk γl i h Es ∗
        ⌜P i h⌝)) ⊢
      |={E}=> ([∗map] i ↦ γ ∈ H, xhistMu γx (epochBelow ε) i γ 1) ∗
        [∗map] i ↦ γ ∈ H, ▷ (∃ h : List XEntry, monoListAuthOwn γ (1 : Qp).half h ∗
          xhistOk γl i h (Es.insert ε S) ∗ ⌜P i h⌝) := by
  induction H using GMap.map_ind with
  | h0 =>
    iintro ⟨Ha, -⟩
    imodintro
    iframe Ha
    iapply (BigSepM.bigSepM_empty (PROP := IProp GF)).2; itrivial
  | hins k v m hk ih =>
    iintro ⟨Ha, Hb⟩
    icases (BigSepM.bigSepM_insert (Φ := fun i γ => xhistMu (GF := GF) γx (epochBelow ε) i γ 1) hk).1 $$ Ha
      with ⟨Ha1, Ha⟩
    icases (BigSepM.bigSepM_insert (Φ := fun i γ => iprop(▷ (∃ h : List XEntry,
        monoListAuthOwn (GF := GF) γ (1 : Qp).half h ∗ xhistOk γl i h Es ∗ ⌜P i h⌝))) hk).1 $$ Hb
      with ⟨Hb1, Hb⟩
    imod ih $$ [$Ha $Hb] with ⟨Ha, Hb⟩
    iunfold xhistMu at Ha1
    icases Ha1 with ⟨#He, %h, Hm, %Hφ⟩
    icases Hb1 with ⟨%h', >Hi, Hok, HP⟩
    ihave %Eh := monoListAuthOwn_agree v _ _ h h' $$ Hm Hi
    obtain ⟨-, rfl⟩ := Eh
    iunfold xhistOk at Hok
    icases Hok with ⟨>%Hok1, Hl, Hsa⟩
    imodintro
    isplitl [Hm Ha]
    · iapply (BigSepM.bigSepM_insert (Φ := fun i γ => xhistMu (GF := GF) γx (epochBelow ε) i γ 1) hk).2
      iframe Ha
      iunfold xhistMu
      iframe He
      iexists h
      isplitl [Hm]
      · iexact Hm
      ipureintro; exact Hφ
    iapply (BigSepM.bigSepM_insert (Φ := fun i γ => iprop(▷ (∃ h : List XEntry,
        monoListAuthOwn (GF := GF) γ (1 : Qp).half h ∗ xhistOk γl i h (Es.insert ε S) ∗ ⌜P i h⌝))) hk).2
    iframe Hb
    inext
    iexists h
    iframe Hi HP
    iunfold xhistOk
    iframe Hl
    isplitr
    · ipureintro
      refine ⟨epochMonoS_insert Es h ε S Hok1.1 (by rw [segIn_below Hφ]; exact List.Pairwise.nil),
        fun ε' τs ms D hl => ?_, Hok1.2.2⟩
      by_cases hε : ε = ε'
      · subst hε; exact epochFloor_below Hφ τs D
      · rw [GMap.lookup_insert_ne _ _ hε] at hl; exact Hok1.2.1 ε' τs ms D hl
    iapply xStartAs_insert (GF := GF) Es ε S h
    iframe Hsa
    ileft; ipureintro
    exact fun x hx => Or.inl (Nat.ne_of_lt (Hφ x hx))

/-- (#90 r22, ruling (A) of 7541024087) **The time invariant's histories at a start recorded at `Promote`'s end**: as
`xhists_start`, but the histories may already have entries of `ε` (`Promote`'s `.promote` entries, appended before the
class is decided): `le.mu`'s property `φ` of each gives its segment of `ε` growing and floored at the start. -/
theorem xhists_startP (γl γx : GName) (ε : Nat) (S : Rat × Int × Int) (Es : GMap Nat (Rat × Int × Int))
    (φ : w64 → List XEntry → Prop) (P : w64 → List XEntry → Prop) (E : CoPset) (H : GMap w64 GName)
    (hφ : ∀ i h, φ i h → (segIn h ε).Pairwise (fun x y => x.E ≤ y.E) ∧ epochFloor h ε S.1 S.2.2) :
    startAnch (GF := GF) S ∗ ([∗map] i ↦ γ ∈ H, xhistMu (GF := GF) γx (φ i) i γ 1) ∗
      ([∗map] i ↦ γ ∈ H, ▷ (∃ h : List XEntry, monoListAuthOwn γ (1 : Qp).half h ∗ xhistOk γl i h Es ∗
        ⌜P i h⌝)) ⊢
      |={E}=> ([∗map] i ↦ γ ∈ H, xhistMu γx (φ i) i γ 1) ∗
        [∗map] i ↦ γ ∈ H, ▷ (∃ h : List XEntry, monoListAuthOwn γ (1 : Qp).half h ∗
          xhistOk γl i h (Es.insert ε S) ∗ ⌜P i h⌝) := by
  induction H using GMap.map_ind with
  | h0 =>
    iintro ⟨-, Ha, -⟩
    imodintro
    iframe Ha
    iapply (BigSepM.bigSepM_empty (PROP := IProp GF)).2; itrivial
  | hins k v m hk ih =>
    iintro ⟨#HA, Ha, Hb⟩
    icases (BigSepM.bigSepM_insert (Φ := fun i γ => xhistMu (GF := GF) γx (φ i) i γ 1) hk).1 $$ Ha
      with ⟨Ha1, Ha⟩
    icases (BigSepM.bigSepM_insert (Φ := fun i γ => iprop(▷ (∃ h : List XEntry,
        monoListAuthOwn (GF := GF) γ (1 : Qp).half h ∗ xhistOk γl i h Es ∗ ⌜P i h⌝))) hk).1 $$ Hb
      with ⟨Hb1, Hb⟩
    imod ih $$ [$HA $Ha $Hb] with ⟨Ha, Hb⟩
    iunfold xhistMu at Ha1
    icases Ha1 with ⟨#He, %h, Hm, %Hφ⟩
    icases Hb1 with ⟨%h', >Hi, Hok, HP⟩
    ihave %Eh := monoListAuthOwn_agree v _ _ h h' $$ Hm Hi
    obtain ⟨-, rfl⟩ := Eh
    iunfold xhistOk at Hok
    icases Hok with ⟨>%Hok1, Hl, Hsa⟩
    imodintro
    isplitl [Hm Ha]
    · iapply (BigSepM.bigSepM_insert (Φ := fun i γ => xhistMu (GF := GF) γx (φ i) i γ 1) hk).2
      iframe Ha
      iunfold xhistMu
      iframe He
      iexists h
      isplitl [Hm]
      · iexact Hm
      ipureintro; exact Hφ
    iapply (BigSepM.bigSepM_insert (Φ := fun i γ => iprop(▷ (∃ h : List XEntry,
        monoListAuthOwn (GF := GF) γ (1 : Qp).half h ∗ xhistOk γl i h (Es.insert ε S) ∗ ⌜P i h⌝))) hk).2
    iframe Hb
    inext
    iexists h
    iframe Hi HP
    iunfold xhistOk
    iframe Hl
    isplitr
    · ipureintro
      refine ⟨epochMonoS_insert Es h ε S Hok1.1 (hφ k h Hφ).1, fun ε' τs ms D hl => ?_, Hok1.2.2⟩
      by_cases hε : ε = ε'
      · subst hε
        simp [GMap.lookup_insert] at hl
        subst hl
        exact (hφ k h Hφ).2
      · rw [GMap.lookup_insert_ne _ _ hε] at hl; exact Hok1.2.1 ε' τs ms D hl
    iapply xStartAs_insert (GF := GF) Es ε S h
    iframe Hsa
    iright; iexact HA

/-- (Lease stage B step 4, #90 r11 item 1; `notes/lease-stage-b.md` §2.2) **`Promote`'s new epoch's start**, at its
first reading: from the fresh share (`lessorTimeMuFresh`, after the bump), the epoch `ε`'s start is recorded,
`(τs, ms, D)` (the reading's real time and monotonic value, `Promote`'s extension), in the time invariant (`Es`), and
`le.mu`'s share is back. No history has an entry of `ε` (`epochBelow ε`), so each meets the new floor
(`xhists_start`); no start of `ε` was recorded (`epochEsMu … ε`). -/
theorem lessorTimeMu_start (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (ε : Nat) (τs : Rat) (ms D : Int)
    (a : w64 × Nat) (ha : (a.2 : Rat) = τs ∧ sint.Z a.1 = ms) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) :
    lessorRdInv (GF := GF) γl ∗ xAnchor a ∗ lessorTimeMuFresh γl M ε ⊢
      |={E}=> lessorTimeMu γl M dc 1 ∗ epochStart γl ε τs ms D := by
  unfold lessorRdInv lessorTimeMuFresh
  iintro ⟨⟨%γr, #HpR, -, -, #Hti⟩, #Hxa, ⟨%γt, %X, %H, #Hp, Hep, HX, %HXM, Hxh, Hhs, Hes⟩⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  iunfold epochEsMu at Hes
  icases Hes with ⟨%Es, Hes, %HEs, HeeM⟩
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H', %Sl, %Ee, %Es', %f, >Hxh', >Hsl, >Hee, >Hes', >Hfz', Hbs, >%HSlH, Hsls⟩
  icases ghostMapAuth_agree_k (lrnTime γr).xh (1 : Qp).half (1 : Qp).half H H' $$ [$Hxh $Hxh'] with
    ⟨%EH, Hxh, Hxh'⟩
  subst EH
  icases ghostMapAuth_agree_k (lrnTime γr).es (1 : Qp).half (1 : Qp).half Es Es' $$ [$Hes $Hes'] with
    ⟨%EE, Hes, Hes'⟩
  subst EE
  have hgf := (ghostMapAuth_fractional (GF := GF) (lrnTime γr).es Es).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hgf
  ihave Hfull := hgf.2 $$ [$Hes $Hes']
  have hfresh : Es.lookup ε = none := by
    cases h : Es.lookup ε with
    | none => rfl
    | some S => exact absurd (HEs ε S h) (Nat.lt_irrefl ε)
  imod (ghost_map_insert_persist (GF := GF) (γ := (lrnTime γr).es) ε (τs, ms, D) hfresh) $$ Hfull
    with ⟨Hfull, #Hst⟩
  icases ((ghostMapAuth_fractional (GF := GF) (lrnTime γr).es (Es.insert ε (τs, ms, D))).fractional
      (1 : Qp).half (1 : Qp).half).1 $$ [Hfull] with ⟨Hes, Hes'⟩
  · rw [Qp.half_add_half]; iexact Hfull
  ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hbs
  imod (xhists_start γl (lrnTime γr).xh ε (τs, ms, D) Es
    (fun i h => sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧ fzOk f i h (fun ε n => Sl.lookup (i, ε, n))) _ H)
    $$ [$Hhs $Hbs] with ⟨Hhs, Hbs⟩
  imod Hclose $$ [Hxh' Hsl Hee Hes' Hfz' Hbs Hsls] with -
  · inext
    iunfold lessorTimeInv
    iexists H, Sl, Ee, Es.insert ε (τs, ms, D), f
    iframe Hxh' Hsl Hee Hes' Hfz' Hbs Hsls
    ipureintro; exact sealStart_insert HSlH
  imodintro
  isplitl [Hep HX Hxh Hhs Hes HeeM]
  · unfold lessorTimeMu
    iexists (lrnTime γr), ε, X, H
    iframe Hp Hep HX Hxh
    isplitr
    · ipureintro; exact HXM
    isplitl [Hhs]
    · iapply (xhists_mono (GF := GF) (lrnTime γr).xh H (fun _ => epochBelow ε) (fun _ => epochBelow (ε + 1)) 1
        (fun _ l hl x hx => Nat.lt_succ_of_lt (hl x hx)))
      iexact Hhs
    iunfold epochEsMu
    iexists Es.insert ε (τs, ms, D)
    iframe Hes
    isplitr
    · ipureintro
      intro k S hk
      by_cases hkε : ε = k
      · omega
      · rw [GMap.lookup_insert_ne _ _ hkε] at hk; exact Nat.lt_succ_of_lt (HEs k S hk)
    iapply (epochEeMu_weaken (GF := GF) (lrnTime γr) 1 (Nat.le_succ ε)); iexact HeeM
  · iunfold epochStart; iexists (lrnTime γr); iframe Hp Hst
    iexists a; iframe Hxa; ipureintro; exact ha

/-- (#90 r11) **`Promote`'s first loop at a reading**: the start of `ε` recorded at it if the share is still fresh
(`lessorTimeMu_start`), nothing otherwise. -/
theorem lessorTimeMu_startO (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (ε : Nat) (τs : Rat) (ms D : Int)
    (a : w64 × Nat) (ha : (a.2 : Rat) = τs ∧ sint.Z a.1 = ms) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) :
    lessorRdInv (GF := GF) γl ∗ xAnchor a ∗ (lessorTimeMuFresh γl M ε ∨ lessorTimeMu γl M dc 1) ⊢
      |={E}=> lessorTimeMu γl M dc 1 := by
  iintro ⟨#Hri, #Hxa, (Htm | Htm)⟩
  · imod (lessorTimeMu_start γl M dc ε τs ms D a ha E hE) $$ [$Hri $Hxa $Htm] with ⟨Htm, -⟩
    imodintro; iexact Htm
  · imodintro; iexact Htm

/-- (#90 r11) **`Promote`'s fresh share, no start recorded** (no lease, so no first reading): `le.mu`'s share. -/
theorem lessorTimeMuFresh_weak (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (ε : Nat) :
    lessorTimeMuFresh (GF := GF) γl M ε ⊢ lessorTimeMu γl M dc 1 := by
  unfold lessorTimeMuFresh lessorTimeMu
  iintro ⟨%γt, %X, %H, #Hp, Hep, HX, %HXM, Hxh, Hhs, Hes⟩
  iexists γt, ε, X, H
  iframe Hp Hep HX Hxh
  isplitr
  · ipureintro; exact HXM
  isplitl [Hhs]
  · iapply (xhists_mono (GF := GF) γt.xh H (fun _ => epochBelow ε) (fun _ => epochBelow (ε + 1)) 1
      (fun _ l hl x hx => Nat.lt_succ_of_lt (hl x hx)))
    iexact Hhs
  iunfold epochEsMu at Hes
  icases Hes with ⟨%Es, Hes, %HEs, HeeM⟩
  iunfold epochEsMu
  iexists Es
  iframe Hes
  isplitr
  · ipureintro
    intro k S hk; exact Nat.lt_succ_of_lt (HEs k S hk)
  iapply (epochEeMu_weaken (GF := GF) γt 1 (Nat.le_succ ε)); iexact HeeM

end lemmas

end lease
end EtcdGrove
end Perennial
