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
    refine ⟨fun ε => by simp [epochMono, segIn, entriesIn, lastSeg_nil], fun ε τs ms D _ hp => ?_⟩
    obtain ⟨y, hy, -⟩ := hp
    simp [segFirst, segIn, entriesIn, lastSeg_nil] at hy
  · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial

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
      | some x => have := HSlH (id, ε', n) x hx; rw [hid] at this; cases this
    ipureintro
    intro k x hk
    by_cases hki : id = k.1
    · subst hki; simp [GMap.lookup_insert]
    · rw [GMap.lookup_insert_ne _ _ hki]; exact HSlH k x hk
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
  iintro ⟨#Hri, ⟨%γt, %ε, %X, %H, #Hp, Hep, HX, %HXM, Hxh, Hhs⟩⟩
  cases hid : H.lookup id with
  | some γh =>
    icases (BigSepM.bigSepM_lookup_acc
      (Φ := fun i x => xhistMu (GF := GF) γt.xh (fun _ => True) i x 1) hid).1 $$ Hhs
      with ⟨Hb, Hacc⟩
    iunfold xhistMu at Hb
    icases Hb with ⟨#He, %h, Ha, %Hφ⟩
    imod (monoListLbOwn_nil (GF := GF) (A := XEntry) γh) with #Hlb
    ihave Hhs := Hacc $$ [Ha]
    · iunfold xhistMu; iframe He; iexists h; iframe Ha
    imodintro
    isplitl [Hep HX Hxh Hhs]
    · iexists γt, ε, X, H; iframe Hp Hep HX Hxh Hhs; ipureintro; exact HXM
    iunfold xhistLb
    iexists γt, γh; iframe Hp He Hlb
  | none =>
    imod (xhist_new_core γl γt H id E hE hid) $$ [$Hri $Hp $Hxh] with ⟨%γh, Hxh, #He, Ha2, #Hlb⟩
    imodintro
    isplitl [Hep HX Hxh Hhs Ha2]
    · iexists γt, ε, X, H.insert id γh
      iframe Hp Hep HX Hxh
      isplitr
      · ipureintro; exact HXM
      iapply (BigSepM.bigSepM_insert
        (Φ := fun i x => xhistMu (GF := GF) γt.xh (fun _ => True) i x 1) hid).2
      iframe Hhs
      iunfold xhistMu
      iframe He
      iexists []
      iframe Ha2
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
    lessorPinT (GF := GF) γl γt ∗ ghostMapAuth γt.es 1 Es ∗ epochStartO γl ε oS ⊢
      ghostMapAuth γt.es 1 Es ∗
        ⌜∀ (τs : Rat) (ms D : Int), Es.lookup ε = some (τs, ms, D) → oS = none ∨ oS = some (τs, ms, D)⌝ := by
  iintro ⟨#Hp, Ha, #Ho⟩
  cases oS with
  | none =>
    iframe Ha; ipureintro; intro _ _ _ _; exact .inl rfl
  | some S =>
    unfold epochStartO epochStart
    icases Ho with ⟨%γt', #Hp', #He⟩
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
no other; until then `∀ τs D`, which such an entry cannot meet). -/
theorem xhist_append_core (γl : GName) (γt : LessorTimeNames) (H : GMap w64 GName) (id : w64) (γh : GName)
    (h1 : List XEntry) (x : XEntry) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hid : H.lookup id = some γh)
    (f0 : Option w64)
    (hfz : f0 = none ∨ (f0 = some id ∧ (x.kind ≠ .grant → ∃ y, h1.getLast? = some y ∧ y.ep = x.ep)))
    (oS : Option (Rat × Int × Int)) :
    lessorRdInv (GF := GF) γl ∗ lessorPinT γl γt ∗ ghostMapAuth γt.xh (1 : Qp).half H ∗
      monoListAuthOwn γh (1 : Qp).half h1 ∗ dghostVar γt.fz (DFrac.own (1 : Qp).half) f0 ∗
      epochStartO γl x.ep oS ∗
      (([∗list] y ∈ h1, ⌜entryOk y⌝ ∗ xAnchor y.a ∗ xPayload γl id y) -∗
        ([∗list] y ∈ h1, ⌜entryOk y⌝ ∗ xAnchor y.a ∗ xPayload γl id y) ∗ xAnchor x.a ∗ xPayload γl id x ∗
        ⌜entryOk x ∧ (x.kind ≠ .grant → ∀ y, lastInEpoch h1 x.ep = some y → y.E ≤ x.E) ∧
          ∀ (τs : Rat) (ms D : Int), (oS = none ∨ oS = some (τs, ms, D)) →
            epochFloor h1 x.ep τs D → epochFloor (h1 ++ [x]) x.ep τs D⌝) ∗
      (⌜f0 = none⌝ -∗ ∀ sx : XEntry, ⌜x.kind ≠ .grant⌝ -∗ ⌜lastInEpoch h1 x.ep = some sx⌝ -∗
        ⌜¬ leasesNoExpiry⌝ -∗ xClockPast sx.m -∗ False) ⊢
      |={E}=> ghostMapAuth γt.xh (1 : Qp).half H ∗ monoListAuthOwn γh (1 : Qp).half (h1 ++ [x]) ∗
        monoListLbOwn γh (h1 ++ [x]) ∗ dghostVar γt.fz (DFrac.own (1 : Qp).half) (none : Option w64) := by
  unfold lessorRdInv
  iintro ⟨⟨%γr, #HpR, -, -, #Hti⟩, #Hp, Hxh, Hm, Hfz, #HoS, Hx, Hns⟩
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
  icases epochStartO_agree γl (lrnTime γr) x.ep oS Es $$ [$Hp $Hes $HoS] with ⟨Hes, %HoSE⟩
  ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hbs
  icases (BigSepM.bigSepM_delete hid).1 $$ Hbs with ⟨Hb, Hbs⟩
  icases Hb with ⟨%h, >Hi, Hok, >%Hslf⟩
  iunfold xhistOk at Hok
  icases Hok with ⟨>%Hok1, Hl⟩
  obtain ⟨Hmono, Hfl⟩ := Hok1
  ihave %Eh := monoListAuthOwn_agree γh _ _ h1 h $$ Hm Hi
  obtain ⟨-, rfl⟩ := Eh
  -- no seal of `x`'s segment
  cases Hnone : (if x.kind = .grant then none else Sl.lookup (id, x.ep, segIdx h1 x.ep))
  case some sx =>
    have hk : x.kind ≠ .grant := by intro hk; rw [if_pos hk] at Hnone; cases Hnone
    rw [if_neg hk] at Hnone
    rcases hfz with hf0 | ⟨hf0, hy⟩
    · ihave Hsls := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hsls
      icases (BigSepM.bigSepM_lookup_acc Hnone).1 $$ Hsls with ⟨Hs, -⟩
      icases Hs with ⟨Hcp, Hsp⟩
      ihave Hf : ▷ (False : IProp GF) $$ [Hns Hcp Hsp]
      · inext
        icases Hsp with %Hsp
        iapply Hns $$ %hf0 %sx %hk %((Hslf.1 x.ep _ sx Hnone).2 rfl) %Hsp.1 Hcp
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
  imod Hclose $$ [Hxh' Hsl Hee Hes Hfz' Hbs Hsls Hi Hl Hx] with -
  · inext
    ihave Hr := Hx $$ Hl
    icases Hr with ⟨Hl, #Ha, #Hpl, %Hxok⟩
    obtain ⟨hx, hgrow, hfloor⟩ := Hxok
    ihave Hbs := xhistInvs_mono (GF := GF) γl Es (H.delete id)
      (fun i h => sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧ fzOk f0 i h (fun ε n => Sl.lookup (i, ε, n)))
      (fun i h => sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧ fzOk none i h (fun ε n => Sl.lookup (i, ε, n)))
      (fun i l hp => ⟨hp.1, fzOk_none i l _⟩) $$ Hbs
    iunfold lessorTimeInv
    iexists H, Sl, Ee, Es, none
    iframe Hxh' Hsl Hee Hes Hfz' Hsls
    isplitl [Hbs Hi Hl]
    · iapply (BigSepM.bigSepM_delete (Φ := fun i γ => iprop(∃ h : List XEntry,
        monoListAuthOwn (GF := GF) γ (1 : Qp).half h ∗ xhistOk γl i h Es ∗
        ⌜sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧ fzOk none i h (fun ε n => Sl.lookup (i, ε, n))⌝)) hid).2
      iframe Hbs
      iexists h1 ++ [x]
      iframe Hi
      isplitl [Hl]
      · iunfold xhistOk
        isplitr
        · ipureintro
          refine ⟨epochMono_snoc h1 x Hmono hgrow, fun ε' τs ms D hEs => ?_⟩
          by_cases hε : x.ep = ε'
          · subst hε; exact hfloor τs ms D (HoSE τs ms D hEs) (Hfl x.ep τs ms D hEs)
          · exact epochFloor_snoc h1 x ε' τs D (Hfl ε' τs ms D hEs) (fun h' => absurd h' hε)
        iapply (BigSepL.bigSepL_snoc (PROP := IProp GF)).2
        iframe Hl
        iframe Ha Hpl
        ipureintro; exact hx
      ipureintro
      refine ⟨sealOk_snoc _ h1 x Hslf.1 (fun hk => ?_), fzOk_none id _ _⟩
      rw [if_neg hk] at Hnone; exact Hnone
    ipureintro; exact HSlH
  imodintro
  iframe Hxh Hm Hlb Hfz

/-- **`Promote`'s epoch bump** (ruling 1 (a) of #90 7522595641; `notes/lease-stage-b.md` §1.2): under the write
lock (`le.mu`'s whole time share), with the apply thread's half at `ε`, the epoch moves to `ε + 1`; both halves
follow, and the new epoch's lower bound is minted. The lock's half was at `ε` too (the halves agree). For
`lessor.Promote`, whose spec takes the half once the server threads it (ledger entry first). -/
theorem lessorTimeMu_bump (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (ε : Nat) (E : CoPset) :
    lessorTimeMu (GF := GF) γl M dc 1 ∗ epochHalf γl ε ⊢
      |={E}=> lessorTimeMu γl M dc 1 ∗ epochHalf γl (ε + 1) ∗ epochLb γl (ε + 1) := by
  unfold lessorTimeMu epochHalf epochLb
  iintro ⟨⟨%γt, %ε0, %X, %H, #Hp, Hep, HX, %HXM, Hxh, Hhs⟩, ⟨%γt', #Hp', Ha⟩⟩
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
  isplitl [H1 HX Hxh Hhs]
  · iexists γt, ε0 + 1, X, H; iframe Hp H1 HX Hxh Hhs; ipureintro; exact HXM
  isplitl [H2]
  · iexists γt; iframe Hp H2
  · iexists γt; iframe Hp Hlb

end lemmas

end lease
end EtcdGrove
end Perennial
