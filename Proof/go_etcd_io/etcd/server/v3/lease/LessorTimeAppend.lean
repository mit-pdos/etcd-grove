/-
**Appending to a lease's expiry history** (lease timing stage B, #90, milestone 2e; `notes/lease-stage-b.md`
§1.2, §5). Lean-first (no Rocq counterpart). Under the write lock (`le.mu`'s whole time share,
`lessorTimeMu … 1`) and the time invariant (`lessorTimeInv`, through `lessorRdInv`):

- `lessorTime_hist`: the lease `id` has a history (made empty if it had none), `xhistLb γl id []`;
- `lessorTime_append`: an entry `x` appended to it, given what the invariant keeps of every entry (its bound its
  anchor's, the anchor a reading of this boot, its payload), that it keeps its epoch's entries growing and the
  epoch's floor (pure, over the current history `h`, which the caller knows through its lower bound `h0`), and
  that no seal of `(id, x.ep)` stands (the caller refutes one: a seal is the epoch's last entry of `h`, which the
  clock has passed).

The writers (`Grant`, `Renew`, `Promote`) use them once the expiry tie (milestone 2's next step) makes them
record their writes.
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
  icases Hb with ⟨%H', %Sl, %Ee, %Es, >Hxh', >Hsl, >Hee, >Hes, Hbs, >%HSlH, Hsls⟩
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
  imod Hclose $$ [Hxh' Hsl Hee Hes Hbs Hsls Ha1 Hok0] with -
  · inext
    iunfold lessorTimeInv
    iexists H.insert id γh, Sl, Ee, Es
    iframe Hxh' Hsl Hee Hes Hsls
    isplitl [Hbs Ha1 Hok0]
    · iapply (BigSepM.bigSepM_insert (Φ := fun i γ => iprop(∃ h : List XEntry,
        monoListAuthOwn (GF := GF) γ (1 : Qp).half h ∗ xhistOk γl i h Es ∗
        ⌜sealOk (fun ε n => Sl.lookup (i, ε, n)) h⌝)) hid).2
      iframe Hbs
      iexists []
      iframe Ha1 Hok0
      ipureintro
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

/-- **The append core** (of `lessorTime_append` and of `lessorTimeMuT`'s writers, `LessorTimeTie.lean`): under the
time invariant, with the half `H` of the histories' names' authority, the lease `id`'s history name `γh` and the
other half of its authority, at `h1`, the entry `x` is appended. What the invariant keeps of `x` (its anchor, its
payload, its bound, and that it keeps `h1`'s epoch growing and its floor) the caller gives from `h1`'s own facts
(`Hx`, which reads them and gives them back: `Renew` anchors at the last entry's anchor, `keepAnchor`); a seal of
`x`'s segment, the last entry of `h1` in its epoch (with what minting it took: `leasesNoExpiry` false), is refuted
(`Hns`; only for an entry that is not a grant, ruling 2 of #90 7522595641). -/
theorem xhist_append_core (γl : GName) (γt : LessorTimeNames) (H : GMap w64 GName) (id : w64) (γh : GName)
    (h1 : List XEntry) (x : XEntry) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hid : H.lookup id = some γh) :
    lessorRdInv (GF := GF) γl ∗ lessorPinT γl γt ∗ ghostMapAuth γt.xh (1 : Qp).half H ∗
      monoListAuthOwn γh (1 : Qp).half h1 ∗
      (([∗list] y ∈ h1, ⌜entryOk y⌝ ∗ xAnchor y.a ∗ xPayload γl id y) -∗
        ([∗list] y ∈ h1, ⌜entryOk y⌝ ∗ xAnchor y.a ∗ xPayload γl id y) ∗ xAnchor x.a ∗ xPayload γl id x ∗
        ⌜entryOk x ∧ (x.kind ≠ .grant → ∀ y, lastInEpoch h1 x.ep = some y → y.E ≤ x.E) ∧
          ∀ (τs : Rat) (D : Int), epochFloor h1 x.ep τs D → epochFloor (h1 ++ [x]) x.ep τs D⌝) ∗
      (∀ sx : XEntry, ⌜x.kind ≠ .grant⌝ -∗ ⌜lastInEpoch h1 x.ep = some sx⌝ -∗ ⌜¬ leasesNoExpiry⌝ -∗
        xClockPast sx.m -∗ False) ⊢
      |={E}=> ghostMapAuth γt.xh (1 : Qp).half H ∗ monoListAuthOwn γh (1 : Qp).half (h1 ++ [x]) ∗
        monoListLbOwn γh (h1 ++ [x]) := by
  unfold lessorRdInv
  iintro ⟨⟨%γr, #HpR, -, -, #Hti⟩, #Hp, Hxh, Hm, Hx, Hns⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H', %Sl, %Ee, %Es, >Hxh', >Hsl, >Hee, >Hes, Hbs, >%HSlH, Hsls⟩
  icases ghostMapAuth_agree_k (lrnTime γr).xh (1 : Qp).half (1 : Qp).half H H' $$ [$Hxh $Hxh'] with
    ⟨%EH, Hxh, Hxh'⟩
  subst EH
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
    ihave Hsls := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hsls
    icases (BigSepM.bigSepM_lookup_acc Hnone).1 $$ Hsls with ⟨Hs, -⟩
    icases Hs with ⟨Hcp, Hsp⟩
    ihave Hf : ▷ (False : IProp GF) $$ [Hns Hcp Hsp]
    · inext
      icases Hsp with %Hsp
      iapply Hns $$ %sx %hk %((Hslf x.ep _ sx Hnone).2 rfl) %Hsp.1 Hcp
    icases Hf with >Hf
    iexfalso; iexact Hf
  -- the append
  have hmf := (monoListAuthOwn_fractional (GF := GF) γh h1).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hmf
  ihave Hfull := hmf.2 $$ [$Hm $Hi]
  imod (monoListAuthOwn_update_app (GF := GF) [x]) $$ Hfull with ⟨Hfull, #Hlb⟩
  icases ((monoListAuthOwn_fractional (GF := GF) γh (h1 ++ [x])).fractional (1 : Qp).half
      (1 : Qp).half).1 $$ [Hfull] with ⟨Hm, Hi⟩
  · rw [Qp.half_add_half]; iexact Hfull
  imod Hclose $$ [Hxh' Hsl Hee Hes Hbs Hsls Hi Hl Hx] with -
  · inext
    ihave Hr := Hx $$ Hl
    icases Hr with ⟨Hl, #Ha, #Hpl, %Hxok⟩
    obtain ⟨hx, hgrow, hfloor⟩ := Hxok
    iunfold lessorTimeInv
    iexists H, Sl, Ee, Es
    iframe Hxh' Hsl Hee Hes Hsls
    isplitl [Hbs Hi Hl]
    · iapply (BigSepM.bigSepM_delete (Φ := fun i γ => iprop(∃ h : List XEntry,
        monoListAuthOwn (GF := GF) γ (1 : Qp).half h ∗ xhistOk γl i h Es ∗
        ⌜sealOk (fun ε n => Sl.lookup (i, ε, n)) h⌝)) hid).2
      iframe Hbs
      iexists h1 ++ [x]
      iframe Hi
      isplitl [Hl]
      · iunfold xhistOk
        isplitr
        · ipureintro
          refine ⟨epochMono_snoc h1 x Hmono hgrow, fun ε' τs ms D hEs => ?_⟩
          by_cases hε : x.ep = ε'
          · subst hε; exact hfloor τs D (Hfl x.ep τs ms D hEs)
          · exact epochFloor_snoc h1 x ε' τs D (Hfl ε' τs ms D hEs) (fun h' => absurd h' hε)
        iapply (BigSepL.bigSepL_snoc (PROP := IProp GF)).2
        iframe Hl
        iframe Ha Hpl
        ipureintro; exact hx
      ipureintro
      refine sealOk_snoc _ h1 x Hslf (fun hk => ?_)
      rw [if_neg hk] at Hnone; exact Hnone
    ipureintro; exact HSlH
  imodintro
  iframe Hxh Hm Hlb

/-- **An entry appended to the lease `id`'s history** `h` (whose lower bound `h0` the caller holds), under the
write lock: the entry's bound is its anchor's (`entryOk`), the anchor a reading of this boot, its payload; it is at
least the last entry of its epoch unless it is a grant, which starts a new segment, and keeps the epoch's floor
(`hok`, over `h`); and a seal of its epoch, the last
entry of `h` in that epoch, which the clock has passed, is refuted (`Hns`; only for an entry that is not a grant: a
grant starts a new segment, which no seal covers yet, ruling 2 of #90 7522595641). The caller gets the new lower bound and
`h0 <+: h`. (Over the append core, `xhist_append_core`.) -/
theorem lessorTime_append (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (h0 : List XEntry)
    (x : XEntry) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hx : entryOk x)
    (hok : ∀ h : List XEntry, h0 <+: h → (x.kind ≠ .grant → ∀ y, lastInEpoch h x.ep = some y → y.E ≤ x.E) ∧
      (∀ (τs : Rat) (D : Int), epochFloor h x.ep τs D → epochFloor (h ++ [x]) x.ep τs D)) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMu γl M dc 1 ∗ xhistLb γl id h0 ∗ xAnchor x.a ∗ xPayload γl id x ∗
      (∀ (h : List XEntry) (sx : XEntry), ⌜h0 <+: h⌝ -∗ ⌜x.kind ≠ .grant⌝ -∗ ⌜lastInEpoch h x.ep = some sx⌝ -∗
        xClockPast sx.m -∗ False) ⊢
      |={E}=> lessorTimeMu γl M dc 1 ∗ ∃ h : List XEntry, ⌜h0 <+: h⌝ ∗ xhistLb γl id (h ++ [x]) := by
  unfold lessorTimeMu xhistLb
  iintro ⟨#Hri, ⟨%γt, %ε, %X, %H, #Hp, Hep, HX, %HXM, Hxh, Hhs⟩,
    ⟨%γt0, %γh, #Hp0, #He0, #Hlb0⟩, #Ha, #Hpl, Hns⟩
  ihave %Eγ0 := lessorPinT_agree γl γt γt0 $$ [$Hp $Hp0]
  subst Eγ0
  ihave %hid := ghost_map_lookup $$ Hxh He0
  icases (BigSepM.bigSepM_delete
    (Φ := fun i x => xhistMu (GF := GF) γt.xh (fun _ => True) i x 1) hid).1 $$ Hhs
    with ⟨Hb, Hhs⟩
  iunfold xhistMu at Hb
  icases Hb with ⟨-, %h1, Hm, -⟩
  ihave %Hpre := mono_list_auth_lb_valid γh _ h1 h0 $$ Hm Hlb0
  obtain ⟨-, Hpre⟩ := Hpre
  obtain ⟨hgrow, hfloor⟩ := hok h1 Hpre
  imod (xhist_append_core γl γt H id γh h1 x E hE hid) $$ [$Hri $Hp $Hxh $Hm Hns] with ⟨Hxh, Hm, #Hlb⟩
  · isplitl []
    · iintro Hl
      iframe Hl Ha Hpl
      ipureintro; exact ⟨hx, hgrow, hfloor⟩
    iintro %sx %hk %hs %_ Hcp
    iapply Hns $$ %h1 %sx %Hpre %hk %hs Hcp
  imodintro
  isplitl [Hep HX Hxh Hhs Hm]
  · iexists γt, ε, X, H
    iframe Hp Hep HX Hxh
    isplitr
    · ipureintro; exact HXM
    iapply (BigSepM.bigSepM_delete
      (Φ := fun i x => xhistMu (GF := GF) γt.xh (fun _ => True) i x 1) hid).2
    iframe Hhs
    iunfold xhistMu
    iframe He0
    iexists h1 ++ [x]
    iframe Hm
  iexists h1
  isplitr
  · ipureintro; exact Hpre
  iexists γt, γh; iframe Hp He0 Hlb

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
