/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M2; branch `robust-scaffold-data3/2026-12-09`, not for landing).** The data component's crash
law (`dataBodyCrashAt`, `DataRep.lean`) by sub-state: `first` from the directories' claims in route (A)'s shape
(`dataClA`, the route-(A) variant of `DataLeftCrash.lean`'s `dataLeft0_crashG`), the `db` row's crash keeping its data
(`dbKeepF_crashD`) and the snapshot directory's crash law (`snapDir_crash_law_holds`, its invariant read from the pinned
handle). Defs tier.

**Sorries**: listed in `robust/SCAFFOLD.md`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DataLeftCrash

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

/-! ## The crash outcomes of `first` (pure) -/

section pure
variable [GooseExts]

/-- A crash that loses `db`: an outcome at rest whose `db` reads as `∅`. -/
theorem first_out_gone {d : DataAbs} {Dd : backend.Data} (_h1 : dataFirstTie d Dd)
    (hz : d.db.getD ∅ = ∅ ∨ d.pend = some ∅) :
    ∃ d', dataAbsCrash d d' ∧ d'.pend = none ∧ d'.db.getD ∅ = ∅ ∧ d'.snaps = d.snaps := by
  by_cases hpe : d.pend = some ∅
  · exact ⟨{ d with db := some ∅, pend := none }, .inr ⟨∅, hpe, rfl⟩, rfl, rfl, rfl⟩
  · exact ⟨{ d with pend := none }, .inl rfl, rfl, hz.resolve_right hpe, rfl⟩

/-- A crash that keeps `db`: an outcome at rest at the row's data. -/
theorem first_out_kept {d : DataAbs} {Dd : backend.Data} (h1 : dataFirstTie d Dd) :
    ∃ d', dataAbsCrash d d' ∧ d'.pend = none ∧ d'.db.getD ∅ = Dd ∧ d'.snaps = d.snaps :=
  ⟨{ d with pend := none }, .inl rfl, rfl, h1.1, rfl⟩

theorem namesOf_cur_mem (V : Hist) (j : Ino) (N : NameSet) (b : GoString) (hb : N.Mem b) :
    (namesOf V j N).cur !! b = V.now.entry j b := by
  unfold namesOf
  simp only
  rw [restrictN_lookup _ _ _ hb, entsOf_lookup]

theorem namesOf_except_cur' (V : Hist) (j : Ino) (b : GoString) :
    (namesOf V j (.except [])).cur !! b = V.now.entry j b :=
  namesOf_cur_mem V j _ b (by simp [NameSet.Mem])

theorem snapDBName_ne_db (i : w64) : snap.snapDBName i ≠ go!"db" := by
  intro h
  have := congrArg List.length h
  rw [bootSnap.snapDBName_length] at this
  simp at this

end pure

/-! ## Route (A)'s claims of a first start -/

section claimsA
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The halves of a first start's claims, route (A)** (`dataCl` with, on the snapshot directory, only `db`). -/
def dataClA (jd : Ino) (cd : DirCl) : DataSub → List (Claim × DFrac)
  | none => dirClL jd cd
  | some (jm, cm, none) => dirClL jd cd ++ dirClL jm cm
  | some (jm, cm, some (js, hs)) => dirClL jd cd ++ dirClL jm cm ++
      [((js, .only [go!"db"], hs), DFrac.own (1 : Qp).half)]

theorem dataClA_hs (jd : Ino) (cd : DirCl) (ms : DataSub) :
    ((dataClA jd cd ms).map (·.1)).map (·.2.2) = dataHs cd ms := by
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;>
    (simp only [dataClA, dataHs, List.map_append, dirClL_hs]; try rfl)

theorem dirCl_own_half (L : GooseLocalGS GF) (j : Ino) (c : DirCl) :
    DirCl.own (hG := ⟨G, L⟩) j 1 c ⊢ DirCl.own (hG := ⟨G, L⟩) j (1 : Qp).half c := by
  cases c with
  | whole h =>
    unfold DirCl.own DirCl.claims
    iintro H
    ihave H := BigSepL.bigSepL_singleton.1 $$ H
    iapply BigSepL.bigSepL_singleton.2
    icases osNames_halves (hG := ⟨G, L⟩) j _ h $$ H with ⟨H1, -⟩
    iexact H1
  | split x h1 h2 =>
    unfold DirCl.own DirCl.claims
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H⟩
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H2, -⟩
    icases osNames_halves (hG := ⟨G, L⟩) j _ h1 $$ H1 with ⟨H1, -⟩
    icases osNames_halves (hG := ⟨G, L⟩) j _ h2 $$ H2 with ⟨H2, -⟩
    iapply BigSepL.bigSepL_cons.2
    iframe H1
    iapply BigSepL.bigSepL_cons.2
    iframe H2
    iapply BigSepL.bigSepL_nil.2; iempintro

theorem dataClA_claims (L : GooseLocalGS GF) (jd : Ino) (cd : DirCl) (ms : DataSub) :
    DirCl.own (hG := ⟨G, L⟩) jd 1 cd ∗ dataSubRowA (hG := ⟨G, L⟩) false 1 ms ⊢
      osClaims L (dataClA jd cd ms) := by
  iintro ⟨H1, H2⟩
  ihave H1 := dirCl_own_half L jd cd $$ H1
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
  · unfold dataClA
    iapply dirClL_claims; iexact H1
  · unfold dataClA dataSubRowA
    ihave H2 := dirCl_own_half L jm cm $$ H2
    iapply (osClaims_append L _ _).2
    isplitl [H1]
    · iapply dirClL_claims; iexact H1
    · iapply dirClL_claims; iexact H2
  · unfold dataClA dataSubRowA
    simp only [ite_false, Bool.false_eq_true]
    icases H2 with ⟨H2, H3⟩
    ihave H2 := dirCl_own_half L jm cm $$ H2
    icases osNames_halves (hG := ⟨G, L⟩) js _ hs $$ H3 with ⟨H3, -⟩
    iapply (osClaims_append L _ _).2
    isplitl [H1 H2]
    · iapply (osClaims_append L _ _).2
      isplitl [H1]
      · iapply dirClL_claims; iexact H1
      · iapply dirClL_claims; iexact H2
    · unfold osClaims
      iapply BigSepL.bigSepL_cons.2
      iframe H3
      iapply BigSepL.bigSepL_nil.2; iempintro

end claimsA

/-! ## The crash law, by sub-state -/

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The fresh carry** from the body's lifecycle half, the floor at `0` and the images' data, at a crash outcome. -/
theorem dataCarry_fresh (L L' : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) {d d' : DataAbs} {b : DbFresh}
    (hc : dataAbsCrash d d') (hft : freshTie cl.C d b) (hsn : d'.snaps = d.snaps) :
    (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
     iprop(dataFresh c.γf (1 : Qp).half b ∗ monoNatAuthOwn c.γix 1 0 ∗ dataSnapsC c d)) ⊢
      dataCarry L' c cl false d' := by
  unfold dataCarry dataSnapsC dataFresh snapSaved
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro ⟨Hf, Hx, Hs⟩
  obtain ⟨b', hb', hk⟩ := freshTie_crashK hft hc
  isplitl [Hf]
  · iexists b; isplitl [Hf]
    · iexact Hf
    ipureintro; exact ⟨b', hb', hk⟩
  isplitl [Hx]
  · iexists 0; isplitl [Hx]
    · iexact Hx
    ipureintro; intro D _; exact Nat.zero_le _
  rw [hsn]; iexact Hs

/-- `first`: route (A)'s claims (`crashRest_region'` over `dataClA`, the probes' files `touch_crash`), the `db` row
(`dbKeepF_crashD`) and, once `member/snap` is made, the snapshot directory's invariant (`snapDir_crash_law_holds`, from
the handle `γps` pins). -/
theorem dataBody_crash_first : dataBodyCrashAt (GF := GF) (G := G) .first := by
  intro Q L L' D tt V' Js c cl g d hQ hfs hV2 hw hJs hlk hD
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  simp only [dataBodyAt]
  iintro Hr #Hcr Hc1 Hc2 Hc3 HJs Hkept Hsn #HH Hb
  icases Hb with ⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %htie, Hfr, Hix, Hdirs, Hdb, Hsnaps, -, -⟩
  obtain ⟨hft, hgone, hfrt⟩ := htie
  iunfold dataDirs at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsub, #Hlb, -⟩
  obtain ⟨hrd, -, -, -, hH⟩ := hdirs
  iunfold dataH at HH
  icases HH with ⟨#Hsi, #Hreg⟩
  ihave Hcl := dataClA_claims (atCtxD L) jd cd ms $$ [Hcd Hsub]
  · iframe Hcd Hsub
  imod crashRest_region' Q (atCtxD L) (atCtxD L') D tt V' c.R (dataClA jd cd ms) n ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, hK2, hK3⟩ := hRC
  have hKc : ∀ cc ∈ dataHs cd ms, ∀ y e E, (y, e, E) ∈ cc.ents → y < n → K y := fun cc hc y x X hy hlt => by
    rw [← dataClA_hs jd cd ms] at hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    exact hK2 c0 hc0 y x X hy hlt
  have hP := hH K hKc
  have hG0 := hgone K hKc
  have eD : ∀ b, V'.now.entry jd b = cd.val jd K b :=
    dirClL_val V'.now.entry jd cd K _ (fun x hx => by
      rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp [dataClA, hx]) hK3
  obtain ⟨hn1, ht1, hm1⟩ := hP
  obtain ⟨hjd, hJm⟩ := hJs jd hrd
  icases bigSepL_take hjd $$ HJs with ⟨Hjd, HJs⟩
  icases touch_crash Q (atCtxD L) (atCtxD L') D tt V' jd (namesOf V' jd (.except [])) (namesOf_except_cur' V' jd _)
    (by rw [eD]; exact ht1) (fun i hi => hD jd hrd i hi jd _ .refl) $$ Hr with ⟨%D1, %hD1, Ht1, Hr⟩
  have hnI : namesIn (namesOf V' jd (.except [])) [go!".touch", go!"member"] := by
    intro b hb; rw [namesOf_except_cur', eD] at hb; exact hn1 b hb
  rcases hm1 with ⟨hmn, hbl⟩ | ⟨jm, cm, ss, rfl, hmem, hn2, ht2, hs2⟩
  · -- `member` lost: `db` gone
    have hz := hG0 (by
      rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp only [dataDbGoneK]
      exact .inl (by rw [hmn]; simp))
    obtain ⟨d', hc, hp', hz', hsn⟩ := first_out_gone hft hz
    ihave HsC := dataSnapsB_carry (hG := ⟨G, atCtxD L⟩) c g (DataSub.snapMade ms) d $$ Hsnaps
    imodintro
    iexists d', false, D1
    isplitr; · ipureintro; exact hc
    isplitl [Hjd Ht1]
    · unfold dataIdle dataIdleFresh
      simp only [Bool.false_eq_true, ↓reduceIte]
      isplitr; · ipureintro; exact hp'
      iexists jd, namesOf V' jd (.except []), blank
      isplitr; · ipureintro; exact ⟨hrd, namesOf_nil_settled V' hV2 jd _⟩
      iframe Hjd
      isplitr; · ipureintro; exact hnI
      iframe Ht1
      ileft; ipureintro; exact ⟨by rw [namesOf_except_cur', eD]; exact hmn, hbl, hz'⟩
    isplitl [Hfr Hix HsC]
    · iapply dataCarry_fresh L L' c cl hc hfrt hsn
      iframe Hfr Hix HsC
    iexact Hr
  have hem : V'.now.entry jd go!"member" = some (.dir jm) := by rw [eD]; exact hmem
  have hjm : jm ≠ jd := named_ne_root hw hrd hem
  have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl hem
  have eM : ∀ b, V'.now.entry jm b = cm.val jm K b :=
    dirClL_val V'.now.entry jm cm K _ (fun x hx => by
      rcases ss with _ | ⟨js, hs⟩ <;> simp [dataClA, hx]) hK3
  icases bigSepL_take ((List.mem_erase_of_ne hjm).2 (hJm jm hem)) $$ HJs with ⟨Hjm, -⟩
  icases touch_crash Q (atCtxD L) (atCtxD L') (D1 ++ D) tt V' jm (namesOf V' jm (.except []))
    (namesOf_except_cur' V' jm _) (by rw [eM]; exact ht2) (fun i hi => by
      rcases List.mem_append.1 hi with h | h
      · exact file_ne_of_ne hw (hD1 i h) (.inl hjm.symm)
      · exact hD jd hrd i h jm _ tDm) $$ Hr with ⟨%D2, %hD2, Ht2, Hr⟩
  have hnM : namesIn (namesOf V' jm (.except [])) [go!".touch", go!"snap"] := by
    intro b hb; rw [namesOf_except_cur', eM] at hb; exact hn2 b hb
  rcases hs2 with ⟨hsn0, hbl⟩ | ⟨js, hs, rfl, hsnap, hdb3⟩
  · -- `member/snap` lost: `db` gone
    have hz := hG0 (by
      rcases ss with _ | ⟨js, hs⟩ <;> simp only [dataDbGoneK]
      exact .inr (.inl (by rw [hsn0]; simp)))
    obtain ⟨d', hc, hp', hz', hsn⟩ := first_out_gone hft hz
    ihave HsC := dataSnapsB_carry (hG := ⟨G, atCtxD L⟩) c g (DataSub.snapMade (some (jm, cm, ss))) d $$ Hsnaps
    imodintro
    iexists d', false, D2 ++ D1
    isplitr; · ipureintro; exact hc
    isplitl [Hjd Ht1 Hjm Ht2]
    · unfold dataIdle dataIdleFresh
      simp only [Bool.false_eq_true, ↓reduceIte]
      isplitr; · ipureintro; exact hp'
      iexists jd, namesOf V' jd (.except []), blank
      isplitr; · ipureintro; exact ⟨hrd, namesOf_nil_settled V' hV2 jd _⟩
      iframe Hjd
      isplitr; · ipureintro; exact hnI
      iframe Ht1
      iright; iexists jm, namesOf V' jm (.except [])
      isplitr; · ipureintro; exact ⟨by rw [namesOf_except_cur', eD]; exact hmem, namesOf_nil_settled V' hV2 jm _⟩
      iframe Hjm
      unfold dataMemberIdle
      isplitr; · ipureintro; exact hnM
      iframe Ht2
      ileft; ipureintro; exact ⟨by rw [namesOf_except_cur', eM]; exact hsn0, hbl, hz'⟩
    isplitl [Hfr Hix HsC]
    · iapply dataCarry_fresh L L' c cl hc hfrt hsn
      iframe Hfr Hix HsC
    rw [List.append_assoc]; iexact Hr
  -- `member/snap` kept, at `js`
  have hes : V'.now.entry jm go!"snap" = some (.dir js) := by rw [eM]; exact hsnap
  have hjsd : js ≠ jd := named_ne_root hw hrd hes
  have hjsm : js ≠ jm := by
    intro e; rw [e] at hes; exact hjm (hw.2.2.2.2 _ _ _ _ _ hem hes).1.symm
  have tDs : WalFs.TDesc V'.now jd js := .step jm _ js tDm hes
  have hjsc : (js, NameSet.only [go!"db"], hs) ∈ (dataClA jd cd (some (jm, cm, some (js, hs)))).map (·.1) := by
    simp [dataClA]
  have eS : V'.now.entry js go!"db" = hs.valAfter js K go!"db" :=
    hK3 _ hjsc go!"db" (by simp [NameSet.Mem])
  have hKs : ∀ y x X, (y, x, X) ∈ hs.ents → y < n → K y := fun y x X hy hlt => hK2 _ hjsc y x X hy hlt
  have hlkJ := hlk jd jm js hrd hem hes
  have hDdb : ∀ i ∈ D2 ++ (D1 ++ D), V'.now.entry js go!"db" ≠ some (.file i) := by
    intro i hi
    rcases List.mem_append.1 hi with h | h
    · exact file_ne_of_ne hw (hD2 i h) (.inl hjsm.symm)
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD1 i h) (.inl hjsd.symm)
    · exact hD jd hrd i h js _ tDs
  -- the new generation's claims on `member/snap`
  iunfold dataSnapNew at Hsn
  icases Hsn with (%hno | ⟨%J, %hJ, Hraw, Hslots, HdbN⟩)
  · iexfalso; ipureintro; exact hno js hlkJ
  rw [hlkJ] at hJ
  simp only [Option.some.injEq, Node.dir.injEq] at hJ
  subst hJ
  -- the snapshot directory's handle, out of the registry
  isimp only [dataSnapsB, DataSub.snapMade, ↓reduceIte] at Hsnaps
  icases Hsnaps with ⟨%γk, #Hpin, Htok, HsC⟩
  ihave Hsh : iprop(|={⊤}=> snapHandle (hG := ⟨G, atCtxD L⟩) c cl γk) $$ [Hc1]
  · iinv Hreg with Hrb Hclose
    imod lc_fupd_elim_later $$ Hc1 Hrb with Hrb
    iunfold dataHB at Hrb
    icases Hrb with ⟨Hps, Hpr, Hpk⟩
    iunfold pinSlot at Hps
    icases Hps with (Hn | ⟨%x, #Hpx, #Hsx⟩)
    · iexfalso
      iunfold dataPin at Hpin
      iunfold dataPinNone at Hn
      icases dghostVar_agree g.γps _ _ _ _ $$ Hpin Hn with %h
      cases h
    · iunfold dataPin at Hpin Hpx
      icases dghostVar_agree g.γps _ _ _ _ $$ Hpin Hpx with %h
      obtain rfl := Option.some.inj h
      imod Hclose $$ [Hpr Hpk] with -
      · inext
        iunfold dataHB
        iframe Hpr Hpk
        iunfold pinSlot
        iright; iexists γk
        iunfold dataPin
        iframe Hpx Hsx
      imodintro; iexact Hsx
  imod Hsh with #Hsh
  -- the `db` row
  isimp only [dataDbFirst] at Hdb
  icases Hdb with ⟨-, Hdbk, -⟩
  ihave Hdbs : iprop(|={⊤}=> ∃ (D3 : List Ino) (d' : DataAbs),
      ⌜dataAbsCrash d d' ∧ d'.pend = none ∧ d'.snaps = d.snaps ∧
        ∀ x ∈ D3, V'.now.entry js go!"db" = some (.file x)⌝ ∗
      dataSnapDbIdle L' (namesOf V' js (.only [go!"db"])) blank d'.db ∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D3 ++ (D2 ++ (D1 ++ D))) tt V')
      $$ [Hdbk Hr]
  · rcases hdb3 with h0 | ⟨i, hi'⟩
    · have hz := hG0 (by simp only [dataDbGoneK]; exact .inr (.inr h0))
      obtain ⟨d', hc, hp', hz', hsn⟩ := first_out_gone hft hz
      imodintro
      iexists [], d'
      isplitr; · ipureintro; exact ⟨hc, hp', hsn, fun x hx => by cases hx⟩
      isplitr
      · unfold dataSnapDbIdle; ileft; ipureintro
        exact ⟨by rw [namesOf_cur_mem V' js _ _ (by simp [NameSet.Mem]), eS]; exact h0, hz'⟩
      rw [List.nil_append]; iexact Hr
    · have hent : V'.now.entry js go!"db" = some (.file i) := by rw [eS]; exact hi'
      icases dbKeepF_crashD Q (atCtxD L) (atCtxD L') (D2 ++ (D1 ++ D)) tt V' js hs n blank Dd K i hKs hent hi'
          (fun hm => hDdb i hm hent) $$ Hr Hdbk with ⟨Hdbl, Hr⟩
      obtain ⟨d', hc, hp', hdd, hsn⟩ := first_out_kept hft
      imodintro
      iexists [i], d'
      isplitr; · ipureintro; exact ⟨hc, hp', hsn, fun x hx => by rw [List.mem_singleton.1 hx]; exact hent⟩
      isplitl [Hdbl]
      · unfold dataSnapDbIdle; iright; iexists i
        isplitr; · ipureintro; rw [namesOf_cur_mem V' js _ _ (by simp [NameSet.Mem])]; exact hent
        rw [hdd]; iexact Hdbl
      rw [List.singleton_append]; iexact Hr
  imod Hdbs with ⟨%D3, %d', %hd', Hsdb, Hr⟩
  obtain ⟨hc, hp', hsn, hD3⟩ := hd'
  -- the snapshot directory's crash
  have hDs : ∀ x ∈ D3 ++ (D2 ++ (D1 ++ D)), ∀ i, V'.now.entry js (snap.snapDBName i) ≠ some (.file x) := by
    intro x hx i
    rcases List.mem_append.1 hx with h | h
    · exact file_ne_of_ne hw (hD3 x h) (.inr (snapDBName_ne_db i).symm)
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD2 x h) (.inl hjsm.symm)
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD1 x h) (.inl hjsd.symm)
    · exact hD jd hrd x h js _ tDs
  have hDt : ∀ x ∈ D3 ++ (D2 ++ (D1 ++ D)), V'.now.entry js go!".touch" ≠ some (.file x) := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact file_ne_of_ne hw (hD3 x h) (.inr (by decide))
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD2 x h) (.inl hjsm.symm)
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD1 x h) (.inl hjsd.symm)
    · exact hD jd hrd x h js _ tDs
  ihave Hkeep : iprop(snapDirKeep (hG := ⟨G, atCtxD L⟩) (config.snapDirOf c.dd) c.γd
      (dataImg (hG := ⟨G, atCtxD L⟩) c cl) cl.RmC) $$ [Htok]
  · iunfold snapHandle at Hsh
    icases Hsh with ⟨%γl, %γh, #Hinv⟩
    iunfold snapDirKeep
    iexists γk, γl, γh
    iframe Hinv Htok
  ihave Hsr : iprop(osSharedInv (L := atCtxD L) c.R ∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D3 ++ (D2 ++ (D1 ++ D))) tt V')
      $$ [Hr]
  · iframe Hsi Hr
  imod snapCrash.snapDir_crash_law_holds L L' ⟨Sf, okc, hasc, nec⟩ ⟨Sf, okc, hasc, nec⟩ Q tt V' _ c.R js
      (config.snapDirOf c.dd) c.γd (dataImg (hG := ⟨G, atCtxD L⟩) c cl) (dataImg (hG := ⟨G, atCtxD L'⟩) c cl)
      cl.RmC cl.RmC hcx hcx hV2 hlkJ hDs hDt $$ Hc2 Hkeep Hcr [] [] Hkept Hsr Hraw Hslots
      with ⟨%D4, Hkeep', -, Hr⟩
  · iintro !> %j H; iexact H
  · iintro !> %j %Dt H; unfold dataImg; iexact H
  imodintro
  iexists d', false, D4 ++ (D3 ++ (D2 ++ D1))
  isplitr; · ipureintro; exact hc
  isplitl [Hjd Ht1 Hjm Ht2 HdbN Hsdb Hkeep']
  · unfold dataIdle dataIdleFresh
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr; · ipureintro; exact hp'
    iexists jd, namesOf V' jd (.except []), blank
    isplitr; · ipureintro; exact ⟨hrd, namesOf_nil_settled V' hV2 jd _⟩
    iframe Hjd
    isplitr; · ipureintro; exact hnI
    iframe Ht1
    iright; iexists jm, namesOf V' jm (.except [])
    isplitr; · ipureintro; exact ⟨by rw [namesOf_except_cur', eD]; exact hmem, namesOf_nil_settled V' hV2 jm _⟩
    iframe Hjm
    unfold dataMemberIdle
    isplitr; · ipureintro; exact hnM
    iframe Ht2
    iright; iexists js, namesOf V' js (.only [go!"db"])
    isplitr; · ipureintro; exact ⟨by rw [namesOf_except_cur', eM]; exact hsnap, namesOf_nil_settled V' hV2 js _⟩
    iframe HdbN Hsdb Hkeep'
  isplitl [Hfr Hix HsC]
  · iapply dataCarry_fresh L L' c cl hc hfrt hsn
    iframe Hfr Hix
    iunfold dataSnapsC; ileft; iexact HsC
  simp only [List.append_assoc]; iexact Hr

/-- `opened`: the crash-mode open's record (`bkRecTok_crash`, the record from `recHandle` at the pinned `(i0, D)`, the
token `g.γo` and the two credits in the body): hF0e's content (`memberFirstCrashF0e.law`) under route (A). -/
theorem dataBody_crash_opened : dataBodyCrashAt (GF := GF) (G := G) .opened := by
  sorry

/-- `moved`: the backend keep's crash over `cmtInvKc` (`bkHandle` at the pinned `(γt, i0)`), the name `db`
(`dataDbName`), the spine. -/
theorem dataBody_crash_moved : dataBodyCrashAt (GF := GF) (G := G) .moved := by
  sorry

/-- `run o`: as `moved` at `o = true`; at `o = false` the closed file (`fileHoldsMDurS_crash`). -/
theorem dataBody_crash_run (o : Bool) : dataBodyCrashAt (GF := GF) (G := G) (.run o) := by
  sorry

/-- **The body's crash law** (`dataStore_crash`'s core, private), by sub-state. -/
theorem dataBody_crash (ph : DataPh) : dataBodyCrashAt (GF := GF) (G := G) ph := by
  cases ph with
  | first => exact dataBody_crash_first
  | opened => exact dataBody_crash_opened
  | moved => exact dataBody_crash_moved
  | run o => exact dataBody_crash_run o

end crash

end Robust
end EtcdGrove
end Perennial
