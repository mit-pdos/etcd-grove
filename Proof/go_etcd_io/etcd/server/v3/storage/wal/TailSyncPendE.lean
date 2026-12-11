/- Lean-first (no Rocq counterpart).

# The fdatasync of a lent tail `ZeroToEnd` left partway: the invariant's update (unit `synclent`)

`Close` of a failed `ReadAll`'s handle (`WAL.Close.spec` (state `failed`)) syncs the tail `ZeroToEnd` left
(`walTailPE`, `WAL.sync.specLentE`): lent by the token of kind `false`, its bytes from `wr` on a torn
frame's with a zero length word, a resize window maybe open. Its fdatasync keeps the tail lent, the
layout replaced by `syncLay_anyE`'s (F-Z or `TailPend`, `TailSyncLayP.lean`), and the token's recorded
`|old|` replaced by the new layout's (`walLentRes_relend`): `syncLayP`'s `old` is the synced tail's
length, and the token is not turned into the key (no F-Z). `Close` then puts the tail back by the token
(`walInv_untailLent`, over `walInvBody_untailL`).

* `walLentRes_relend`: a lent tail's layout replaced, F-Z or `TailPend`, the token's `|old|` with it;
* `walTailsRes_cutPE`: `walTailsRes_cutP` with the token kept (`walLentRes_relend`), F-Z or `TailPend`;
* `walInvBody_syncPE`: `walInvBody_syncP` from the reader's stop on the handle's values at `wr`
  (`PendStop`; until P6 item 2 the zero length word there) in place of its zeros from `wr` on, the token
  kept;
* `walInv_untailLent`: `walInv_untailPend` for a token of kind `false`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailSyncPend
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailSyncLayP
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.UnregLent
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateSteps

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
  [W : WalGS GF]
variable {tt : TornTag → GoString → Prop}

/-- **A lent tail's layout replaced, F-Z or `TailPend`, the token's `|old|` with it** (the fdatasync of a
tail `ZeroToEnd` left partway: `syncLayP` changes `old`'s length). -/
theorem walLentRes_relend (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) (k : Nat) (p : Bool) (t : List WalRec) (lay' : WalLay) (hz : TailZeros lay' ∨ TailPend lay')
    (ht : lay'.tgt = t) (hpre : PreMono Ls (<[dir := lay']> Ls)) :
    ⊢ walLentTokT (W := W) dir γ k p t -∗ walLentRes (W := W) T Ls tt ==∗
      walLentTokT (W := W) dir γ lay'.old.length p t ∗ walLentRes (W := W) T (<[dir := lay']> Ls) tt := by
  unfold walLentRes
  iintro Hl ⟨%M, Ha, %HZ, %HI, Htr, Hpr, Hm⟩
  icases walLentTokT_open $$ Hl with ⟨%b, Hl⟩
  icases walLentTok_lookup M dir γ k p b t $$ Ha Hl with %hM
  ihave ⟨⟨%hx, Hk⟩, Hm⟩ := (BigSepM.bigSepM_delete (Φ := fun (dir : GoString) (x : LentE) =>
    iprop(⌜LentOkT T Ls dir x⌝ ∗ walTailKey (W := W) dir x.1)) hM).1 $$ Hm
  imod walLentTok_delete M dir γ k p b t $$ Ha Hl with Ha
  have hM0 : (GMap.delete dir M) !! dir = none := GMap.lookup_delete_eq _ _
  imod walLentTok_insert (GMap.delete dir M) dir γ lay'.old.length p b t hM0 $$ Ha with ⟨Ha, Hl⟩
  imodintro
  ihave Hl := walLentTokT_close (W := W) _ _ _ _ b t $$ Hl
  iframe Hl
  iexists _
  iframe Ha
  isplitr
  · ipureintro
    intro d la hT hla hnp
    by_cases e : d = dir
    · subst e; rw [GMap.lookup_insert] at hla; cases hla
      rcases hz with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by rw [GMap.lookup_insert]; simp, h⟩
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hla
      have e1 : (<[dir := (γ, lay'.old.length, p, b, t)]> (GMap.delete dir M)) !! d = M !! d := by
        rw [GMap.lookup_insert_ne _ _ (Ne.symm e), GMap.lookup_delete_ne _ (Ne.symm e)]
      exact zerosOr_congr e1 (HZ d la hT hla (fun x hx => hnp x (by rw [e1]; exact hx)))
  isplitr
  · ipureintro; exact HI.insert (hz.elim TailZ0.of_zeros TailZ0.of_pend)
  isplitl [Htr]
  · iapply walTornRes_reg _ _ _ _ (fun S hr _ => hr.upd dir (fun _ _ => rfl)
      (fun d e => by rw [GMap.lookup_insert_ne _ _ (Ne.symm e), GMap.lookup_delete_ne _ (Ne.symm e)])
      (fun hh => ⟨fun hd => (hh.1 hd).imp id (fun ⟨γ0, k0, t0, h0⟩ => by
        rw [hM] at h0; cases h0; exact ⟨γ, lay'.old.length, t, GMap.lookup_insert _ _ _⟩),
        fun γ' k' t' h' => by
          rw [GMap.lookup_insert] at h'
          simp only [Option.some.injEq, Prod.mk.injEq] at h'
          obtain ⟨-, -, rfl, rfl, -⟩ := h'
          exact hh.2 _ _ _ hM⟩)) $$ Htr
  isplitl [Hpr]
  · iapply walPreRes_mono Ls _ hpre $$ Hpr
  iapply (BigSepM.bigSepM_insert (Φ := fun (d : GoString) (x : LentE) =>
    iprop(⌜LentOkT T (<[dir := lay']> Ls) d x⌝ ∗ walTailKey (W := W) d x.1)) hM0).2
  isplitl [Hk]
  · iframe Hk
    ipureintro
    exact ⟨⟨hx.1.1, lay', GMap.lookup_insert _ _ _, rfl, fun _ => hz⟩,
      fun la hla => by rw [GMap.lookup_insert] at hla; cases hla; exact ht⟩
  iapply BigSepM.bigSepM_mono (fun {k' x} hk => ?_) $$ Hm
  iintro ⟨%hx', Hk⟩
  iframe Hk
  ipureintro
  have e : k' ≠ dir := by
    change GMap.delete dir M !! k' = some x at hk; rintro rfl; rw [GMap.lookup_delete_eq] at hk; cases hk
  obtain ⟨⟨hT, la, hla, hlen⟩, htg⟩ := hx'
  exact ⟨⟨hT, la, by rw [GMap.lookup_insert_ne _ _ (Ne.symm e)]; exact hla, hlen⟩, LentTgt.insert_ne e htg⟩

/-- **The tail record of `dir`, its other half, by the lent token, the token kept** (`walTailsRes_cutP`
with `walLentRes_relend`: the new layout F-Z or `TailPend`). -/
theorem walTailsRes_cutPE (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (F : GMap Ino SegFl) (dir : GoString) (γ : GName) (k : Nat) (p : Bool) (t : List WalRec) (tg : TailG) :
    ⊢ walTailsRes (W := W) C Mr s Ls F -∗ walLentTokT (W := W) dir γ k p t -∗ tailVar (W := W) γ tg -∗
      ∃ (d : WalDur) (lay : WalLay) (g0 : SegG),
        ⌜s.wal !! dir = some d ∧ Ls !! dir = some lay ∧ lay.segs.getLast? = some g0 ∧
          tg = tailG d lay g0.ino (F !! g0.ino) ∧ (TailZeros lay ∨ TailPend lay) ∧ lay.tgt = t⌝ ∗
        tailVar (W := W) γ tg ∗
        ((∀ (lay' : WalLay) (g : SegG) (F' : GMap Ino SegFl),
          ⌜lay'.segs.getLast? = some g ∧ (TailZeros lay' ∨ TailPend lay') ∧ TailBound C Mr d lay' ∧
            (∀ k la, k ≠ dir → Ls !! k = some la → ∀ g' ∈ la.segs, F' !! g'.ino = F !! g'.ino) ∧
            (∀ i, F' !! i ≠ none → i = g.ino ∨ (F !! i ≠ none ∧ i ≠ g0.ino)) ∧
            tailG d lay' g.ino (F' !! g.ino) = tg ∧
            (p = true → TailTorn C Mr d lay → TornHandle C Mr d lay →
              TailTorn C Mr d lay' ∧ TornHandle C Mr d lay') ∧
            (p = true → TailHard C Mr d lay → ¬ TailTorn C Mr d lay → HardHandle C Mr d lay → False) ∧
            (TailZeros lay → TailZeros lay') ∧
            lay'.tgt = lay.tgt ∧ (TailZeros lay' ∨ lay'.pre = lay.pre)⌝ ==∗
          walLentTokT (W := W) dir γ lay'.old.length p t ∗
            walTailsRes (W := W) C Mr s (<[dir := lay']> Ls) F') ∧
         (walTailsRes (W := W) C Mr s Ls F ∗ walLentTokT (W := W) dir γ k p t)) := by
  letI := walAllG (W := W)
  unfold walTailsRes tailVar
  iintro ⟨%T, HTa, %HTo, %HTi, HTm, HL⟩ Hk Hv
  icases walLentRes_lookupT T Ls dir γ k p t $$ Hk HL with ⟨%hx, Hk, HL⟩
  have HT : T !! dir = some γ := hx.1.1
  ihave ⟨Hent, HTm⟩ := (BigSepM.bigSepM_delete (Φ := fun (dir : GoString) (γ : GName) =>
    iprop(∃ (d : WalDur) (lay : WalLay) (g : SegG),
      ⌜s.wal !! dir = some d ∧ Ls !! dir = some lay ∧ lay.segs.getLast? = some g ∧ TailZ0 lay ∧
        TailBound C Mr d lay⌝ ∗
      ghostVar γ (1 : Qp).half (tailG d lay g.ino (F !! g.ino)))) HT).1 $$ HTm
  icases Hent with ⟨%d, %lay, %g0, %hp, Hv'⟩
  obtain ⟨hd, hl, hg, hz0, hB⟩ := hp
  icases ghostVar_agree _ _ _ _ _ $$ Hv Hv' with %Htg
  iexists d, lay, g0
  isplitr
  · ipureintro
    refine ⟨hd, hl, hg, Htg, ?_, hx.2.1 lay hl⟩
    cases p
    · exact hx.2.2 rfl lay hl
    · obtain ⟨-, la, hla, -, h⟩ := hx.1; rw [hl] at hla; cases hla; exact h rfl
  iframe Hv
  isplit
  · iintro %lay' %g %F' %hp'
    obtain ⟨hg', hZ, hB', hF, hFo, he, hTT, hHT, hCZ, hLt, hLp⟩ := hp'
    have hPM : PreMono Ls (<[dir := lay']> Ls) := by
      rcases hLp with hz' | hp'
      · exact preMono_insert_nt (oldTgt_zeros hz')
      · exact preMono_insert_same hl hCZ hLt hp'
    -- `dir` is not torn by the kind-`false` token (`TornReg`); by a kind-`true` one (Repair) it stays
    -- torn (`hTT`)
    ihave ⟨Hk, HL⟩ : walLentTokT (W := W) dir γ k p t ∗
        walLentRes (W := W) T Ls (tcIf (fun d => d ≠ dir ∨ p = true) (tornClean C Mr s Ls)) $$ [Hk HL]
    · cases p
      · iapply walLentRes_tt_lentT (W := W) dir γ k t (by rw [HT]; simp) _
          (fun kk hkk d h1 h2 => (tcIf_bad hkk).2 ⟨Or.inl h1, h2⟩) $$ Hk HL
      · iframe Hk
        iapply walLentRes_tt (W := W) (tcIf (fun d => d ≠ dir ∨ true = true) (tornClean C Mr s Ls))
          (fun k hk d h => (tcIf_bad hk).2 ⟨Or.inr rfl, h⟩) $$ HL
    imod walLentRes_relend T Ls dir γ k p t lay' hZ (by rw [hLt]; exact hx.2.1 lay hl) hPM $$ Hk HL with ⟨Hk, HL⟩
    ihave HL := walLentRes_tt (W := W) (tornClean C Mr s (<[dir := lay']> Ls))
      (fun kk hkk d' h0 => by
        rw [tcIf_bad hkk] at h0
        obtain ⟨hor, ht⟩ := h0
        by_cases e : d' = dir
        · subst e
          have hp := hor.resolve_left (fun h => h rfl)
          cases kk
          · obtain ⟨x, la, h1, h2, h3, h4⟩ := ht
            rw [hl] at h2; cases h2
            rw [hd] at h1; cases h1
            obtain ⟨h5, h6⟩ := hTT hp h3 h4
            exact ⟨_, lay', hd, GMap.lookup_insert _ _ _, h5, h6⟩
          · obtain ⟨x, la, h1, h2, h3, h4, h5⟩ := ht
            rw [hl] at h2; cases h2
            rw [hd] at h1; cases h1
            exact (hHT hp h3 h4 h5).elim
          · exact absurd rfl hkk
        · exact tornClean_of_eq rfl (GMap.lookup_insert_ne _ _ (Ne.symm e)) kk ht)
      (cleanZ_ne (fun d e => GMap.lookup_insert_ne _ _ (Ne.symm e)) (fun h => by
        obtain ⟨la, hla, hz⟩ := h; rw [hl] at hla; cases hla
        exact ⟨lay', GMap.lookup_insert _ _ _, hCZ hz⟩)) $$ HL
    imodintro
    iframe Hk
    iexists T
    iframe HTa HL
    isplitr
    · ipureintro; exact HTo.insert HT hl hg hg' hFo
    isplitr
    · ipureintro
      exact HTi.of_reg dir (fun h => by rw [HT] at h; cases h) (fun _ _ => rfl)
        (fun k hk => GMap.lookup_insert_ne _ _ (Ne.symm hk))
    iapply (BigSepM.bigSepM_delete (Φ := fun (k : GoString) (γ' : GName) =>
      iprop(∃ (d' : WalDur) (la : WalLay) (g' : SegG),
        ⌜s.wal !! k = some d' ∧ (<[dir := lay']> Ls) !! k = some la ∧
          la.segs.getLast? = some g' ∧ TailZ0 la ∧ TailBound C Mr d' la⌝ ∗
        ghostVar γ' (1 : Qp).half (tailG d' la g'.ino (F' !! g'.ino)))) HT).2
    isplitl [Hv']
    · iexists d, lay', g
      rw [he, Htg]
      iframe Hv'
      ipureintro
      exact ⟨hd, GMap.lookup_insert _ _ _, hg', hZ.elim TailZ0.of_zeros TailZ0.of_pend, hB'⟩
    · iapply BigSepM.bigSepM_mono (fun {k γ'} hk => ?_) $$ HTm
      have hne : k ≠ dir := by
        change GMap.delete dir T !! k = some γ' at hk
        rintro rfl; rw [GMap.lookup_delete_eq] at hk; cases hk
      iintro ⟨%d', %lay1, %g', %hp', Hv''⟩
      obtain ⟨hd', hl', hg1, hZ', hB''⟩ := hp'
      have he' : F' !! g'.ino = F !! g'.ino := hF k lay1 hne hl' g' (List.mem_of_getLast? hg1)
      iexists d', lay1, g'
      rw [he']
      iframe Hv''
      ipureintro
      exact ⟨hd', by rw [GMap.lookup_insert_ne _ _ (Ne.symm hne)]; exact hl', hg1, hZ', hB''⟩
  · iframe Hk
    iexists T
    iframe HTa HL
    isplitr
    · ipureintro; exact HTo
    isplitr
    · ipureintro; exact HTi
    iapply (BigSepM.bigSepM_delete (Φ := fun (dir : GoString) (γ : GName) =>
      iprop(∃ (d : WalDur) (lay : WalLay) (g : SegG),
        ⌜s.wal !! dir = some d ∧ Ls !! dir = some lay ∧ lay.segs.getLast? = some g ∧ TailZ0 lay ∧
          TailBound C Mr d lay⌝ ∗
        ghostVar γ (1 : Qp).half (tailG d lay g.ino (F !! g.ino)))) HT).2
    iframe HTm
    iexists d, lay, g0
    iframe Hv'
    ipureintro; exact ⟨hd, hl, hg, hz0, hB⟩

/-- **The fdatasync of a lent tail `ZeroToEnd` left partway on the invariant** (`walInvBody_syncP` from the
handle's zero length word at `wr`, the token kept; see the file header). -/
theorem walInvBody_syncPE (C : WalCodec) (hC : C.Ok) (Mr : WalMarshal) (R : Roots) (jr : Ino)
    (r : GoString) (s : AbsDiskState) (dir : GoString) (γ : GName) (k : Nat) (p : Bool) (t : List WalRec)
    (tg : TailG) :
    ⊢ walInvBody (L := L) (W := W) C Mr R jr r s -∗ walLentTokT (W := W) dir γ k p t -∗
      tailVar (W := W) γ tg -∗ walCutFrag (W := W) none -∗
      ∃ (F : GMap Ino SegFl) (d : WalDur) (lay : WalLay) (pre : List SegG) (g0 : SegG),
        ⌜s.wal !! dir = some d ∧ lay.segs = pre ++ [g0] ∧ tg = tailG d lay g0.ino (F !! g0.ino) ∧
          (∃ ents, WalAbsD C Mr d lay ents) ∧ lay.tgt = t⌝ ∗
        segResF (L := L) F g0 ∗ tailVar (W := W) γ tg ∗ walCutFrag (W := W) none ∗
        ((⌜F !! g0.ino = none ∧ lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length ∧
            (∀ z, g0.om.zf = some z → g0.bs.length ≤ z) ∧
            PendStopW C Mr (g0.bs.map (·.1)) lay.wr
              (WalEnc.chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))) (walTgt t) ∧
            (p = true → ¬ HardRd C (g0.bs.map (·.1)) lay.wr
              (WalEnc.chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))))⌝ -∗
          segRes (L := L) (syncTail g0) ==∗
          walInvBody (L := L) (W := W) C Mr R jr r (walSyncS s dir d) ∗
            walPast (W := W) (walSyncS s dir d) ∗ ∃ k' : Nat, walLentTokB (W := W) dir γ k' p) ∧
        (segResF (L := L) F g0 -∗
          walInvBody (L := L) (W := W) C Mr R jr r s ∗ walLentTokT (W := W) dir γ k p t)) := by
  letI := walAllG (W := W)
  iintro Hb Hk Hv Hcf
  unfold walInvBody
  icases Hb with ⟨%Ls, %cl, %n, %F, Hg, %Har, Hcl, Hn, Hlays, %HW, %HWC, HCR, Htl, %Hab, %HNm, Hpk,
    ⟨%K, %cp, Hdk, Hcp, %Hdko⟩, %HAt, Hnms, %Hbd⟩
  icases walCut_agree cp none $$ Hcp Hcf with %Hcpe
  subst Hcpe
  icases walTailsRes_cutPE C Mr s Ls F dir γ k p t tg $$ Htl Hk Hv with
    ⟨%d, %lay, %g0, %hp, Hv, Htlc⟩
  obtain ⟨hd, hl, hg, htg, hZP, hlt⟩ := hp
  obtain ⟨pre, hs⟩ := List.getLast?_eq_some_iff.1 hg
  obtain ⟨lay1, nm, hj, hl1, hA, hjr, hnm, hc, habs, hcr⟩ := HW.1 dir d hd
  rw [hl] at hl1; cases hl1
  icases (laysResF_del (L := L) F Ls dir lay hl).1 $$ Hlays with ⟨Hsegs, Hrest⟩
  rw [hs]
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hsegs with ⟨Hpre, Hlast⟩
  icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).1 $$ Hlast with Hlast
  iexists F, d, lay, pre, g0
  isplitr
  · ipureintro; exact ⟨hd, hs, htg, ⟨_, habs⟩, hlt⟩
  iframe Hlast Hv Hcf
  isplit; rotate_left
  · -- the step failed: everything back as it was
    iintro Hlast
    icases Htlc with ⟨-, ⟨Htl, Hk⟩⟩
    iframe Hk
    iexists Ls, cl, n, F
    iframe Hg Hcl Hn HCR Hpk Htl
    isplitr
    · ipureintro; exact Har
    isplitl [Hpre Hlast Hrest]
    · iapply (laysResF_del (L := L) F Ls dir lay hl).2
      iframe Hrest
      rw [hs]
      iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
      iframe Hpre
      iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).2
      iexact Hlast
    isplitr
    · ipureintro; exact HW
    isplitr
    · ipureintro; exact HWC
    isplitr
    · ipureintro; exact Hab
    isplitr
    · ipureintro; exact HNm
    isplitl [Hdk Hcp]
    · iexists K, none
      iframe Hdk Hcp
      ipureintro; exact Hdko
    iframe Hnms; ipureintro; exact ⟨HAt, Hbd⟩
  iintro ⟨%hF, %htail, %hzf, %hpv, %hnh⟩ Hseg
  icases Htlc with ⟨Htlc, -⟩
  have hmH : d.m ≤ d.H.length := habs.synced.1
  -- the synced layout: `syncLay_any`'s (F-Z), or `syncLayP` (`TailPend`)
  obtain ⟨Lw, hLs, hLj, hLnm, hLc, hLw, hLpg, hLZ, hLB, hLW, hLK, hLT, hLCZ, hLtg, hLpre⟩ :=
    syncLay_anyE hC HW hd hl hs htail hZP (by rw [hlt]; exact hpv) hzf Hdko habs
  have e : tailG d Lw (syncTail g0).ino (F !! (syncTail g0).ino) = tg := by
    rw [htg]; unfold tailG; rw [hLc, hLw]; rfl
  imod Htlc $$ %Lw %(syncTail g0) %F [] with ⟨Hk, Htlc⟩
  · ipureintro
    exact ⟨by rw [hLs]; simp, hLZ,
      TailBound.congr (d := { d with m := d.H.length }) rfl rfl hLB,
      fun _ _ _ _ _ _ => rfl, fun i hi => if e : i = g0.ino then Or.inl e else Or.inr ⟨hi, e⟩, e,
      fun _ => hLT, fun hp h3 _ h5 => hnh hp (by have h6 := h5 g0 hg; rwa [h3.1, ← htail] at h6),
      hLCZ, hLtg, hLpre⟩
  -- the ghost state at the synced state
  iunfold walGhost at Hg
  icases Hg with ⟨%Ig, Hg⟩
  imod walGhostI_upd_lag s (walSyncS s dir d) Ig (fun G hG => walMapLe_sync hd hmH hG)
    (absLe_sync hd hmH) (fun hk => walKeysInArea_sync hd hk)
    (fun n hn => WalsStepped.insert (d' := { d with m := d.H.length }) hn rfl (hn dir d hd))
    (unlMono_insert s dir _ (fun d' h => by rw [hd] at h; cases h; exact Nat.le_refl _)) $$ Hg
    with ⟨Hg, #Hpast⟩
  ihave Hg := walGhostI_ghost _ Ig $$ Hg
  imodintro
  isplitr [Hpast Hk]
  · iexists (<[dir := Lw]> Ls), cl, n, F
    iframe Hcl Hn HCR Hg
    isplitr
    · ipureintro; exact Har
    isplitl [Hpre Hseg Hrest]
    · iapply laysResF_put (L := L) F Ls dir lay Lw hLpg
      iframe Hrest
      rw [hLs]
      iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
      iframe Hpre
      iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).2
      unfold segResF
      rw [show F !! (syncTail g0).ino = none from hF]
      iexact Hseg
    isplitr
    · ipureintro; exact hLW
    isplitr
    · ipureintro; exact HWC
    isplitl [Htlc]
    · have hmono : ∀ k d1, s.wal !! k = some d1 → ∃ d', (walSyncS s dir d).wal !! k = some d' ∧
          d'.H = d1.H ∧ d'.metadata = d1.metadata := by
        intro k d1 hk
        by_cases e : k = dir
        · subst e; rw [hd] at hk; cases hk
          exact ⟨_, walSyncS_lookup s k d, rfl, rfl⟩
        · exact ⟨d1, by rw [walSyncS_lookup_ne s dir d e]; exact hk, rfl, rfl⟩
      have hmono' : ∀ k d', (walSyncS s dir d).wal !! k = some d' → ∃ d1, s.wal !! k = some d1 ∧
          d'.H = d1.H ∧ d'.metadata = d1.metadata := by
        intro k d' hk
        by_cases e : k = dir
        · subst e; rw [walSyncS_lookup] at hk; cases hk
          exact ⟨d, hd, rfl, rfl⟩
        · exact ⟨d', by rw [walSyncS_lookup_ne s dir d e] at hk; exact hk, rfl, rfl⟩
      iapply walTailsRes_mono C Mr s (walSyncS s dir d) _ F hmono hmono' $$ Htlc
    isplitr
    · ipureintro; exact ⟨absentNone_sync Hab.1, dirsAvoid_sync Hab.2⟩
    isplitr
    · ipureintro
      exact walsNamed_relay hl hs hLs hLj rfl rfl hLpg HNm
    isplitl [Hpk]
    · iapply walParked_relay Ls cl dir lay Lw pre g0 (syncTail g0) hl hs hLs hLj hLpg
        rfl (by simp [syncTail]) $$ Hpk
    isplitl [Hdk Hcp]
    · iexists K, none
      iframe Hdk Hcp
      ipureintro
      exact hLK
    isplitr
    · ipureintro
      exact walsAt_insert hl hLnm hLj HAt
    isplitl [Hnms]
    · ihave Hnms := walNamesRes_congr R jr r Ls s (walSyncS s dir d)
        (namedSub_ins s dir d _ hd rfl) $$ Hnms
      iapply walNamesRes_insert _ _ _ _ _ _ Lw hl hLnm hLj $$ Hnms
    ipureintro; exact ⟨walsBounded_insSame Hbd.1 rfl hd rfl rfl, Hbd.2⟩
  · isplitl [Hpast]
    · unfold walPast; iexists Ig; iexact Hpast
    · iexists _; iapply walLentTokT_forget $$ Hk


/-- **A lent tail (token of kind `false`) unregistered** (`walInv_untailPend`'s form; the put-back after
`WAL.sync.specLentE`'s fdatasync). -/
theorem walInv_untailLent [go.BasicIntoValInj] (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (dir : GoString) (γ : GName) (k : Nat) (H : List (WalOpG WalEnt)) (md : List w8)
    (cuts : List Nat) (wr : Nat) (ino : Ino) (m : OsMeta) (bs : List ByteG)
    (hTM : TailMetaR m bs ∧ (∀ z, m.zf = some z → m.size ≤ z) ∧ ∀ y ∈ bs, y = Fs.durB y.1)
    (hwr : wr = (tailStream Mr H md cuts).length) :
    ⊢ walInv (L := L) (W := W) walCodec Mr R jr r -∗ notCrashed (hC := L.goose_crashGS) -∗
      walTailsFrag (W := W) (<[dir := γ]> ∅) -∗ walLentTokB (W := W) dir γ k false -∗
      tailVar (W := W) γ ((H, md, cuts, wr, ino, none) : TailG) -∗
      osMeta (L := L) ino (DFrac.own (1 : Qp).half) m -∗ osBytes (L := L) ino 0 (DFrac.own (1 : Qp).half) bs
      ={⊤}=∗ notCrashed (hC := L.goose_crashGS) ∗ walTailsFrag (W := W) ∅ ∗
        osMeta (L := L) ino (DFrac.own (1 : Qp).half) m ∗ osBytes (L := L) ino 0 (DFrac.own (1 : Qp).half) bs := by
  iintro #Hinv Hnc Htf Htk Hv Hm Hb
  iapply walInv_step walCodec Mr R jr r
    iprop(walTailsFrag (W := W) (<[dir := γ]> ∅) ∗ walLentTokB (W := W) dir γ k false ∗
      tailVar (W := W) γ ((H, md, cuts, wr, ino, none) : TailG) ∗
      osMeta (L := L) ino (DFrac.own (1 : Qp).half) m ∗ osBytes (L := L) ino 0 (DFrac.own (1 : Qp).half) bs)
    iprop(walTailsFrag (W := W) ∅ ∗
      osMeta (L := L) ino (DFrac.own (1 : Qp).half) m ∗ osBytes (L := L) ino 0 (DFrac.own (1 : Qp).half) bs)
    ⊤ CoPset.subseteq_top (fun s => by
      iintro Hb ⟨Htf, Htk, Hv, Hm, Hbs⟩
      imod walInvBody_untailL Mr R jr r s dir γ γ k false H md cuts wr ino m bs hTM hwr
        $$ Hb Htf Htk Hv Hm Hbs with ⟨%d, -, Hb, Htf, Hm, Hbs⟩
      imodintro
      iframe)
    $$ Hinv Hnc [Htf Htk Hv Hm Hb]
  iframe

end iris

end WalFs
end EtcdGrove
end Perennial

end
