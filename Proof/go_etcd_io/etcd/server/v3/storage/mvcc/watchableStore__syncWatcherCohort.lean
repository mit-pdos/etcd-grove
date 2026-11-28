/-
Proof of `Spec/.../mvcc/watchableStore__syncWatcherCohort.lean` (etcd-io/etcd#22304). Lean-first.

The loop of the old `syncWatchers` (`watchableStore__syncWatchers.lean` until #22304), on a fresh
cohort group, over the scan `[minRev, maxScanRev)`: a member not reaching the current revision
(`reachedCurRev` false) stays unsynced from `maxScanRev` (or the batch's cap), or becomes a victim.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore__syncWatcherCohort
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.rangeEvents
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.newWatcherBatch
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.watcher__send
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.watcherGroup__add
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.watcherGroup__delete
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore__addVictim

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- The builtin `max` on `int64`. -/
theorem mvcc.swc_wp_max_int64 (x y : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.max [go.int64, go.int64])) (Val #x)) (Val #y))
    {{ RET #(if sint.Z y < sint.Z x then x else y); True }} := by
  wp_start
  by_cases h : sint.Z y < sint.Z x
  · rw [decide_eq_true h, if_pos h]; wp_auto; iapply HΦ; itrivial
  · rw [decide_eq_false h, if_neg h]; wp_auto; iapply HΦ; itrivial

/-- `s.unsynced.delete(w)` while the loop ranges over the chosen group's set: the unsynced group
itself (`self`, its set lent to the loop: the map stays the group's) or another group. -/
theorem mvcc.swc_wp_unsynced_delete (hDel : mvcc.watcherGroup.delete.spec (GF := GF) (hG := hG))
    (self : Bool) (s : Loc) (ws : GoMap) (Wu W' : GMap Loc mvcc.WatchRange) (m' : GMap Loc Unit)
    (key : Loc) (r : mvcc.WatchRange) (fcs : GoSlice)
    (hm' : m' = if self then domSet Wu else domSet W') :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
        (if self then (mvcc.ownWatcherSet ws (domSet Wu) -∗
          mvcc.ownWatcherGroupAt (mvcc.unsyncedAddr s) Wu ws)
        else mvcc.ownWatcherGroup (mvcc.unsyncedAddr s) Wu) ∗ ws ↦$ m' ∗ mvcc.watcherFixed key r fcs }}
      (App (Val (mvcc.unsyncedAddr s @!! go.GoType.PointerType watcherGroup.ty @!! go!"delete"))
        (Val #key))
    {{ (b : Bool), RET #b;
        (if self then (mvcc.ownWatcherSet ws (domSet (GMap.delete key Wu)) -∗
          mvcc.ownWatcherGroupAt (mvcc.unsyncedAddr s) (GMap.delete key Wu) ws)
        else mvcc.ownWatcherGroup (mvcc.unsyncedAddr s) (GMap.delete key Wu)) ∗
        ws ↦$ (if self then domSet (GMap.delete key Wu) else domSet W') }} := by
  iintro %Φ ⟨#Hpkg, Hun, Hm, #Hf⟩ HΦ
  cases self
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm' ⊢
    iapply (mvcc.watcherGroup.delete.spec_group hDel (mvcc.unsyncedAddr s) Wu key r fcs) $$ [Hun] [Hm HΦ]
    · iframe Hpkg Hun Hf
    inext
    iintro Hun
    iapply HΦ
    iframe Hun
    rw [← hm']; iexact Hm
  · simp only [↓reduceIte] at hm' ⊢
    subst hm'
    ihave Hg := Hun $$ [Hm]
    · iunfold mvcc.ownWatcherSet; iexact Hm
    iapply (hDel (mvcc.unsyncedAddr s) Wu ws key r fcs) $$ [Hg] [HΦ]
    · iframe Hpkg Hg Hf
    inext
    iintro Hg
    icases mvcc.ownWatcherGroupAt_set _ _ _ _ $$ Hg with ⟨Hs, Hw⟩
    iapply HΦ
    iframe Hw
    iunfold mvcc.ownWatcherSet at Hs; iexact Hs

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem mvcc.watchableStore.syncWatcherCohort.wp_proof
    (hRange : mvcc.rangeEvents.spec (GF := GF) (hG := hG))
    (hNWB : mvcc.newWatcherBatch.spec (GF := GF) (hG := hG))
    (hSend : mvcc.watcher.send.spec (GF := GF) (hG := hG))
    (hAdd : mvcc.watcherGroup.add.spec (GF := GF) (hG := hG))
    (hDel : mvcc.watcherGroup.delete.spec (GF := GF) (hG := hG))
    (hAddV : mvcc.watchableStore.addVictim.spec (GF := GF) (hG := hG)) :
    mvcc.watchableStore.syncWatcherCohort.spec (GF := GF) (hG := hG) := by
  have hAddG := mvcc.watcherGroup.add.spec_group hAdd
  intro s st γ p o C cQ σ g Wc minRev maxScanRev
  wp_start as ⟨#Hctx, Hheld, Hg, Hfb, HrtR, HcrevQ, HbucketQ, %Hpre⟩
  iunfold mvcc.swScanCtx at Hctx
  icases Hctx with ⟨#HwsAll, #Hs0, #Hph, #HcertQ, #HokQ, #HnlC, #HrlC, #Hdm⟩
  ihave Hmi : (mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hmi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨%gP, #HgP, #HgPS⟩, -⟩
  ihave #Hstp : s.[watchableStore, go!"store"] ↦□ st $$ []
  · iunfold mvcc.isWatchableStore at HwsAll; iNamed HwsAll; iexact Hst
  ihave #Hs := Hs0
  iunfold mvcc.isStore at Hs
  iNamedSuffix Hs "S"
  ihave #HphS := Hph
  iunfold mvcc.physOk at HphS
  iNamedSuffix HphS "S"
  ihave #HbkS := mvcc.isKeyBackendG_wand $$ HbkS
  ihave #HcertP : mvcc.idxCert (γ.st.withPhys p).idx C $$ []
  · rw [mvcc.idxCert_withPhys]; iexact HcertQ
  iunfold mvcc.swHeld at Hheld
  iNamed Hheld
  ihave %HCwf : ⌜mvcc.LogWf' C ∧ C.length < 2 ^ 63 ∧ ∀ cs ∈ C, cs.length < 2 ^ 63⌝ $$ [HcertQ]
  · iunfold mvcc.idxCert at HcertQ
    icases HcertQ with ⟨-, %H, -⟩
    ipureintro; exact H
  have HCL : σ.Lmu = C := Hpre.lmu
  have hCne : 1 ≤ C.length := List.length_pos_iff.2 Hpre.ne
  have hcur : sint.Z (W64 ((C.length : Int) - 1)) = (C.length : Int) - 1 := by
    have := Hpre.clen; word
  have hcur1 : sint.Z (W64 ((C.length : Int) - 1) + W64 1) = (C.length : Int) := by
    have := Hpre.clen; word
  have hcQ : sint.Z (W64 cQ : w64) = cQ := by have := Hpre.clen; have := Hpre.cq; word
  wp_auto
  have hrcI : maxScanRev = W64 ((C.length : Int) - 1) + W64 1 ↔ sint.Z maxScanRev = C.length := by
    constructor
    · intro h; rw [h]; exact hcur1
    · intro h; have := Hpre.clen; apply BitVec.eq_of_toInt_eq; rw [← hcur1] at h; exact h
  have hms0 := Hpre.ms
  wp_apply (hRange _ _ (γ.st.withPhys p) _ _ _ _ C minRev maxScanRev g Wc)
    $$ [$HbkS $HrtR HcrevQ $HbucketQ $HcertP $Hg] as %evs ⟨HrtR, HcrevQ, HbucketQ, Hg, %P, %ps, Hevs,
      Hevcap, %HP, %Hpslen, #HevIs⟩
  · rw [mvcc.crevUB_withPhys]; iframe HcrevQ
    ipureintro
    exact ⟨Hpre.mr.1, hms0.1, hms0.2, Hpre.cq.1, Hpre.mr.2⟩
  generalize hhiD : sint.nat maxScanRev = hi at Hpslen HP ⊢
  have hhi : (hi : Int) = sint.Z maxScanRev := by rw [← hhiD]; show ((sint.Z maxScanRev).toNat : Int) = _; omega
  have hhiC : hi ≤ C.length := by omega
  generalize hevm : mvcc.entsEvents Wc ((mvcc.logEnts C (sint.nat minRev) hi).filter P)
    = evm at Hpslen ⊢
  (try wp_auto)
  rw [go.make1_underlying, go.is_underlying (t := watcherBatch.ty)]
  wp_apply (wp_map_make1 (K := Loc) (V := Loc)) as %vm Hvm
  (try wp_auto)
  have hWcST : ∀ w, (Wc !! w).isSome → (σ.ST !! w).isSome := by
    intro w hw
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hw
    exact Hpre.ok.live_st w (Or.inr (Or.inl (by rw [Hpre.sub w r hr]; rfl)))
  wp_apply (hNWB g Wc σ.ST evs (DFrac.own 1) ps evm) $$ [$Hg Hst $Hevs $HevIs]
    as %wb ⟨Hg, Hst, Hevs, Hwb⟩
  · iunfold mvcc.ownStates; iframe Hst
    ipureintro
    exact ⟨hWcST, Hpslen⟩
  iunfold mvcc.ownStates at Hst
  -- the cohort's set, lent to the loop
  icases (mvcc.ownWatcherGroup_at g Wc 1).1 $$ Hg with ⟨%ws, Hg⟩
  iunfold mvcc.ownWatcherGroupAt at Hg
  icases Hg with ⟨%km, %t, %KM, %L, Hg⟩
  iNamed Hg
  wp_auto
  iunfold mvcc.ownWatcherSet at Hws
  ihave Hwb : ∃ PB : GMap Loc (Loc × mvcc.EventBatch),
      (⌜Wc = ∅⌝ ∨ wb ↦$ GMap.fmap Prod.fst PB) ∗
      ⌜Wc = ∅ ∨ mvcc.batchOf Wc σ.ST evm = GMap.fmap Prod.snd PB⌝ ∗
      ([∗map] _w ↦ p ∈ PB, ⌜p.1 ≠ null⌝ ∗ mvcc.ownEventBatch p.1 p.2) $$ [Hwb]
  · icases Hwb with (%hW0 | ⟨-, Hwb⟩)
    · iexists ∅
      isplitr
      · ileft; ipureintro; exact hW0.1
      isplitr
      · ipureintro; exact Or.inl hW0.1
      iapply BigSepM.bigSepM_empty.2; iempintro
    · iunfold mvcc.ownWatcherBatch at Hwb
      icases Hwb with ⟨%PB, Hwbm, %HBt, Hbs⟩
      iexists PB
      iframe Hbs
      isplitl [Hwbm]
      · iright; iexact Hwbm
      ipureintro; exact Or.inr HBt
  icases Hwb with ⟨%PB, Hwbm, %HBt, Hbs⟩
  iunfold gaugeSpec at HgPS
  icases HgPS with ⟨-, -, #HgPA⟩
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply (wp_map_for_range_gen (K := Loc) (V := Unit)
    (fun (keys : List Loc) (i : Nat) (m' : GMap Loc Unit) => iprop(
      ∃ (v : mvcc.SyncVars) (PBv PBr : GMap Loc (Loc × mvcc.EventBatch)) (wv : Loc),
      "Hst" ∷ ([∗map] w ↦ x ∈ v.ST, mvcc.watcherOwn w x) ∗
      "Hmem" ∷ ([∗map] w ↦ x ∈ v.ST, mvcc.memberRes γ 1 (v.st σ) w x) ∗
      "Hsynced" ∷ mvcc.ownWatcherGroup (mvcc.syncedAddr s) v.Ws ∗
      "Hun" ∷ mvcc.ownWatcherGroup (mvcc.unsyncedAddr s) v.Wu ∗
      "Hvm" ∷ vm ↦$ GMap.fmap Prod.fst PBv ∗
      "Hbv" ∷ ([∗map] _w ↦ p ∈ PBv, ⌜p.1 ≠ null⌝ ∗ mvcc.ownEventBatch p.1 p.2) ∗
      "Hrem" ∷ ([∗map] _w ↦ p ∈ PBr, ⌜p.1 ≠ null⌝ ∗ mvcc.ownEventBatch p.1 p.2) ∗
      "Hwbm" ∷ (⌜Wc = ∅⌝ ∨ wb ↦$ GMap.fmap Prod.fst PB) ∗
      "w" ∷ w_ptr ↦ wv ∗ "s" ∷ s_ptr ↦ s ∗
      "curRev" ∷ curRev_ptr ↦ W64 ((C.length : Int) - 1) ∗
      "compactionRev" ∷ compactionRev_ptr ↦ W64 cQ ∗
      "maxScanRev" ∷ maxScanRev_ptr ↦ maxScanRev ∗
      "reachedCurRev" ∷ reachedCurRev_ptr ↦ decide (maxScanRev = W64 ((C.length : Int) - 1) + W64 1) ∗
      "victims" ∷ victims_ptr ↦ vm ∗ "wb" ∷ wb_ptr ↦ wb ∗
      "%Hi" ∷ ⌜mvcc.SyncLoop σ σ.ST v PB PBv PBr keys i ∧ m' = domSet Wc⌝))
    _ _ _ ws (domSet Wc) (DFrac.own 1)) $$ Hws
  iintro %keys ⟨%Hkset, %Hklen, %Hknodup⟩
  isplitl [Hst Hmem Hunsynced Hsynced Hvm Hbs Hwbm w s curRev compactionRev maxScanRev reachedCurRev
    victims wb]
  · iexists mvcc.SyncVars.init σ, ∅, PB, zero_val Loc
    simp only [named, GMap.fmap_empty]
    have hI : ∀ k, (mvcc.SyncVars.st σ (mvcc.SyncVars.init σ)).victimOf k = σ.victimOf k := by
      intro k; rw [mvcc.SyncVars.st_victimOf]; simp [mvcc.SyncVars.init]
    iframe Hvm Hwbm w s curRev compactionRev maxScanRev reachedCurRev victims wb Hbs
    have e1 : (mvcc.SyncVars.init σ).ST = σ.ST := rfl
    have e2 : (mvcc.SyncVars.init σ).Ws = σ.Ws := rfl
    have e3 : (mvcc.SyncVars.init σ).Wu = σ.Wu := rfl
    rw [e1, e2, e3]
    iframe Hst Hsynced Hunsynced
    isplitl [Hmem]
    · iapply (BigSepM.bigSepM_mono (Φ := fun k x => mvcc.memberRes (GF := GF) γ 1 σ k x)
        (fun {k x} _ => by
          rw [mvcc.sw_memberRes_congr γ 1 (mvcc.SyncVars.st σ (mvcc.SyncVars.init σ))
            σ k x rfl rfl rfl rfl (hI k) rfl])) $$ Hmem
    isplitr
    · iapply BigSepM.bigSepM_empty.2; iempintro
    ipureintro
    refine ⟨⟨Hpre.ok.sync_init, by rw [GMap.fmap_empty]; rfl, fun k _ => by
      simp [mvcc.SyncVars.init],
      mvcc.WsState.settled_congr Hpre.set rfl rfl rfl rfl rfl rfl hI,
      fun k st hk => by simp at hk⟩, by first | rfl | trivial⟩
  isplitr
  · imodintro
    iintro %i %key %u %m' ⟨%Hkey, %Hu⟩ HP Hm
    iNamed HP
    obtain ⟨Hl, hm'⟩ := Hi
    have hnot := not_mem_take_of_nodup Hknodup Hkey
    have hW : (Wc !! key).isSome := by
      have := (Hkset key).1 (List.mem_of_getElem? Hkey)
      rw [GMap.domSet, GMap.lookup_fmap] at this; simpa using this
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hW
    have hσWu : σ.Wu !! key = some r := Hpre.sub key r hr
    obtain ⟨st, hσST⟩ := Option.isSome_iff_exists.1 (hWcST key hW)
    have hσWs : σ.Ws !! key = none := by
      cases h : σ.Ws !! key with
      | none => rfl
      | some _ => have := Hpre.ok.ws_wu key (by rw [h]; rfl); rw [hσWu] at this; cases this
    obtain ⟨hvST, hvWu, hvWs, hvE, hvBv, hPBr⟩ := Hl.rest key hnot
    rw [hσST] at hvST
    rw [hσWu] at hvWu
    rw [hσWs] at hvWs
    obtain ⟨hmin, hcq, hcp0, hltS, hmC'⟩ := Hpre.mem key st hW hσST
    have hm0' : 0 ≤ sint.Z st.minRev := by have := Hpre.mr.1; omega
    have hvST' : Iris.Std.PartialMap.get? v.ST key = some st := by rw [gmap_get?_eq]; exact hvST
    icases (BigSepM.bigSepM_delete hvST').1 $$ Hst with ⟨Hstw, Hst⟩
    iunfold mvcc.watcherOwn at Hstw
    icases Hstw with ⟨HminRev, Hvict, Hcomp, Hrest0, Hchf⟩
    wp_auto
    rw [decide_eq_false (show ¬ sint.Z st.minRev < sint.Z (W64 cQ : w64) by rw [hcQ]; omega)]
    wp_auto
    icases (BigSepM.bigSepM_delete hvST').1 $$ Hmem with ⟨Hmemw, Hmem⟩
    icases mvcc.sw_memberRes_unsynced γ 1 (v.st σ) key st hvWs (by show (v.Wu !! key).isSome; rw [hvWu]; rfl)
      $$ Hmemw with ⟨%γw, %r', %fcs, %evsw, %hM, #Hmeta, #Hfx, #Hch, #Hfo, %Hsr, %hE, Ha, Hlv, %Hlo,
        #Hwf, ⟨%Lc, #HLc, %HLc⟩, #Hcmpw⟩
    icases (BigSepM.bigSepM_lookup_acc (m := Wc) (by rw [gmap_get?_eq]; exact hr)).1 $$ Hfixed
      with ⟨⟨%fcs0, #Hf0⟩, -⟩
    ihave %Hag := mvcc.watcherFixed_agree key r' r fcs fcs0 $$ [$Hfx $Hf0]
    obtain ⟨rfl, -⟩ := Hag
    have hmC'' := hmC' γw hM
    icases Hwbm with (%hWe | Hwbm)
    · exfalso; rw [hWe] at hW; simp at hW
    have HBt' : mvcc.batchOf Wc σ.ST evm = GMap.fmap Prod.snd PB :=
      HBt.resolve_left (fun hWe => by rw [hWe] at hW; simp at hW)
    have hbk : GMap.fmap Prod.snd PB !! key = mvcc.memberBatch r' st evm := by
      rw [← HBt', mvcc.batchOf_lookup, hr, hσST]
    have hmb := mvcc.sw_memberBatch_cases_hi C HCwf.1 HCwf.2.1 HCwf.2.2 Wc P cQ (sint.nat minRev) hi
      hhiC HP.1 HP.2 r' st γw.lo
      (fun ev hc => by
        simp only [mvcc.wgCovers, decide_eq_true_eq]; exact ⟨key, r', hr, hc⟩)
      (by show ((sint.Z minRev).toNat : Int) ≤ _; have := Hpre.mr.1; omega)
      hcq (by omega)
    rw [hevm] at hmb
    ihave #Hdmw : □ (⌜¬ api.onceUpTo C γw.lo cQ⌝ -∗ mvcc.doomed γ γw.lo) $$ []
    · iintro !> %h; iapply Hdm $$ %γw.lo %h
    obtain ⟨fv, fch, fvo, fbv, -⟩ := Hl.unsynced_facts hvWu hvST
    by_cases hmC : sint.Z st.minRev < C.length
    rotate_left
    · -- beyond the committed log (a watcher `Restore` moved): only when the scan reaches the
      -- current revision; no event from its `minRev`: synced there
      have hreach : sint.Z maxScanRev = C.length := by
        rcases Decidable.em (sint.Z maxScanRev = C.length) with h | h
        · exact h
        · exfalso; have := hltS h; omega
      wp_apply mvcc.swc_wp_max_int64
      rw [if_neg (show ¬ sint.Z st.minRev < sint.Z maxScanRev by omega)]
      (try wp_auto)
      wp_apply wp_map_lookup2 $$ Hwbm as Hwbm
      ihave Hwbm : (⌜Wc = ∅⌝ ∨ wb ↦$ GMap.fmap Prod.fst PB) $$ [Hwbm]
      · iright; iexact Hwbm
      have hmCn : hi ≤ sint.nat st.minRev := by
        show hi ≤ (sint.Z st.minRev).toNat; omega
      have hnone : mvcc.memberBatch r' st evm = none := by
        rcases hmb with ⟨h, -⟩ | ⟨B, -, hBne, hBev⟩
        · exact h
        · exfalso
          rcases hBev with ⟨-, h | ⟨-, h⟩⟩ | ⟨M, -, h1, h2, -⟩
          · exact hBne (by rw [h]; exact mvcc.watchEvents_empty _ _ hmCn)
          · exact hBne (List.eq_nil_of_sublist_nil (mvcc.watchEvents_empty C r' hmCn ▸ h))
          · omega
      rw [hnone, GMap.lookup_fmap] at hbk
      have hPBk : PB !! key = none := by
        cases h : PB !! key with
        | none => rfl
        | some _ => rw [h] at hbk; cases hbk
      rw [hPBk]
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, decide_false,
        Bool.not_false]
      wp_auto
      rw [decide_eq_true (hrcI.2 hreach)]
      wp_auto
      wp_apply (hAddG (mvcc.syncedAddr s) v.Ws key r' fcs) $$ [$Hsynced $Hfx] as Hsynced
      · ipureintro; exact ⟨hvWs, by have := Hl.ok.ws_size; simp only [mvcc.SyncVars.st] at this; have := Hpre.mb; omega⟩
      (try wp_auto)
      wp_apply (mvcc.watcherGroup.delete.spec_group hDel (mvcc.unsyncedAddr s) v.Wu key r' fcs)
        $$ [$Hun $Hfx] as Hun
      (try wp_auto)
      ihave Hmw := mvcc.sw_memberRes_new_synced γ σ v key r' st γw fcs evsw (sint.nat st.minRev) hM Hsr
        ⟨Hlo, by show sint.Z st.minRev ≤ ((sint.Z st.minRev).toNat : Int); omega⟩
        $$ [Hmeta Hfx Hch Hfo Ha Hlv Hwf]
      · iframe; iframe #
      ihave Hwo : mvcc.watcherOwn key st $$ [HminRev Hvict Hcomp Hrest0 Hchf]
      · iunfold mvcc.watcherOwn; iframe
      icases mvcc.sw_res_step γ σ v key r' .synced st (evsw, sint.nat st.minRev)
        $$ [$Hst $Hwo $Hmem $Hmw] with ⟨Hst, Hmem⟩
      have hok' := Hl.ok.sync_step hvWu hvST .synced st (evsw, sint.nat st.minRev)
        ⟨hcp0, rfl, by rw [fv]; rfl⟩
        (fun _ γw' hM' => by
          rw [show σ.M !! key = some γw from hM] at hM'; cases hM'
          have : σ.Lmu.length = C.length := by rw [HCL]
          have : (γw.lo : Int) ≤ ((sint.Z st.minRev).toNat : Int) := by omega
          simp only
          show max γw.lo σ.Lmu.length ≤ (sint.Z st.minRev).toNat
          omega)
      unfold forMapPostcondition
      ileft
      isplitr
      · ipureintro; rfl
      iexists _
      iframe Hm
      iexists v.step key r' .synced st (evsw, sint.nat st.minRev), PBv, PBr, key
      simp only [named]
      have e1 : (v.step key r' .synced st (evsw, sint.nat st.minRev)).Ws = <[key := r']> v.Ws := rfl
      have e2 : (v.step key r' .synced st (evsw, sint.nat st.minRev)).Wu = GMap.delete key v.Wu := rfl
      rw [e1, e2]
      iframe Hst Hmem Hsynced Hun Hvm Hbv Hrem Hwbm w s curRev compactionRev maxScanRev reachedCurRev
        victims wb
      ipureintro
      refine ⟨Hl.step Hkey r' .synced st (evsw, sint.nat st.minRev) PBv PBr hok' Hl.bv (fun _ _ => rfl)
            (mvcc.SyncVars.settled_step Hl.ok Hl.set hvWu .synced st (evsw, sint.nat st.minRev)
              (fun _ γw' hM' => by
                rw [show σ.M !! key = some γw from hM] at hM'; cases hM'
                rw [HCL]
                simp only
                omega)
              (fun h => by simp [mvcc.SyncDst.isVictim] at h))
            (fun h => by cases h), ?_⟩
      first | exact hm' | (simpa using hm')
    -- below the committed log: its `minRev` raised to the scan's end
    have hltM : sint.Z st.minRev < sint.Z maxScanRev := by
      by_cases h : sint.Z maxScanRev = C.length
      · omega
      · exact hltS h
    wp_apply mvcc.swc_wp_max_int64
    rw [if_pos hltM]
    (try wp_auto)
    wp_apply wp_map_lookup2 $$ Hwbm as Hwbm
    ihave Hwbm : (⌜Wc = ∅⌝ ∨ wb ↦$ GMap.fmap Prod.fst PB) $$ [Hwbm]
    · iright; iexact Hwbm
    have hmN : sint.nat st.minRev ≤ hi := by
      show (sint.Z st.minRev).toNat ≤ _; omega
    have hloN : γw.lo ≤ sint.nat st.minRev := by
      show _ ≤ (sint.Z st.minRev).toNat; omega
    generalize hst1 : ({ st with minRev := maxScanRev } : mvcc.WatcherSt) = st1
    have hst1m : sint.Z st1.minRev = sint.Z maxScanRev := by rw [← hst1]
    have hn1 : sint.nat st1.minRev = hi := by
      show (sint.Z st1.minRev).toNat = _; rw [hst1m]; omega
    rcases hmb with ⟨hnone, hwE⟩ | ⟨B, hsome, hBne, hBev⟩
    · -- no batch
      rw [hnone, GMap.lookup_fmap] at hbk
      have hPBk : PB !! key = none := by
        cases h : PB !! key with
        | none => rfl
        | some _ => rw [h] at hbk; cases hbk
      rw [hPBk]
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, decide_false,
        Bool.not_false]
      wp_auto
      ihave #Hwf' := mvcc.sw_evsWf_step γ r' γw.lo evsw [] (sint.nat st.minRev) hi C
        (¬ api.onceUpTo C γw.lo cQ) hmN hhiC hloN
        (by rcases hwE with h | h
            · exact Or.inl h.symm
            · exact Or.inr ⟨h, List.nil_sublist _⟩) HrbS $$ [$Hwf $HcertQ $HokQ $HnlC $HrlC $Hdmw]
      rw [List.append_nil] at *
      by_cases hreach : sint.Z maxScanRev = C.length
      · -- the scan reached the current revision: synced
        rw [decide_eq_true (hrcI.2 hreach)]
        wp_auto
        wp_apply (hAddG (mvcc.syncedAddr s) v.Ws key r' fcs) $$ [$Hsynced $Hfx] as Hsynced
        · ipureintro; exact ⟨hvWs, by have := Hl.ok.ws_size; simp only [mvcc.SyncVars.st] at this; have := Hpre.mb; omega⟩
        (try wp_auto)
        wp_apply (mvcc.watcherGroup.delete.spec_group hDel (mvcc.unsyncedAddr s) v.Wu key r' fcs)
          $$ [$Hun $Hfx] as Hun
        (try wp_auto)
        have hhiL : hi = C.length := by omega
        ihave Hmw := mvcc.sw_memberRes_new_synced γ σ v key r' st1 γw fcs evsw hi hM Hsr
          ⟨by rw [hst1m]; omega, by rw [hst1m]; omega⟩ $$ [Hmeta Hfx Hch Hfo Ha Hlv Hwf']
        · rw [hn1, ← hst1]; iframe; iframe #
        ihave Hwo : mvcc.watcherOwn key st1 $$ [HminRev Hvict Hcomp Hrest0 Hchf]
        · rw [← hst1]; iunfold mvcc.watcherOwn; iframe
        icases mvcc.sw_res_step γ σ v key r' .synced st1 (evsw, hi) $$ [$Hst $Hwo $Hmem $Hmw]
          with ⟨Hst, Hmem⟩
        have hok' := Hl.ok.sync_step hvWu hvST .synced st1 (evsw, hi)
          ⟨by rw [← hst1]; exact hcp0, by rw [← hst1], by rw [← hst1]; exact fv⟩
          (fun _ γw' hM' => by
            rw [show σ.M !! key = some γw from hM] at hM'; cases hM'
            rw [HCL]; simp only; omega)
        unfold forMapPostcondition
        ileft
        isplitr
        · ipureintro; rfl
        iexists _
        iframe Hm
        iexists v.step key r' .synced st1 (evsw, hi), PBv, PBr, key
        simp only [named]
        have e1 : (v.step key r' .synced st1 (evsw, hi)).Ws = <[key := r']> v.Ws := rfl
        have e2 : (v.step key r' .synced st1 (evsw, hi)).Wu = GMap.delete key v.Wu := rfl
        rw [e1, e2]
        iframe Hst Hmem Hsynced Hun Hvm Hbv Hrem Hwbm w s curRev compactionRev maxScanRev reachedCurRev
          victims wb
        ipureintro
        refine ⟨Hl.step Hkey r' .synced st1 (evsw, hi) PBv PBr hok' Hl.bv (fun _ _ => rfl)
              (mvcc.SyncVars.settled_step Hl.ok Hl.set hvWu .synced st1 (evsw, hi)
                (fun _ _ _ => Or.inl (by rw [HCL]; omega))
                (fun h => by simp [mvcc.SyncDst.isVictim] at h))
              (fun h => by cases h), ?_⟩
        first | exact hm' | (simpa using hm')
      · -- not reached: stays unsynced from the scan's end
        rw [decide_eq_false (fun h => hreach (hrcI.1 h))]
        wp_auto
        ihave Hmw := mvcc.sw_memberRes_new_unsynced γ σ v key r' st1 γw fcs evsw hi C
          hM Hsr hvWs hvWu ⟨by rw [hst1m]; omega, hn1.symm⟩
          (by rw [hn1]; omega)
          (by rw [← hst1]; exact hcp0)
          $$ [Hmeta Hfx Hch Hfo Ha Hlv Hwf']
        · rw [← hst1]; iframe; iframe #
        ihave Hwo : mvcc.watcherOwn key st1 $$ [HminRev Hvict Hcomp Hrest0 Hchf]
        · rw [← hst1]; iunfold mvcc.watcherOwn; iframe
        icases mvcc.sw_res_step γ σ v key r' .unsynced st1 (evsw, hi)
          $$ [$Hst $Hwo $Hmem $Hmw] with ⟨Hst, Hmem⟩
        have hok' := Hl.ok.sync_step hvWu hvST .unsynced st1 (evsw, hi)
          ⟨by rw [← hst1]; exact hcp0, by rw [← hst1], by rw [← hst1]; exact fv⟩
          (fun h => by cases h)
        unfold forMapPostcondition
        ileft
        isplitr
        · ipureintro; rfl
        iexists _
        iframe Hm
        iexists v.step key r' .unsynced st1 (evsw, hi), PBv, PBr, key
        simp only [named]
        have e1 : (v.step key r' .unsynced st1 (evsw, hi)).Ws = v.Ws := rfl
        have e2 : (v.step key r' .unsynced st1 (evsw, hi)).Wu = v.Wu := rfl
        rw [e1, e2]
        iframe Hst Hmem Hsynced Hun Hvm Hbv Hrem Hwbm w s curRev compactionRev maxScanRev reachedCurRev
          victims wb
        ipureintro
        refine ⟨Hl.step Hkey r' .unsynced st1 (evsw, hi) PBv PBr hok' Hl.bv (fun _ _ => rfl)
              (mvcc.SyncVars.settled_step Hl.ok Hl.set hvWu .unsynced st1 (evsw, hi)
                (fun h => by cases h)
                (fun h => by simp [mvcc.SyncDst.isVictim] at h))
              (fun _ => by rw [hst1m, HCL]; omega), ?_⟩
        first | exact hm' | (simpa using hm')
    · rw [hsome, GMap.lookup_fmap] at hbk
      obtain ⟨ebp, hPBk⟩ : ∃ ebp, PB !! key = some (ebp, B) := by
        cases h : PB !! key with
        | none => rw [h] at hbk; cases hbk
        | some p =>
          rw [h] at hbk; obtain ⟨p1, p2⟩ := p; simp at hbk; exact ⟨p1, by rw [hbk]⟩
      rw [hPBk]
      simp only [Option.map_some, Option.getD_some, Option.isSome_some, _root_.decide_true,
        Bool.not_true]
      have hPBrk : PBr !! key = some (ebp, B) := hPBr.trans hPBk
      icases (BigSepM.bigSepM_delete (by rw [gmap_get?_eq]; exact hPBrk)).1 $$ Hrem
        with ⟨⟨%Hebnn, HB⟩, Hrem⟩
      iunfold mvcc.ownEventBatch at HB
      icases HB with ⟨%sl, %eps, Heb, Hsl, Hcap, %Heplen, HevB⟩
      simp only at Heplen ⊢
      obtain ⟨fv, fch, fvo, fbv, -⟩ := Hl.unsynced_facts hvWu hvST
      have fc := hcp0
      ihave #Hfx0 := Hfx
      iunfold mvcc.watcherFixed at Hfx0
      icases Hfx0 with ⟨%Hwnn, %ks, %es', #Hk, #Hks, #He, #Hes, #Hsr', #Hid, #Hfcs⟩
      have hvicB : (σ.victimOf key) = none := fvo
      (try wp_auto)
      rcases hBev with ⟨hmr0, hevB⟩ | ⟨M, hmrM, hMm, hMC, hevB⟩
      · -- all of the range's events
        rw [decide_eq_true hmr0]
        wp_auto
        have hmD : sint.nat st.minRev ≤ hi := hmN
        ihave #Hwf' := mvcc.sw_evsWf_step γ r' γw.lo evsw B.evs (sint.nat st.minRev) hi C
          _ hmD hhiC hloN hevB HrbS $$ [$Hwf $HcertQ $HokQ $HnlC $HrlC $Hdmw]
        have hmodB : ∀ ev ∈ B.evs, (sint.nat st.minRev : Int) ≤ sint.Z ev.kv.modRev ∧
            sint.Z ev.kv.modRev < hi := fun ev hev =>
          mvcc.watchEvents_modRev C HCwf.2.1 r' (sint.nat st.minRev) hi hhiC ev
            (by rcases hevB with h | ⟨-, h⟩
                · rw [← h]; exact hev
                · exact h.subset hev)
        wp_apply (hSend γ key γw r' fcs st.ch 1 (1 : Qp).half evsw hi _ eps B.evs (DFrac.own 1) [] 1 none iprop(True))
          $$ [Hchf Hlv Ha Hsl HevB] as %b ⟨Hchf, Hlv, Hsl, Ha, -, -, -⟩
        · rw [if_neg hBne]
          iframe Hmeta Hfx Hfo Hch Hchf Hlv Ha Hwf' Hsl HevB
          isplitr
          · iapply mvcc.covPre_nil
          isplitr
          · iapply mvcc.covAuth_nil
          isplitr
          · iapply mvcc.notifiedLent_none
          isplitr
          · iunfold mvcc.revApi; iexists C; iframe HnlC; ipureintro
            show (sint.Z (W64 ((C.length : Int) - 1))).toNat < _
            rw [hcur]; omega
          isplitr
          · ipureintro; intro h; exact absurd h hBne
          isplitr
          · ipureintro; intro h; exact absurd h hBne
          isplitr
          · itrivial
          isplitr
          · ileft; ipureintro; rfl
          ipureintro
          refine ⟨Heplen, rfl, fun _ => rfl, fun ev hev => ?_, fun _ ev hev => ?_⟩
          · have := hmodB ev hev; rw [hcur]; omega
          · have := hmodB ev hev
            have : (sint.nat st.minRev : Int) = sint.Z st.minRev := by
              show ((sint.Z st.minRev).toNat : Int) = _; omega
            omega
        rw [if_neg hBne]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          icases Hsl with ⟨Hsl, HevB⟩
          wp_auto
          wp_apply wp_mapInsert $$ Hvm as Hvm
          (try wp_auto)
          wp_apply (mvcc.watcherGroup.delete.spec_group hDel (mvcc.unsyncedAddr s) v.Wu key r' fcs)
            $$ [$Hun $Hfx] as Hun
          (try wp_auto)
          generalize hst' : ({ st with minRev := maxScanRev, victim := true } :
            mvcc.WatcherSt) = st'
          have hst'm : sint.Z st'.minRev = sint.Z maxScanRev := by rw [← hst']
          have hPBv0 : PBv !! key = none := by
            have := fbv; rw [Hl.bv, GMap.lookup_fmap] at this
            cases h : PBv !! key with
            | none => rfl
            | some _ => rw [h] at this; cases this
          ihave Hmw := mvcc.sw_memberRes_new_victim γ σ v key r' B st' γw fcs evsw hi
            hM Hsr hvWs fvo ⟨by rw [hst'm]; omega, by
              show hi = (sint.Z st'.minRev).toNat; rw [hst'm]; omega,
              ⟨fun h => absurd hmr0 h, fun ev hev => by
                have := hmodB ev hev
                have : (sint.nat st.minRev : Int) = sint.Z st.minRev := by
                  show ((sint.Z st.minRev).toNat : Int) = _; omega
                rw [hst'm]; omega⟩, hBne⟩
            $$ [Hmeta Hfx Hch Hfo Ha Hlv Hwf']
          · rw [← hst']; iframe; iframe #
          ihave Hwo : mvcc.watcherOwn key st' $$ [HminRev Hvict Hcomp Hrest0 Hchf]
          · rw [← hst']; iunfold mvcc.watcherOwn; iframe
          icases mvcc.sw_res_step γ σ v key r' (.victim B) st' (evsw, hi)
            $$ [$Hst $Hwo $Hmem $Hmw] with ⟨Hst, Hmem⟩
          have hok' := Hl.ok.sync_step hvWu hvST (.victim B) st' (evsw, hi)
            ⟨by rw [← hst']; exact fc, by rw [← hst'], by rw [← hst']; rfl⟩
            (fun h => by cases h)
          unfold forMapPostcondition
          iright; ileft
          isplitr
          · ipureintro; rfl
          iexists _
          iframe Hm
          iexists v.step key r' (.victim B) st' (evsw, hi), <[key := (ebp, B)]> PBv,
            Iris.Std.delete PBr key, key
          simp only [named]
          have e1 : (v.step key r' (.victim B) st' (evsw, hi)).Ws = v.Ws := rfl
          have e2 : (v.step key r' (.victim B) st' (evsw, hi)).Wu = GMap.delete key v.Wu := rfl
          rw [e1, e2, GMap.fmap_insert]
          iframe Hst Hmem Hsynced Hun Hvm Hrem Hwbm w s curRev compactionRev maxScanRev reachedCurRev victims wb
          isplitl [Hbv Heb Hsl Hcap HevB]
          · iapply (BigSepM.bigSepM_insert (by rw [gmap_get?_eq]; exact hPBv0)).2
            iframe Hbv
            isplitr
            · ipureintro; exact Hebnn
            iunfold mvcc.ownEventBatch
            iexists sl, eps
            iframe Heb Hsl Hcap HevB
            ipureintro; exact Heplen
          ipureintro
          refine ⟨Hl.step Hkey r' (.victim B) st' (evsw, hi) _ _ hok'
            (by show <[key := B]> v.Bv = _; rw [Hl.bv, GMap.fmap_insert])
            (fun k hk => by
              show (GMap.delete key PBr) !! k = _
              exact GMap.lookup_delete_ne _ (Ne.symm hk))
            (mvcc.SyncVars.settled_step Hl.ok Hl.set hvWu (.victim B) st' (evsw, hi)
              (fun h => by cases h)
              (fun _ => by rw [HCL]; (try simp only); omega))
            (fun h => by cases h), ?_⟩
          first | exact hm' | (simpa using hm')
        · simp only [↓reduceIte]
          wp_auto
          wp_apply HgPA
          (try wp_auto)
          rw [fv]
          wp_auto
          rw [decide_eq_true hmr0]
          wp_auto
          by_cases hreach : sint.Z maxScanRev = C.length
          · rw [decide_eq_true (hrcI.2 hreach)]
            wp_auto
            wp_apply (hAddG (mvcc.syncedAddr s) v.Ws key r' fcs) $$ [$Hsynced $Hfx] as Hsynced
            · ipureintro
              exact ⟨hvWs, by have := Hl.ok.ws_size; simp only [mvcc.SyncVars.st] at this; have := Hpre.mb; omega⟩
            (try wp_auto)
            wp_apply (mvcc.watcherGroup.delete.spec_group hDel (mvcc.unsyncedAddr s) v.Wu key r' fcs)
              $$ [$Hun $Hfx] as Hun
            (try wp_auto)
            ihave Hmw := mvcc.sw_memberRes_new_synced γ σ v key r' st1 γw fcs (evsw ++ B.evs) hi
              hM Hsr ⟨by rw [hst1m]; omega, by rw [hst1m]; omega⟩
              $$ [Hmeta Hfx Hch Hfo Ha Hlv Hwf']
            · rw [hn1, ← hst1]; iframe; iframe #
            ihave Hwo : mvcc.watcherOwn key st1 $$ [HminRev Hvict Hcomp Hrest0 Hchf]
            · rw [← hst1]; iunfold mvcc.watcherOwn; simp only [fv]; iframe
            icases mvcc.sw_res_step γ σ v key r' .synced st1 (evsw ++ B.evs, hi)
              $$ [$Hst $Hwo $Hmem $Hmw] with ⟨Hst, Hmem⟩
            have hok' := Hl.ok.sync_step hvWu hvST .synced st1 (evsw ++ B.evs, hi)
              ⟨by rw [← hst1]; exact fc, by rw [← hst1], by rw [← hst1]; exact fv⟩
              (fun _ γw' hM' => by
                rw [show σ.M !! key = some γw from hM] at hM'; cases hM'
                rw [HCL]; simp only; omega)
            unfold forMapPostcondition
            iright; ileft
            isplitr
            · ipureintro; rfl
            iexists _
            iframe Hm
            iexists v.step key r' .synced st1 (evsw ++ B.evs, hi), PBv, Iris.Std.delete PBr key, key
            simp only [named]
            have e1 : (v.step key r' .synced st1 (evsw ++ B.evs, hi)).Ws = <[key := r']> v.Ws := rfl
            have e2 : (v.step key r' .synced st1 (evsw ++ B.evs, hi)).Wu = GMap.delete key v.Wu := rfl
            rw [e1, e2]
            iframe Hst Hmem Hsynced Hun Hvm Hbv Hrem Hwbm w s curRev compactionRev maxScanRev reachedCurRev victims wb
            ipureintro
            refine ⟨Hl.step Hkey r' .synced st1 (evsw ++ B.evs, hi) PBv _ hok' Hl.bv
              (fun k hk => by
                show (GMap.delete key PBr) !! k = _
                exact GMap.lookup_delete_ne _ (Ne.symm hk))
              (mvcc.SyncVars.settled_step Hl.ok Hl.set hvWu .synced st1 (evsw ++ B.evs, hi)
                (fun _ _ _ => Or.inl (by rw [HCL]; omega))
                (fun h => by simp [mvcc.SyncDst.isVictim] at h))
              (fun h => by cases h), ?_⟩
            first | exact hm' | (simpa using hm')
          · rw [decide_eq_false (fun h => hreach (hrcI.1 h))]
            wp_auto
            ihave Hmw := mvcc.sw_memberRes_new_unsynced γ σ v key r' st1 γw fcs (evsw ++ B.evs) hi C
              hM Hsr hvWs hvWu ⟨by rw [hst1m]; omega, hn1.symm⟩
              (by rw [hn1]; omega)
              (by rw [← hst1]; exact hcp0)
              $$ [Hmeta Hfx Hch Hfo Ha Hlv Hwf']
            · rw [← hst1]; iframe; iframe #
            ihave Hwo : mvcc.watcherOwn key st1 $$ [HminRev Hvict Hcomp Hrest0 Hchf]
            · rw [← hst1]; iunfold mvcc.watcherOwn; simp only [fv]; iframe
            icases mvcc.sw_res_step γ σ v key r' .unsynced st1 (evsw ++ B.evs, hi)
              $$ [$Hst $Hwo $Hmem $Hmw] with ⟨Hst, Hmem⟩
            have hok' := Hl.ok.sync_step hvWu hvST .unsynced st1 (evsw ++ B.evs, hi)
              ⟨by rw [← hst1]; exact fc, by rw [← hst1], by rw [← hst1]; exact fv⟩
              (fun h => by cases h)
            unfold forMapPostcondition
            ileft
            isplitr
            · ipureintro; rfl
            iexists _
            iframe Hm
            iexists v.step key r' .unsynced st1 (evsw ++ B.evs, hi), PBv, Iris.Std.delete PBr key, key
            simp only [named]
            have e1 : (v.step key r' .unsynced st1 (evsw ++ B.evs, hi)).Ws = v.Ws := rfl
            have e2 : (v.step key r' .unsynced st1 (evsw ++ B.evs, hi)).Wu = v.Wu := rfl
            rw [e1, e2]
            iframe Hst Hmem Hsynced Hun Hvm Hbv Hrem Hwbm w s curRev compactionRev maxScanRev reachedCurRev victims wb
            ipureintro
            refine ⟨Hl.step Hkey r' .unsynced st1 (evsw ++ B.evs, hi) PBv _ hok' Hl.bv
              (fun k hk => by
                show (GMap.delete key PBr) !! k = _
                exact GMap.lookup_delete_ne _ (Ne.symm hk))
              (mvcc.SyncVars.settled_step Hl.ok Hl.set hvWu .unsynced st1 (evsw ++ B.evs, hi)
                (fun h => by cases h)
                (fun h => by simp [mvcc.SyncDst.isVictim] at h))
              (fun _ => by rw [hst1m, HCL]; omega), ?_⟩
            first | exact hm' | (simpa using hm')
      · -- the events below the first revision left out
        have hMlen : M < 2 ^ 63 := by omega
        have hMz : sint.Z (W64 (M : Int)) = M := by word
        have hMne : ¬ B.moreRev = W64 0 := by
          rw [hmrM]; intro h
          have := congrArg (fun x : w64 => sint.Z x) h
          simp only [hMz] at this
          rw [show sint.Z (W64 0 : w64) = 0 by decide] at this; omega
        rw [decide_eq_false hMne]
        wp_auto
        have hmD : sint.nat st.minRev ≤ M := by omega
        ihave #Hwf' := mvcc.sw_evsWf_step γ r' γw.lo evsw B.evs (sint.nat st.minRev) M C
          _ hmD (by omega) hloN hevB HrbS $$ [$Hwf $HcertQ $HokQ $HnlC $HrlC $Hdmw]
        have hmodB : ∀ ev ∈ B.evs, (sint.nat st.minRev : Int) ≤ sint.Z ev.kv.modRev ∧
            sint.Z ev.kv.modRev < M := fun ev hev =>
          mvcc.watchEvents_modRev C HCwf.2.1 r' (sint.nat st.minRev) M (by omega) ev
            (by rcases hevB with h | ⟨-, h⟩
                · rw [← h]; exact hev
                · exact h.subset hev)
        wp_apply (hSend γ key γw r' fcs st.ch 1 (1 : Qp).half evsw M _ eps B.evs (DFrac.own 1) [] 1 none iprop(True))
          $$ [Hchf Hlv Ha Hsl HevB] as %b ⟨Hchf, Hlv, Hsl, Ha, -, -, -⟩
        · rw [if_neg hBne]
          iframe Hmeta Hfx Hfo Hch Hchf Hlv Ha Hwf' Hsl HevB
          isplitr
          · iapply mvcc.covPre_nil
          isplitr
          · iapply mvcc.covAuth_nil
          isplitr
          · iapply mvcc.notifiedLent_none
          isplitr
          · iunfold mvcc.revApi; iexists C; iframe HnlC; ipureintro
            show (sint.Z (W64 ((C.length : Int) - 1))).toNat < _
            rw [hcur]; omega
          isplitr
          · ipureintro; intro h; exact absurd h hBne
          isplitr
          · ipureintro; intro h; exact absurd h hBne
          isplitr
          · itrivial
          isplitr
          · ileft; ipureintro; rfl
          ipureintro
          refine ⟨Heplen, rfl, fun _ => rfl, fun ev hev => ?_, fun _ ev hev => ?_⟩
          · have := hmodB ev hev; rw [hcur]; omega
          · have := hmodB ev hev
            have : (sint.nat st.minRev : Int) = sint.Z st.minRev := by
              show ((sint.Z st.minRev).toNat : Int) = _; omega
            omega
        rw [if_neg hBne]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          icases Hsl with ⟨Hsl, HevB⟩
          wp_auto
          wp_apply wp_mapInsert $$ Hvm as Hvm
          (try wp_auto)
          wp_apply (mvcc.watcherGroup.delete.spec_group hDel (mvcc.unsyncedAddr s) v.Wu key r' fcs)
            $$ [$Hun $Hfx] as Hun
          (try wp_auto)
          generalize hst' : ({ st with minRev := B.moreRev, victim := true } :
            mvcc.WatcherSt) = st'
          have hst'm : sint.Z st'.minRev = M := by rw [← hst']; simp only; rw [hmrM]; exact hMz
          have hPBv0 : PBv !! key = none := by
            have := fbv; rw [Hl.bv, GMap.lookup_fmap] at this
            cases h : PBv !! key with
            | none => rfl
            | some _ => rw [h] at this; cases this
          ihave Hmw := mvcc.sw_memberRes_new_victim γ σ v key r' B st' γw fcs evsw M
            hM Hsr hvWs fvo ⟨by rw [hst'm]; omega, by
              show M = (sint.Z st'.minRev).toNat; rw [hst'm]; simp,
              ⟨fun _ => by rw [← hst'], fun ev hev => by
                have := hmodB ev hev
                have : (sint.nat st.minRev : Int) = sint.Z st.minRev := by
                  show ((sint.Z st.minRev).toNat : Int) = _; omega
                rw [hst'm]; omega⟩, hBne⟩
            $$ [Hmeta Hfx Hch Hfo Ha Hlv Hwf']
          · rw [← hst']; iframe; iframe #
          ihave Hwo : mvcc.watcherOwn key st' $$ [HminRev Hvict Hcomp Hrest0 Hchf]
          · rw [← hst']; iunfold mvcc.watcherOwn; iframe
          icases mvcc.sw_res_step γ σ v key r' (.victim B) st' (evsw, M)
            $$ [$Hst $Hwo $Hmem $Hmw] with ⟨Hst, Hmem⟩
          have hok' := Hl.ok.sync_step hvWu hvST (.victim B) st' (evsw, M)
            ⟨by rw [← hst']; exact fc, by rw [← hst'], by rw [← hst']; rfl⟩
            (fun h => by cases h)
          unfold forMapPostcondition
          iright; ileft
          isplitr
          · ipureintro; rfl
          iexists _
          iframe Hm
          iexists v.step key r' (.victim B) st' (evsw, M), <[key := (ebp, B)]> PBv,
            Iris.Std.delete PBr key, key
          simp only [named]
          have e1 : (v.step key r' (.victim B) st' (evsw, M)).Ws = v.Ws := rfl
          have e2 : (v.step key r' (.victim B) st' (evsw, M)).Wu = GMap.delete key v.Wu := rfl
          rw [e1, e2, GMap.fmap_insert]
          iframe Hst Hmem Hsynced Hun Hvm Hrem Hwbm w s curRev compactionRev maxScanRev reachedCurRev victims wb
          isplitl [Hbv Heb Hsl Hcap HevB]
          · iapply (BigSepM.bigSepM_insert (by rw [gmap_get?_eq]; exact hPBv0)).2
            iframe Hbv
            isplitr
            · ipureintro; exact Hebnn
            iunfold mvcc.ownEventBatch
            iexists sl, eps
            iframe Heb Hsl Hcap HevB
            ipureintro; exact Heplen
          ipureintro
          refine ⟨Hl.step Hkey r' (.victim B) st' (evsw, M) _ _ hok'
            (by show <[key := B]> v.Bv = _; rw [Hl.bv, GMap.fmap_insert])
            (fun k hk => by
              show (GMap.delete key PBr) !! k = _
              exact GMap.lookup_delete_ne _ (Ne.symm hk))
            (mvcc.SyncVars.settled_step Hl.ok Hl.set hvWu (.victim B) st' (evsw, M)
              (fun h => by cases h)
              (fun _ => by
                have hle : M ≤ C.length := by omega
                rw [← HCL] at hle; (try simp only); omega))
            (fun h => by cases h), ?_⟩
          first | exact hm' | (simpa using hm')
        · simp only [↓reduceIte]
          wp_auto
          wp_apply HgPA
          (try wp_auto)
          rw [fv]
          wp_auto
          rw [decide_eq_false hMne]
          wp_auto
          generalize hst' : ({ st with minRev := B.moreRev } : mvcc.WatcherSt) = st'
          have hst'm : sint.Z st'.minRev = M := by rw [← hst']; simp only; rw [hmrM]; exact hMz
          ihave Hmw := mvcc.sw_memberRes_new_unsynced γ σ v key r' st' γw fcs (evsw ++ B.evs) M C
            hM Hsr hvWs hvWu ⟨by rw [hst'm]; omega, by
              show M = (sint.Z st'.minRev).toNat; rw [hst'm]; simp⟩
            (by show (sint.Z st'.minRev).toNat ≤ max γw.lo C.length; rw [hst'm]; simp; omega)
            (by rw [← hst']; exact hcp0)
            $$ [Hmeta Hfx Hch Hfo Ha Hlv Hwf']
          · rw [← hst']; iframe; iframe #
          ihave Hwo : mvcc.watcherOwn key st' $$ [HminRev Hvict Hcomp Hrest0 Hchf]
          · rw [← hst']; iunfold mvcc.watcherOwn; simp only [fv]; iframe
          icases mvcc.sw_res_step γ σ v key r' .unsynced st' (evsw ++ B.evs, M)
            $$ [$Hst $Hwo $Hmem $Hmw] with ⟨Hst, Hmem⟩
          have hok' := Hl.ok.sync_step hvWu hvST .unsynced st' (evsw ++ B.evs, M)
            ⟨by rw [← hst']; exact fc, by rw [← hst'], by rw [← hst']; exact fv⟩
            (fun h => by cases h)
          unfold forMapPostcondition
          ileft
          isplitr
          · ipureintro; rfl
          iexists _
          iframe Hm
          iexists v.step key r' .unsynced st' (evsw ++ B.evs, M), PBv, Iris.Std.delete PBr key, key
          simp only [named]
          have e1 : (v.step key r' .unsynced st' (evsw ++ B.evs, M)).Ws = v.Ws := rfl
          have e2 : (v.step key r' .unsynced st' (evsw ++ B.evs, M)).Wu = v.Wu := rfl
          rw [e1, e2]
          iframe Hst Hmem Hsynced Hun Hvm Hbv Hrem Hwbm w s curRev compactionRev maxScanRev reachedCurRev victims wb
          ipureintro
          refine ⟨Hl.step Hkey r' .unsynced st' (evsw ++ B.evs, M) PBv _ hok' Hl.bv
            (fun k hk => by
              show (GMap.delete key PBr) !! k = _
              exact GMap.lookup_delete_ne _ (Ne.symm hk))
            (mvcc.SyncVars.settled_step Hl.ok Hl.set hvWu .unsynced st' (evsw ++ B.evs, M)
              (fun h => by cases h)
              (fun h => by simp [mvcc.SyncDst.isVictim] at h))
            (fun _ => by rw [hst'm, HCL]; omega), ?_⟩
          first | exact hm' | (simpa using hm')
  isplitr
  · imodintro
    iintro %i %key %m' ⟨%Hkey, %Hu⟩ HP
    iNamed HP
    exfalso
    obtain ⟨Hl, hm'⟩ := Hi
    have hk := (Hkset key).1 (List.mem_of_getElem? Hkey)
    rw [← hm'] at hk; rw [Hu] at hk; cases hk
  iintro %m' HP Hm
  iNamed HP
  obtain ⟨Hl, hm'⟩ := Hi
  wp_auto
  wp_apply +noauto (hAddV s st γ σ.vs σ.vbs vm (DFrac.own 1) (GMap.fmap Prod.fst PBv))
    $$ [$HwsAll $Hvf $Hvs $Hvcap $Hvm] as ⟨Hvm, %vs', Hvf, Hvs, Hvcap⟩
  have hsz : (GMap.fmap Prod.fst PBv).size = v.Bv.size := by
    rw [Hl.bv, GMap.map_size_fmap, GMap.map_size_fmap]
  rw [hsz]
  ihave Hvbs : [∗list] x ∈ (if v.Bv.size = 0 then σ.vbs else σ.vbs ++ [vm]).zip
      (if v.Bv.size = 0 then σ.VB else σ.VB ++ [v.Bv]), mvcc.ownWatcherBatch x.1 x.2 $$
      [Hvbs Hvm Hbv]
  · by_cases h0 : v.Bv.size = 0
    · simp only [h0, ↓reduceIte]; iexact Hvbs
    · simp only [h0, ↓reduceIte]
      rw [List.zip_append Hvlen]
      iapply BigSepL.bigSepL_append.2
      iframe Hvbs
      simp only [List.zip_cons_cons, List.zip_nil_right]
      iapply BigSepL.bigSepL_singleton.2
      iunfold mvcc.ownWatcherBatch
      iexists PBv
      iframe Hvm Hbv
      ipureintro; exact Hl.bv
  (try wp_auto)
  let σf : mvcc.WsState := mvcc.WsState.mk σ.Lmu v.Ws v.Wu v.ST σ.Wo σ.M v.E vs'
    (if v.Bv.size = 0 then σ.vbs else σ.vbs ++ [vm])
    (if v.Bv.size = 0 then σ.VB else σ.VB ++ [v.Bv])
  have hvo : ∀ k, σf.victimOf k = (v.st σ).victimOf k := by
    intro k
    rw [mvcc.SyncVars.st_victimOf]
    by_cases h0 : v.Bv.size = 0
    · have hBv : v.Bv = ∅ := GMap.map_size_empty_inv _ h0
      rw [hBv]
      show (if v.Bv.size = 0 then σ.VB else σ.VB ++ [v.Bv]).findSome? _ = _
      rw [if_pos h0]; simp; rfl
    · show (if v.Bv.size = 0 then σ.VB else σ.VB ++ [v.Bv]).findSome? _ = _
      rw [if_neg h0, List.findSome?_append]; simp; rfl
  have hokf : mvcc.WsOk σf := by
    by_cases h0 : v.Bv.size = 0
    · have hBv : v.Bv = ∅ := GMap.map_size_empty_inv _ h0
      exact Hl.ok.sync_final_empty hBv σf rfl rfl rfl rfl rfl rfl rfl
        (show (if v.Bv.size = 0 then σ.VB else σ.VB ++ [v.Bv]) = σ.VB by rw [if_pos h0])
    · refine Hl.ok.congr rfl rfl rfl rfl rfl rfl rfl hvo ?_
      have : σf.VB = (v.st σ).VB := by
        show (if v.Bv.size = 0 then σ.VB else σ.VB ++ [v.Bv]) = σ.VB ++ [v.Bv]; rw [if_neg h0]
      rw [this]; exact Hl.ok.v_one
  have hlen' : (if v.Bv.size = 0 then σ.vbs else σ.vbs ++ [vm]).length =
      (if v.Bv.size = 0 then σ.VB else σ.VB ++ [v.Bv]).length := by
    split <;> simp [Hvlen]
  have hkW : ∀ k, k ∈ keys ↔ (Wc !! k).isSome := by
    intro k; rw [Hkset k, GMap.domSet, GMap.lookup_fmap]; cases Wc !! k <;> simp
  iapply HΦ
  iexists σf
  iframe Hfb HrtR HbucketQ
  isplitl [Hsynced Hun Hvf Hvs Hvcap Hvbs Hst Hmem]
  · iunfold mvcc.swHeld
    simp only [named]
    iframe Hsynced Hun Hvf Hvs Hvcap Hvbs Hst
    isplitr
    · ipureintro; exact hlen'
    iapply (BigSepM.bigSepM_mono (fun {k x} _ => ?_)) $$ Hmem
    rw [mvcc.sw_memberRes_congr γ 1 (v.st σ) σf k x rfl rfl rfl rfl (hvo k).symm rfl]
  isplitl [HcrevQ]
  · have ecr : mvcc.crevUB (GF := GF) { γ.st.idx with nev := p.nev, cmp := p.cmp }
        sync.rfrac.half.half cQ = mvcc.crevUB γ.st.idx sync.rfrac.half.half cQ :=
      mvcc.crevUB_withPhys γ.st p _ _
    irevert HcrevQ; rw [ecr]; iintro HcrevQ; iexact HcrevQ
  ipureintro
  refine ⟨rfl, rfl, rfl, hokf, mvcc.WsState.settled_congr Hl.set rfl rfl rfl rfl rfl rfl hvo,
    fun k hk => ?_, fun k stk hk hu hst => ?_⟩
  · have hnk : k ∉ keys.take keys.length := by
      rw [List.take_length, hkW, hk]; simp
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := Hl.rest k hnk
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [hvo, mvcc.SyncVars.st_victimOf, h5]; simp
  · have := Hl.uns k stk (by rw [List.take_length]; exact (hkW k).2 hk) hu hst
    rw [HCL] at this; exact this

end proof

end EtcdGrove
end Perennial
