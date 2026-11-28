/-
Proof of `Spec/.../mvcc/watchableStore__syncWatchers.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore__syncWatchers
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.watcherGroup__size
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.watcherGroup__choose
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.cohortsByRevision
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore__syncWatcherCohort
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.SyncModel
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.SyncCompactLemmas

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

/-- **`syncWatchers`' cohort loop invariant** (pure part), after the first `n` cohorts of `Cs`:
the lock's state `σi` from the loop's initial `σ0` (after `choose`), with the same notified log,
watchers out and names, its facts, settled; the watchers of no cohort done untouched; the members
of the cohorts done left unsynced below the notified log's length. -/
structure mvcc.SwCLoop (σ0 σi : mvcc.WsState) (Cs : List mvcc.Cohort) (n : Nat) : Prop where
  lmu : σi.Lmu = σ0.Lmu
  wo : σi.Wo = σ0.Wo
  m : σi.M = σ0.M
  ok : mvcc.WsOk σi
  set : σi.settled
  rest : ∀ k, (∀ c ∈ Cs.take n, c.2.2 !! k = none) → σi.ST !! k = σ0.ST !! k ∧
    σi.Wu !! k = σ0.Wu !! k ∧ σi.Ws !! k = σ0.Ws !! k ∧ σi.E !! k = σ0.E !! k ∧
    σi.victimOf k = σ0.victimOf k
  uns : ∀ k st, (∃ c ∈ Cs.take n, (c.2.2 !! k).isSome) → (σi.Wu !! k).isSome →
    σi.ST !! k = some st → sint.Z st.minRev < σ0.Lmu.length

theorem mvcc.SwCLoop.init {σ0 : mvcc.WsState} (Cs : List mvcc.Cohort) (hok : mvcc.WsOk σ0)
    (hset : σ0.settled) : mvcc.SwCLoop σ0 σ0 Cs 0 :=
  ⟨rfl, rfl, rfl, hok, hset, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ h => by simp at h⟩

/-- A cohort is in no earlier one (`CDisj`). -/
theorem mvcc.sw_cohort_fresh {Cs : List mvcc.Cohort} (hd : mvcc.CDisj Cs) {n : Nat}
    {c : mvcc.Cohort} (hc : Cs[n]? = some c) {k : Loc} (hk : (c.2.2 !! k).isSome) :
    ∀ c' ∈ Cs.take n, c'.2.2 !! k = none := by
  intro c' hc'
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hc'
  have hjn : j < n := by
    have := (List.getElem?_eq_some_iff.1 hj).1; simp at this; omega
  rw [List.getElem?_take, ite_eq_left hjn] at hj
  cases e : c'.2.2 !! k with
  | none => rfl
  | some _ => exact absurd (hd j n c' c k hj hc (by rw [e]; rfl) hk) (Nat.ne_of_lt hjn)

theorem mvcc.SwCLoop.step {σ0 σi σ' : mvcc.WsState} {Cs : List mvcc.Cohort} {n : Nat}
    (h : mvcc.SwCLoop σ0 σi Cs n) (hd : mvcc.CDisj Cs) {c : mvcc.Cohort} (hc : Cs[n]? = some c)
    {C : mvcc.Log} (hC : σ0.Lmu = C) (hp : mvcc.CohortPost σi σ' C c.2.2) :
    mvcc.SwCLoop σ0 σ' Cs (n + 1) := by
  have htk : Cs.take (n + 1) = Cs.take n ++ [c] := by rw [List.take_add_one, hc]; rfl
  refine ⟨hp.lmu.trans h.lmu, hp.wo.trans h.wo, hp.m.trans h.m, hp.ok, hp.set, fun k hk => ?_,
    fun k st hk hu hs => ?_⟩
  · rw [htk] at hk
    have h1 := hp.rest k (hk c (List.mem_append_right _ (List.mem_singleton_self _)))
    have h2 := h.rest k (fun c' hc' => hk c' (List.mem_append_left _ hc'))
    obtain ⟨a1, a2, a3, a4, a5⟩ := h1
    obtain ⟨b1, b2, b3, b4, b5⟩ := h2
    exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5⟩
  · rw [htk] at hk
    obtain ⟨c', hc', hk'⟩ := hk
    rcases List.mem_append.1 hc' with hc' | hc'
    · have hnc : c.2.2 !! k = none := by
        cases e : c.2.2 !! k with
        | none => rfl
        | some _ =>
          have := mvcc.sw_cohort_fresh hd hc (k := k) (by rw [e]; rfl) c' hc'
          rw [this] at hk'; cases hk'
      obtain ⟨a1, a2, -⟩ := hp.rest k hnc
      rw [a1] at hs; rw [a2] at hu
      exact h.uns k st ⟨c', hc', hk'⟩ hu hs
    · simp at hc'; subst hc'
      rw [hC]; exact hp.uns k st hk' hu hs

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem mvcc.watchableStore.syncWatchers.wp_proof
    (hSize : mvcc.watcherGroup.size.spec (GF := GF) (hG := hG))
    (hChoose : mvcc.watcherGroup.choose.spec (GF := GF) (hG := hG))
    (hCbr : mvcc.cohortsByRevision.spec (GF := GF) (hG := hG))
    (hCohort : mvcc.watchableStore.syncWatcherCohort.spec (GF := GF) (hG := hG)) :
    mvcc.watchableStore.syncWatchers.spec (GF := GF) (hG := hG) := by
  intro s st γ
  wp_start as ⟨#Hws, HR⟩
  ihave #HwsAll : mvcc.isWatchableStore s st γ $$ []
  · iexact Hws
  iunfold mvcc.isWatchableStore at Hws
  iNamed Hws
  ihave Hmi : (mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hmi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HwbM, -, ⟨%gS, #HgS, #HgSS⟩,
    ⟨%gP, #HgP, #HgPS⟩, -, #HmaxW, -, ⟨%gS', #HgS', #HgSet⟩, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold mvcc.watchReader at HR
  icases HR with ⟨Hsr0, Hmur⟩
  iunfold mvcc.storeReader at Hsr0; iunfold mvcc.storeReaderC at Hsr0
  iNamedSuffix Hsr0 "R"
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply +noauto sync.RWMutex.wp_Lock_guard $$ [$Hmu] as ⟨Hwl, HP⟩
  wp_auto_lc 1
  imod (lc_fupd_elim_later (E := ⊤) (P := mvcc.watchStoreInv s γ 1)) $$ Hlc1 HP with HP
  iunfold mvcc.watchStoreInv at HP
  icases HP with ⟨%σ, HP, Hrel, Hwsf, %HsetR⟩
  obtain ⟨Hset, Hsrb, Hurst⟩ := HsetR
  iunfold mvcc.watchStoreBody at HP
  iNamed HP
  icases mvcc.watchBudget_bound _ _ _ $$ Hwt with ⟨Hwt, %HMb⟩
  icombine HgS HgS' gives %HgEq
  wp_apply (hSize (mvcc.unsyncedAddr s) σ.Wu 1) $$ [$Hunsynced] as ⟨Hunsynced, %HszWu⟩
  wp_if_destruct
  · -- no unsynced watcher
    ihave HP : mvcc.watchStoreBody s γ 1 σ $$ [Hσ Hwlog Hsynced Hunsynced Hvf Hvs Hvcap Hvbs Hst Hwo
        Hmeta Hwt Hmem]
    · iunfold mvcc.watchStoreBody; simp only [named]; iframe; iframe #; ipureintro; exact ⟨Hvlen, Hok⟩
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hwl HP Hrel Hwsf]
    · inext; iunfold mvcc.watchStoreInv; iexists σ; iframe HP Hrel Hwsf; ipureintro; exact ⟨Hset, Hsrb, Hurst⟩
    (try wp_auto)
    iapply HΦ
    iunfold mvcc.watchReader
    iframe Hmur
    iunfold mvcc.storeReader; iunfold mvcc.storeReaderC
    simp only [named]
    iframe
  -- (M2, the storage side) an unsynced watcher: the store is frozen (`wsWatchFrozen`; until then
  -- `isWatchableStore`'s `crevFrozen`, now by the mode)
  ihave #Hs0 : mvcc.isStore st γ.st $$ []
  · iexact Hs
  iunfold mvcc.isStore at Hs
  iNamedSuffix Hs "S"
  -- the inner store's fields: the watchable store's share (D22 receiver epochs, S3)
  iunfold mvcc.wsFields at Hwsf
  icases Hwsf with ⟨%st', #Hst', Hwsf, Hwsd⟩
  ihave #Hstp : s.[watchableStore, go!"store"] ↦□ st $$ []
  · iunfold mvcc.isWatchableStore at HwsAll; iNamed HwsAll; iexact Hst
  icombine Hstp Hst' gives %Hsteq
  subst Hsteq
  -- the share at the current physical names `p` (D22 receiver epochs, S5b): the backend's reads
  -- are at `γ.st.withPhys p`
  iunfold mvcc.fieldShare at Hwsf
  icases Hwsf with ⟨%p, %o, Hwsf⟩
  wp_apply +noauto sync.RWMutex.wp_RLock $$ [$HrevMuR] as ⟨Hrl, HQ⟩
  wp_auto_lc 2
  imod (lc_fupd_elim_later (E := ⊤) (P := mvcc.revMuInv st γ.st sync.rfrac)) $$ Hlc1 HQ with HQ
  icases mvcc.revMuInv_open_share st γ.st p _ _ o $$ [HQ Hwsf Hwsd] with ⟨HQ, HrstR, Hwsf, Hwsd⟩
  · iframe HQ Hwsf Hwsd
  -- a slot of the readers' pool, for the snapshot's backend token: checked out under the watchable
  -- store's lock, with its deposit (D22 receiver epochs, S5a), at the share's pin (S5b)
  iunfold mvcc.fieldShareAt at Hwsf
  iNamed Hwsf
  imod mvcc.readerPool_checkout_ws_p γ.st p _ o $$ Hlc2 HpoolS Hcur HtkR [Hwsd] with ⟨Hslot, Htkw, Hcur⟩
  · iunfold mvcc.wsDep; iexact Hwsd
  iunfold mvcc.idxSlot at Hslot
  icases Hslot with ⟨HtiP, HrtR⟩
  ihave #HphS := Hph
  iunfold mvcc.physOk at HphS
  iNamedSuffix HphS "S"
  iunfold mvcc.storeFields at Hflds
  iNamed Hflds
  iunfold mvcc.revMuBody at HQ
  icases HQ with ⟨%C, %ntok, %cQ, HQ⟩
  iNamedSuffix HQ "Q"
  -- (watches across a compaction) the compaction revision `cQ`; a member `choose` marks compacted
  -- is behind it (`crevLb`); (per watcher, 2026-11-05) the API's lower bound of it, for a doomed
  -- member's witness
  icases mvcc.slotX_crevLb γ.st _ C cQ $$ HXQ with ⟨HXQ, #HcLbQ⟩
  icases mvcc.crevUB_get_lb _ _ _ $$ HcrevQ with ⟨HcrevQ, #HlbQ⟩
  icases persistent_entails_right (mvcc.idxLogAuth_cert_prefix _ _ _ _) $$ [$HlogQ $Hcert]
    with ⟨%HpC, HlogQ, -⟩
  -- under `s.mu`, the committed log is the notified one (unit W-K)
  icases persistent_entails_right (mvcc.wlogQ_auth_agree (GF := GF) γ _ _ σ.Lmu C) $$
    [$Hwlog $HlogQ] with ⟨%HCL, Hwlog, HlogQ⟩
  -- (D25) the committed log is released
  iunfold mvcc.relAuth at Hrel
  icases Hrel with ⟨Hrel, Hslot⟩
  icases mvcc.wsSlot_nlLb γ 1 σ.Lmu $$ Hslot with ⟨Hslot, #HnlQ⟩
  -- (per watcher, 2026-11-05) a member reading from `cQ` when revision `cQ` changes a key twice is
  -- past its exactness condition (`doomed`)
  ihave #Hdm : □ (∀ lo : Nat, ⌜¬ api.onceUpTo C lo cQ⌝ -∗ mvcc.doomed γ lo) $$ []
  · iintro !> %lo %hn
    iunfold mvcc.doomed
    iexists σ.Lmu, cQ
    iframe HnlQ HcLbQ
    ipureintro; rw [← HCL]; exact hn
  ihave #HrlC0 := monoNatLbOwn_get γ.rel 1 _ $$ Hrel
  ihave Hrel : mvcc.relAuth γ 1 σ.Lmu $$ [Hrel Hslot]
  · iunfold mvcc.relAuth; iframe Hrel Hslot
  ihave #HrlC : mvcc.relLb γ C.length $$ []
  · iunfold mvcc.relLb; rw [HCL]; iexact HrlC0
  ihave #HnlC : api.nlLb γ.st.api C $$ []
  · rw [← HCL]; iexact HnlQ
  wp_auto
  -- the unsynced members' states, for `choose`
  icases persistent_entails_right (mvcc.sw_unsynced_bounds γ σ Hok _ C) $$ [$Hmem $HlogQ]
    with ⟨%Hbd, Hmem, HlogQ⟩
  icases persistent_entails_right (mvcc.sw_unsynced_cmp γ σ Hok _ cQ HcQ.1) $$ [$Hmem $HcrevQ]
    with ⟨%Hcmp0, Hmem, HcrevQ⟩
  have hCne : 1 ≤ C.length := List.length_pos_iff.2 HneQ
  have hClt : C.length < 2 ^ 63 := by
    have := HbudgetQ; omega
  icases (mvcc.sw_bigSepM_split (fun k _ => (σ.Wu !! k).isSome) σ.ST _).1 $$ Hst with ⟨Hstu, Hstr⟩
  icases (mvcc.sw_bigSepM_split (fun k _ => (σ.Wu !! k).isSome) σ.ST _).1 $$ Hmem with ⟨Hmemu, Hmemr⟩
  have hSTu : ∀ k, (Iris.Std.PartialMap.filter (fun k _ => (σ.Wu !! k).isSome) σ.ST : GMap Loc mvcc.WatcherSt) !! k =
      if (σ.Wu !! k).isSome then σ.ST !! k else none := by
    intro k; rw [mvcc.sw_filter_lookup]; cases σ.ST !! k <;> cases (σ.Wu !! k).isSome <;> rfl
  generalize hSTuD : (Iris.Std.PartialMap.filter (fun k _ => (σ.Wu !! k).isSome) σ.ST : GMap Loc mvcc.WatcherSt) = STu at hSTu ⊢
  have hcur : sint.Z (W64 ((C.length : Int) - 1)) = (C.length : Int) - 1 := by word
  have hcQ : sint.Z (W64 cQ : w64) = cQ := by have := HbudgetQ; word
  have hcur1 : sint.Z (W64 ((C.length : Int) - 1) + W64 1) = (C.length : Int) := by
    have := HbudgetQ; word
  -- (watches across a compaction) the members' parts of `choose`'s compaction sends
  ihave Hmemu := BigSepM.bigSepM_mono (Φ := fun k x => mvcc.memberRes (GF := GF) γ 1 σ k x)
      (Ψ := fun k x => iprop((if decide (sint.Z x.minRev < sint.Z (W64 cQ : w64)) then
          mvcc.cmpSendPre γ k x.ch (1 : Qp).half else iprop(True)) ∗
        ((if decide (sint.Z x.minRev < sint.Z (W64 cQ : w64)) then
          mvcc.cmpSendPre γ k x.ch (1 : Qp).half else iprop(True)) -∗ mvcc.memberRes γ 1 σ k x)))
      (fun {k x} hk => by
        have hk' : STu !! k = some x := hk
        rw [hSTu] at hk'
        split at hk'
        · rename_i hu
          exact mvcc.memberRes_cmp_split γ σ k x (W64 cQ) (Or.inr (Or.inl hu))
        · cases hk') $$ Hmemu
  irevert Hmemu
  rw [BigSepM.bigSepM_sep_eq]
  iintro ⟨Hpre, Hwands⟩
  wp_apply (hChoose γ (1 : Qp).half (mvcc.unsyncedAddr s) σ.Wu STu (W64 512) (W64 ((C.length : Int) - 1))
      (W64 cQ))
    $$ [$Hunsynced Hstu Hpre] as %g %minRev Hch
  · iunfold mvcc.ownStates; iframe Hstu Hpre
    isplitr
    · rw [hcQ]; iunfold mvcc.cmpPerm; iframe HpermQ HcLbQ
    ipureintro
    refine ⟨⟨fun w hw => ?_, fun w st hw => ?_⟩, by have := Hok.wu_size; omega⟩
    · rw [hSTu, if_pos hw]; exact Hok.live_st w (Or.inr (Or.inl hw))
    · rw [hSTu] at hw
      split at hw
      · rename_i hu
        have := (Hbd w st hw hu).1
        -- at or below `curRev`, or restoring (D22 receiver epochs, S6: `WsState.unsRst`)
        refine ⟨this, ?_⟩
        rcases Hurst w st hu hw with h | h
        · left; rw [hcur]; rw [← HCL] at h; omega
        · right; exact h
      · cases hw
  icases Hch with ⟨%W0, %Cm, %HWC, Hbr, Hstu, Hpre, %hminR⟩
  obtain ⟨hW0sub, hCm⟩ := HWC
  -- (watches across a compaction) the members sent the compaction response (`Cm`) left the chosen
  -- group (`W'`), and in the group branch the unsynced one; the chosen are at most 512
  ihave Hbr : ∃ (self : Bool), ⌜(self = true → g = mvcc.unsyncedAddr s ∧ W0 = σ.Wu) ∧
      GMap.size W0 ≤ 512⌝ ∗
      mvcc.ownWatcherGroup g (Iris.Std.PartialMap.filter (fun w _ => !(Cm !! w).isSome) W0) ∗
      (if self then iprop(True) else mvcc.ownWatcherGroup (mvcc.unsyncedAddr s) σ.Wu) $$ [Hbr]
  · icases Hbr with (⟨%H1, Hg⟩ | ⟨%H2, Hun, Hg⟩)
    · iexists true
      obtain ⟨rfl, rfl, hsz⟩ := H1
      iframe Hg
      isplitr
      · have h512 : sint.Z (W64 512 : w64) = 512 := by decide
        ipureintro; exact ⟨fun _ => ⟨rfl, rfl⟩, by omega⟩
      simp only [↓reduceIte]; itrivial
    · iexists false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe Hg Hun
      have h512 : sint.Z (W64 512 : w64) = 512 := by decide
      ipureintro
      constructor
      · first | trivial | (intro h; cases h)
      · omega
  icases Hbr with ⟨%self, ⟨%hself0, %HszW0⟩, Hg, Hun⟩
  generalize hW'D : (Iris.Std.PartialMap.filter (fun w _ => !(Cm !! w).isSome) W0 :
    GMap Loc mvcc.WatchRange) = W'
  have hW'0 : ∀ w r, W' !! w = some r → W0 !! w = some r ∧ (Cm !! w).isSome = false := by
    intro w r h
    rw [← hW'D, mvcc.sw_filter_lookup] at h
    cases h0 : W0 !! w with
    | none => rw [h0] at h; cases h
    | some r0 =>
      rw [h0] at h
      cases hc : (Cm !! w).isSome
      · simp only [hc, Bool.not_false, ↓reduceIte, Option.bind_some, Option.some.injEq] at h
        exact ⟨by rw [h], rfl⟩
      · simp [hc] at h
  have hCmWu : ∀ w, (Cm !! w).isSome → (σ.Wu !! w).isSome := by
    intro w hw
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (hCm w hw).1
    rw [hW0sub w r hr]; rfl
  have hW0dom : ∀ k, (domSet W0 !! k).isSome → (σ.Wu !! k).isSome := by
    intro k hk
    have hk' : (W0 !! k).isSome := by rw [GMap.domSet, GMap.lookup_fmap] at hk; simpa using hk
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hk'
    rw [hW0sub k r hr]; rfl
  generalize hWu1D : (if self then W' else σ.Wu) = Wu1
  have hWu1 : ∀ w, Wu1 !! w = σ.Wu !! w ∨ ((Cm !! w).isSome ∧ Wu1 !! w = none) := by
    intro w
    rw [← hWu1D]
    cases hs : self
    · left; rfl
    · obtain ⟨-, hW0⟩ := hself0 hs
      simp only [↓reduceIte]
      rw [← hW'D, mvcc.sw_filter_lookup, hW0]
      cases hc : (Cm !! w).isSome
      · left; cases σ.Wu !! w <;> simp [hc]
      · right; refine ⟨rfl, ?_⟩; cases σ.Wu !! w <;> simp [hc]
  have hself : self = true → g = mvcc.unsyncedAddr s ∧ W' = Wu1 := by
    intro hs; refine ⟨(hself0 hs).1, ?_⟩; rw [← hWu1D, hs]; rfl
  have hW'Wu : ∀ w r, W' !! w = some r → σ.Wu !! w = some r :=
    fun w r h => hW0sub w r (hW'0 w r h).1
  have hW'Wu1 : ∀ w r, W' !! w = some r → Wu1 !! w = some r := by
    intro w r h
    rcases hWu1 w with e | ⟨hc, -⟩
    · rw [e]; exact hW'Wu w r h
    · rw [(hW'0 w r h).2] at hc; cases hc
  -- (D22 receiver epochs, S6; watches across a compaction) the states after `choose` (restore
  -- reset, compaction responses): the chosen members' (`STu'`) and all (`ST0`), the loop's initial
  -- ones
  generalize hSTu'D : mvcc.chooseCmp Cm (mvcc.chooseRst (W64 ((C.length : Int) - 1)) (domSet W0) STu)
    = STu'
  have hSTu' : ∀ k, STu' !! k =
      (STu !! k).map (mvcc.chooseF (W64 ((C.length : Int) - 1)) (domSet W0) Cm k) := by
    intro k; rw [← hSTu'D, mvcc.chooseCmp_chooseRst_lookup]
  generalize hST0D : mvcc.chooseCmp Cm (mvcc.chooseRst (W64 ((C.length : Int) - 1)) (domSet W0) σ.ST)
    = ST0
  have hST0 : ∀ k, ST0 !! k =
      (σ.ST !! k).map (mvcc.chooseF (W64 ((C.length : Int) - 1)) (domSet W0) Cm k) := by
    intro k; rw [← hST0D, mvcc.chooseCmp_chooseRst_lookup]
  have hW'ST : ∀ w, (W' !! w).isSome → ∃ st, STu' !! w = some st ∧ ST0 !! w = some st := by
    intro w hw
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hw
    have hu : (σ.Wu !! w).isSome := by rw [hW'Wu w r hr]; rfl
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 (Hok.live_st w (Or.inr (Or.inl hu)))
    exact ⟨_, by rw [hSTu', hSTu, if_pos hu, hst]; rfl, by rw [hST0, hst]; rfl⟩
  have Hbd0 : ∀ w st, ST0 !! w = some st → (σ.Wu !! w).isSome →
      0 ≤ sint.Z st.minRev ∧ ∀ γw, σ.M !! w = some γw → sint.nat st.minRev ≤ max γw.lo C.length := by
    intro w st hs hu
    rw [hST0] at hs
    cases h0 : σ.ST !! w with
    | none => rw [h0] at hs; cases hs
    | some st0 =>
      rw [h0] at hs
      simp only [Option.map_some, Option.some.injEq] at hs
      have e : st.minRev = st0.minRev := by rw [← hs]; simp
      rw [e]; exact Hbd w st0 h0 hu
  iunfold mvcc.ownStates at Hstu
  have hsplit1 : (Iris.Std.PartialMap.filter (fun k _ => (σ.Wu !! k).isSome) ST0 :
      GMap Loc mvcc.WatcherSt) = STu' := by
    refine GMap.ext (fun k => ?_)
    show (Iris.Std.PartialMap.filter (fun k _ => (σ.Wu !! k).isSome) ST0 : GMap Loc mvcc.WatcherSt) !! k
      = STu' !! k
    rw [mvcc.sw_filter_lookup, hST0, hSTu', hSTu]
    cases (σ.Wu !! k).isSome <;> cases σ.ST !! k <;> rfl
  have hsplit2 : (Iris.Std.PartialMap.filter (fun k x => !(fun k _ => (σ.Wu !! k).isSome) k x) ST0 :
      GMap Loc mvcc.WatcherSt) =
      Iris.Std.PartialMap.filter (fun k x => !(fun k _ => (σ.Wu !! k).isSome) k x) σ.ST := by
    refine GMap.ext (fun k => ?_)
    show (Iris.Std.PartialMap.filter _ ST0 : GMap Loc mvcc.WatcherSt) !! k =
      (Iris.Std.PartialMap.filter _ σ.ST : GMap Loc mvcc.WatcherSt) !! k
    rw [mvcc.sw_filter_lookup, mvcc.sw_filter_lookup, hST0]
    cases hu : (σ.Wu !! k).isSome
    · have hd : (domSet W0 !! k).isSome = false := by
        cases h : (domSet W0 !! k).isSome
        · rfl
        · have := hW0dom k h; rw [hu] at this; cases this
      have hc : (Cm !! k).isSome = false := by
        cases h : (Cm !! k).isSome
        · rfl
        · have := hCmWu k h; rw [hu] at this; cases this
      cases σ.ST !! k with
      | none => rfl
      | some st0 =>
        simp only [Option.map_some, mvcc.chooseF_of _ _ _ _ _ hd hc, Option.bind_some, hu]
    · cases σ.ST !! k <;> simp [hu]
  ihave Hst := (mvcc.sw_bigSepM_split (fun k _ => (σ.Wu !! k).isSome) ST0 _).2 $$ [Hstu Hstr]
  · rw [hsplit1, hsplit2]; iframe
  -- (watches across a compaction) the members' resources back from `choose`'s sends, in the state
  -- after it: the ones marked compacted behind the compaction revision
  icombine Hpre Hwands as Hpw
  irevert Hpw
  rw [BigSepM.bigSepM_sep_eq_symm]
  iintro Hpw
  ihave Hmemu : [∗map] k ↦ x ∈ STu, mvcc.memberRes (GF := GF) γ 1 σ k x $$ [Hpw]
  · iapply (BigSepM.bigSepM_mono (fun {k x} _ => by iintro ⟨H1, H2⟩; iapply H2 $$ H1)) $$ Hpw
  ihave Hmem := (mvcc.sw_bigSepM_split (fun k _ => (σ.Wu !! k).isSome) σ.ST _).2 $$ [Hmemu Hmemr]
  · rw [hSTuD]; iframe
  -- the lock's facts in the state after `choose`
  have hcm := (mvcc.WsOk.cmpSt (Hok.chooseRst_ST (W64 ((C.length : Int) - 1)) (domSet W0)) Cm Wu1
    hCmWu hWu1)
  have hX1 : ({ σ with Wu := Wu1, ST := ST0 } : mvcc.WsState) =
      ({ σ with ST := mvcc.chooseRst (W64 ((C.length : Int) - 1)) (domSet W0) σ.ST } :
        mvcc.WsState).cmpSt Cm Wu1 := by rw [← hST0D]; rfl
  have hok1 : mvcc.WsOk { σ with Wu := Wu1, ST := ST0 } := by rw [hX1]; exact hcm.1
  have hlive1 : ∀ k, ({ σ with Wu := Wu1, ST := ST0 } : mvcc.WsState).live k ↔ σ.live k := by
    intro k; rw [hX1]; exact (hcm.2 k).trans (mvcc.chooseRst_live σ _ _ k)
  have hset1 : ({ σ with Wu := Wu1, ST := ST0 } : mvcc.WsState).settled := by
    rw [hX1]; exact mvcc.WsState.settled_cmpSt (mvcc.WsState.settled_chooseRst Hset _ _) Cm Wu1
  -- the loop's initial state `σ0`: `σ` after `choose` (restore reset, compaction responses)
  ihave Hmem : [∗map] k ↦ x ∈ ST0, mvcc.memberRes (GF := GF) γ 1 { σ with Wu := Wu1, ST := ST0 } k x $$ [Hmem]
  · iapply (show ([∗map] k ↦ x ∈ mvcc.gmapMapK (mvcc.chooseF (W64 ((C.length : Int) - 1)) (domSet W0) Cm)
        σ.ST, mvcc.memberRes (GF := GF) γ 1 { σ with Wu := Wu1, ST := ST0 } k x) ⊢
        [∗map] k ↦ x ∈ ST0, mvcc.memberRes γ 1 { σ with Wu := Wu1, ST := ST0 } k x
      from by rw [← mvcc.chooseCmp_chooseRst]; (try rw [hST0D]))
    iapply (mvcc.bigSepM_gmapMapK _ _ _).2
    iapply BigSepM.bigSepM_impl $$ Hmem
    imodintro
    iintro %k %x %hk H
    have hk' : σ.ST !! k = some x := hk
    cases hu : (σ.Wu !! k).isSome
    · -- not unsynced: untouched
      have hd : (domSet W0 !! k).isSome = false := by
        cases h : (domSet W0 !! k).isSome
        · rfl
        · have := hW0dom k h; rw [hu] at this; cases this
      have hc : (Cm !! k).isSome = false := by
        cases h : (Cm !! k).isSome
        · rfl
        · have := hCmWu k h; rw [hu] at this; cases this
      rw [mvcc.chooseF_of _ _ _ _ _ hd hc]
      have h1 : (Wu1 !! k).isSome = (σ.Wu !! k).isSome := by
        rcases hWu1 k with e | ⟨hc', -⟩
        · rw [e]
        · rw [hc] at hc'; cases hc'
      have h2 : ST0 !! k = σ.ST !! k := by
        simp only [hST0, hk', Option.map_some, mvcc.chooseF_of _ _ _ _ _ hd hc]
      iapply (mvcc.memberRes_congr γ 1 σ { σ with Wu := Wu1, ST := ST0 } k x rfl rfl h1 rfl rfl h2)
        $$ H
    · -- unsynced: marked compacted only behind the compaction revision
      have hws0 : σ.Ws !! k = none := by
        cases h : σ.Ws !! k with
        | none => rfl
        | some _ => have := Hok.ws_wu k (by rw [h]; rfl); rw [this] at hu; cases hu
      iapply (mvcc.memberRes_cmpSt γ σ { σ with Wu := Wu1, ST := ST0 } k x _ cQ rfl rfl rfl rfl hws0 hu (Hok.wu_v k hu)
        ((hlive1 k).2 (Or.inr (Or.inl hu))) (mvcc.chooseF_minRev _ _ _ _ _)
        (mvcc.chooseF_ch _ _ _ _ _) (fun hc => ?_))
      · rcases mvcc.chooseF_compacted _ _ _ _ _ hc with h | h
        · exact Or.inl h
        · obtain ⟨-, st1, hst1, hlt⟩ := hCm k h
          rw [hSTu, if_pos hu, hk'] at hst1; cases hst1
          right; rw [hcQ] at hlt; exact hlt
      isplitl [H]
      · iexact H
      iexact HlbQ
  generalize hσ0D : ({ σ with Wu := Wu1, ST := ST0 } : mvcc.WsState) = σ0 at hok1 hlive1 hset1 ⊢
  -- the unsynced group, back from `choose`
  ihave Hunsynced : mvcc.ownWatcherGroup (mvcc.unsyncedAddr s) Wu1 ∗
      (if self then iprop(True) else mvcc.ownWatcherGroup g W') $$ [Hun Hg]
  · cases hs : self
    · have e : Wu1 = σ.Wu := by rw [← hWu1D, hs]; rfl
      rw [e]; simp only [Bool.false_eq_true, ↓reduceIte]; iframe Hun Hg
    · obtain ⟨hg, hW⟩ := hself hs
      rw [← hW, ← hg]; simp only [↓reduceIte]; iframe Hg
  icases Hunsynced with ⟨Hunsynced, Hg⟩
  have hszW' : GMap.size W' ≤ 2 ^ 62 := by
    have : GMap.size W' ≤ GMap.size W0 :=
      mvcc.gmap_size_le_of_dom _ _ (fun w hw => by
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hw; rw [(hW'0 w r hr).1]; rfl)
    omega
  have hW'ST0 : ∀ w, (W' !! w).isSome → (ST0 !! w).isSome := by
    intro w hw; obtain ⟨st, -, h⟩ := hW'ST w hw; rw [h]; rfl
  have hW'nn : ∀ w st, (W' !! w).isSome → ST0 !! w = some st → 0 ≤ sint.Z st.minRev := by
    intro w st hw hs
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hw
    exact (Hbd0 w st hs (by rw [hW'Wu w r hr]; rfl)).1
  -- the cohorts
  ihave Hgself : (if self then mvcc.ownWatcherGroup g W' -∗ mvcc.ownWatcherGroup (mvcc.unsyncedAddr s) Wu1
      else iprop(True)) ∗ mvcc.ownWatcherGroup g W' ∗
      (if self then iprop(True) else mvcc.ownWatcherGroup (mvcc.unsyncedAddr s) Wu1) $$ [Hunsynced Hg]
  · cases hs : self
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iframe Hg Hunsynced
    · obtain ⟨hg, hW⟩ := hself hs
      simp only [↓reduceIte]
      rw [hg, hW]
      isplitr
      · iintro H; iexact H
      iframe Hunsynced
  icases Hgself with ⟨Hgback, Hg, Hun⟩
  (try wp_auto)
  wp_apply (hCbr g W' ST0 (W64 cQ)) $$ [$Hg $Hst] as %cs ⟨Hg, Hst, %Cs, Hcs, Hgs, %HCs⟩
  · ipureintro; exact ⟨hW'ST0, hW'nn, hszW'⟩
  ihave Hunsynced : mvcc.ownWatcherGroup (mvcc.unsyncedAddr s) Wu1 $$ [Hgback Hg Hun]
  · cases hs : self
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]; iexact Hun
    · simp only [hs, ↓reduceIte]; iapply Hgback $$ Hg
  have hσ0Lmu : σ0.Lmu = σ.Lmu := by rw [← hσ0D]
  have hσ0M : σ0.M = σ.M := by rw [← hσ0D]
  have hσ0Wu : σ0.Wu = Wu1 := by rw [← hσ0D]
  have hσ0ST : σ0.ST = ST0 := by rw [← hσ0D]
  ihave Hheld : mvcc.swHeld s γ σ0 $$ [Hsynced Hunsynced Hvf Hvs Hvcap Hvbs Hst Hmem]
  · rw [← hσ0D]; iunfold mvcc.swHeld; simp only [named]
    iframe Hsynced Hunsynced Hvf Hvs Hvcap Hvbs Hst Hmem
    ipureintro; exact Hvlen
  ihave #HctxS : mvcc.swScanCtx s st γ p o C cQ $$ []
  · iunfold mvcc.swScanCtx; iframe #
  have hcp : ∀ w r st, W' !! w = some r → ST0 !! w = some st → cQ ≤ sint.Z st.minRev →
      st.compacted = false := by
    intro w r st hr h2 hq
    have hσWu : σ.Wu !! w = some r := hW'Wu w r hr
    cases h1 : σ.ST !! w with
    | none => rw [hST0, h1] at h2; cases h2
    | some st1 =>
      rw [hST0, h1] at h2
      simp only [Option.map_some, Option.some.injEq] at h2
      cases hc : st.compacted
      · rfl
      · exfalso
        rw [← h2] at hc
        rcases mvcc.chooseF_compacted _ _ _ _ _ hc with h | h
        · have := Hcmp0 w st1 h1 (by rw [hσWu]; rfl) h
          have e : st.minRev = st1.minRev := by rw [← h2]; simp
          rw [e] at hq; omega
        · rw [(hW'0 w r hr).2] at h; cases h
  ihave IH : iprop(∃ (n : w64) (cv : revCohort) (σi : mvcc.WsState),
      "i" ∷ i_ptr ↦ n ∗ "c" ∷ c_ptr ↦ cv ∗ "s" ∷ s_ptr ↦ s ∗
      "curRev" ∷ curRev_ptr ↦ W64 ((C.length : Int) - 1) ∗
      "compactionRev" ∷ compactionRev_ptr ↦ W64 cQ ∗
      "Hcs" ∷ cs ↦* List.map (fun c => revCohort.mk c.1 c.2.1) Cs ∗
      "Hgs" ∷ ([∗list] c ∈ Cs.drop (sint.nat n), mvcc.ownWatcherGroup c.2.1 c.2.2) ∗
      "Hheld" ∷ mvcc.swHeld s γ σi ∗
      "Hfb" ∷ st.[store, go!"b"] ↦{DFrac.own (1 : Qp).half.half} o.b ∗
      "HrtR" ∷ mvcc.storeRT (γ.st.withPhys p) ∗
      "HcrevQ" ∷ mvcc.crevUB γ.st.idx sync.rfrac.half.half cQ ∗
      "HbucketQ" ∷ mvcc.bucketViewL (γ.st.withPhys p) sync.rfrac.half C ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.nat n ≤ Cs.length ∧ mvcc.SwCLoop σ0 σi Cs (sint.nat n)⌝)
    $$ [i c s curRev compactionRev Hcs Hgs Hheld Hfb HrtR HcrevQ HbucketQ]
  · iexists W64 0, _, σ0
    simp only [named]
    iframe
    ipureintro; exact ⟨by decide, by simp, mvcc.SwCLoop.init Cs hok1 hset1⟩
  wp_for IH
  wp_if_destruct
  · ihave %Hcsl := ownSlice_len _ _ _ $$ Hcs
    simp only [List.length_map] at Hcsl
    have Hif' : sint.Z n < sint.Z cs.len := Hif
    have Hlt : sint.nat n < Cs.length := by rw [Hcsl.1]; word
    obtain ⟨c0, Hc0⟩ : ∃ c0, Cs[sint.nat n]? = some c0 := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z cs.len := ⟨Hn.1, Hif'⟩
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index cs (sint.Z n) _ (DFrac.own 1) (revCohort.mk c0.1 c0.2.1) Hn.1
      $$ [Hcs] as Hcs
    · iframe; ipureintro; simp [Hc0]
    have hdrop : Cs.drop (sint.nat n) = c0 :: Cs.drop (sint.nat n + 1) := by
      rw [List.drop_eq_getElem_cons Hlt]; congr 1
      exact (List.getElem?_eq_some_iff.1 Hc0).2
    irevert Hgs; rw [hdrop]; iintro Hgs
    icases BigSepL.bigSepL_cons.1 $$ Hgs with ⟨Hgc, Hgs⟩
    by_cases ha : sint.Z c0.1 ≤ sint.Z (W64 ((C.length : Int) - 1) : w64)
    · rw [decide_eq_true ha]
      wp_auto
      by_cases hb : sint.Z (W64 1000 : w64) < sint.Z (W64 ((C.length : Int) - 1) - c0.1)
      · rw [decide_eq_true hb]
        wp_auto
        have hc0 := (HCs.lo c0 (List.mem_of_getElem? Hc0)).1
        have hsub : sint.Z (W64 ((C.length : Int) - 1) - c0.1) = ((C.length : Int) - 1) - sint.Z c0.1 := by
          rw [hcur] at ha; word
        have hmsr : 0 ≤ sint.Z (c0.1 + W64 1000 + W64 1) ∧ sint.Z (c0.1 + W64 1000 + W64 1) ≤ C.length ∧
            (sint.Z (c0.1 + W64 1000 + W64 1) ≠ C.length →
              sint.Z c0.1 + 1000 < sint.Z (c0.1 + W64 1000 + W64 1)) := by
          rw [hsub] at hb; rw [hcur] at ha
          have : sint.Z (W64 1000 : w64) = 1000 := by decide
          have e : sint.Z (c0.1 + W64 1000 + W64 1) = sint.Z c0.1 + 1001 := by word
          rw [e]; omega
        generalize hmsrD : c0.1 + W64 1000 + W64 1 = msr at hmsr ⊢
        have hLmuC : σ0.Lmu = C := by rw [hσ0Lmu]; first | exact HCL | exact HCL.symm
        have hpre : mvcc.CohortPre σi C cQ c0.2.2 c0.1 msr := by
          have hc0 := HCs.lo c0 (List.mem_of_getElem? Hc0)
          refine ⟨Hn.2.2.ok, Hn.2.2.set, by rw [Hn.2.2.lmu, hLmuC], HneQ,
            by rw [Hn.2.2.m, hσ0M]; exact HMb, hClt, HcQ,
            ⟨hc0.1, by rw [hcQ] at hc0; exact hc0.2⟩, ⟨hmsr.1, hmsr.2.1⟩, fun w r hw => ?_,
            fun w stw hw hs => ?_⟩
          · have hfr := mvcc.sw_cohort_fresh HCs.disj Hc0 (k := w) (by rw [hw]; rfl)
            obtain ⟨-, h2, -⟩ := Hn.2.2.rest w hfr
            rw [h2, hσ0Wu]
            exact hW'Wu1 w r (HCs.sub c0 (List.mem_of_getElem? Hc0) w r hw)
          · have hfr := mvcc.sw_cohort_fresh HCs.disj Hc0 hw
            obtain ⟨h1, -⟩ := Hn.2.2.rest w hfr
            rw [h1, hσ0ST] at hs
            obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hw
            have hrW := HCs.sub c0 (List.mem_of_getElem? Hc0) w r hr
            obtain ⟨hq, hlo, hhi⟩ := HCs.bnd c0 (List.mem_of_getElem? Hc0) w stw hw hs
            rw [hcQ] at hq
            refine ⟨hlo, hq, hcp w r stw hrW hs hq, fun hne => by have := hmsr.2.2 hne; omega,
              fun γw hM => ?_⟩
            rw [Hn.2.2.m, hσ0M] at hM
            exact (Hbd0 w stw hs (by rw [hW'Wu w r hrW]; rfl)).2 γw hM
        wp_apply (hCohort s st γ p o C cQ σi c0.2.1 c0.2.2 c0.1 msr)
          $$ [$HctxS $Hheld $Hgc $Hfb $HrtR $HcrevQ $HbucketQ] as ⟨%σ', Hheld, Hfb, HrtR, HcrevQ, HbucketQ, %Hpost⟩
        · ipureintro; exact hpre
        (try wp_auto)
        wp_for_post
        iframe
        iexists n + W64 1, _, σ'
        simp only [named]
        have hn1 : sint.nat (n + W64 1) = sint.nat n + 1 := by word
        rw [hn1]
        iframe
        ipureintro
        refine ⟨by word, by omega, ?_⟩
        exact Hn.2.2.step HCs.disj Hc0 hLmuC Hpost
      · rw [decide_eq_false hb]
        wp_auto
        have hmsr : 0 ≤ sint.Z (W64 ((C.length : Int) - 1) + W64 1) ∧
            sint.Z (W64 ((C.length : Int) - 1) + W64 1) ≤ C.length ∧
            (sint.Z (W64 ((C.length : Int) - 1) + W64 1) ≠ C.length →
              sint.Z c0.1 + 1000 < sint.Z (W64 ((C.length : Int) - 1) + W64 1)) := by
          rw [hcur1]; omega
        generalize hmsrD : W64 ((C.length : Int) - 1) + W64 1 = msr at hmsr ⊢
        have hLmuC : σ0.Lmu = C := by rw [hσ0Lmu]; first | exact HCL | exact HCL.symm
        have hpre : mvcc.CohortPre σi C cQ c0.2.2 c0.1 msr := by
          have hc0 := HCs.lo c0 (List.mem_of_getElem? Hc0)
          refine ⟨Hn.2.2.ok, Hn.2.2.set, by rw [Hn.2.2.lmu, hLmuC], HneQ,
            by rw [Hn.2.2.m, hσ0M]; exact HMb, hClt, HcQ,
            ⟨hc0.1, by rw [hcQ] at hc0; exact hc0.2⟩, ⟨hmsr.1, hmsr.2.1⟩, fun w r hw => ?_,
            fun w stw hw hs => ?_⟩
          · have hfr := mvcc.sw_cohort_fresh HCs.disj Hc0 (k := w) (by rw [hw]; rfl)
            obtain ⟨-, h2, -⟩ := Hn.2.2.rest w hfr
            rw [h2, hσ0Wu]
            exact hW'Wu1 w r (HCs.sub c0 (List.mem_of_getElem? Hc0) w r hw)
          · have hfr := mvcc.sw_cohort_fresh HCs.disj Hc0 hw
            obtain ⟨h1, -⟩ := Hn.2.2.rest w hfr
            rw [h1, hσ0ST] at hs
            obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hw
            have hrW := HCs.sub c0 (List.mem_of_getElem? Hc0) w r hr
            obtain ⟨hq, hlo, hhi⟩ := HCs.bnd c0 (List.mem_of_getElem? Hc0) w stw hw hs
            rw [hcQ] at hq
            refine ⟨hlo, hq, hcp w r stw hrW hs hq, fun hne => by have := hmsr.2.2 hne; omega,
              fun γw hM => ?_⟩
            rw [Hn.2.2.m, hσ0M] at hM
            exact (Hbd0 w stw hs (by rw [hW'Wu w r hrW]; rfl)).2 γw hM
        wp_apply (hCohort s st γ p o C cQ σi c0.2.1 c0.2.2 c0.1 msr)
          $$ [$HctxS $Hheld $Hgc $Hfb $HrtR $HcrevQ $HbucketQ] as ⟨%σ', Hheld, Hfb, HrtR, HcrevQ, HbucketQ, %Hpost⟩
        · ipureintro; exact hpre
        (try wp_auto)
        wp_for_post
        iframe
        iexists n + W64 1, _, σ'
        simp only [named]
        have hn1 : sint.nat (n + W64 1) = sint.nat n + 1 := by word
        rw [hn1]
        iframe
        ipureintro
        refine ⟨by word, by omega, ?_⟩
        exact Hn.2.2.step HCs.disj Hc0 hLmuC Hpost
    · rw [decide_eq_false ha]
      wp_auto
      have hmsr : 0 ≤ sint.Z (W64 ((C.length : Int) - 1) + W64 1) ∧
          sint.Z (W64 ((C.length : Int) - 1) + W64 1) ≤ C.length ∧
          (sint.Z (W64 ((C.length : Int) - 1) + W64 1) ≠ C.length →
            sint.Z c0.1 + 1000 < sint.Z (W64 ((C.length : Int) - 1) + W64 1)) := by
        rw [hcur1]; omega
      generalize hmsrD : W64 ((C.length : Int) - 1) + W64 1 = msr at hmsr ⊢
      have hLmuC : σ0.Lmu = C := by rw [hσ0Lmu]; first | exact HCL | exact HCL.symm
      have hpre : mvcc.CohortPre σi C cQ c0.2.2 c0.1 msr := by
        have hc0 := HCs.lo c0 (List.mem_of_getElem? Hc0)
        refine ⟨Hn.2.2.ok, Hn.2.2.set, by rw [Hn.2.2.lmu, hLmuC], HneQ,
          by rw [Hn.2.2.m, hσ0M]; exact HMb, hClt, HcQ,
          ⟨hc0.1, by rw [hcQ] at hc0; exact hc0.2⟩, ⟨hmsr.1, hmsr.2.1⟩, fun w r hw => ?_,
          fun w stw hw hs => ?_⟩
        · have hfr := mvcc.sw_cohort_fresh HCs.disj Hc0 (k := w) (by rw [hw]; rfl)
          obtain ⟨-, h2, -⟩ := Hn.2.2.rest w hfr
          rw [h2, hσ0Wu]
          exact hW'Wu1 w r (HCs.sub c0 (List.mem_of_getElem? Hc0) w r hw)
        · have hfr := mvcc.sw_cohort_fresh HCs.disj Hc0 hw
          obtain ⟨h1, -⟩ := Hn.2.2.rest w hfr
          rw [h1, hσ0ST] at hs
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hw
          have hrW := HCs.sub c0 (List.mem_of_getElem? Hc0) w r hr
          obtain ⟨hq, hlo, hhi⟩ := HCs.bnd c0 (List.mem_of_getElem? Hc0) w stw hw hs
          rw [hcQ] at hq
          refine ⟨hlo, hq, hcp w r stw hrW hs hq, fun hne => by have := hmsr.2.2 hne; omega,
            fun γw hM => ?_⟩
          rw [Hn.2.2.m, hσ0M] at hM
          exact (Hbd0 w stw hs (by rw [hW'Wu w r hrW]; rfl)).2 γw hM
      wp_apply (hCohort s st γ p o C cQ σi c0.2.1 c0.2.2 c0.1 msr)
        $$ [$HctxS $Hheld $Hgc $Hfb $HrtR $HcrevQ $HbucketQ] as ⟨%σ', Hheld, Hfb, HrtR, HcrevQ, HbucketQ, %Hpost⟩
      · ipureintro; exact hpre
      (try wp_auto)
      wp_for_post
      iframe
      iexists n + W64 1, _, σ'
      simp only [named]
      have hn1 : sint.nat (n + W64 1) = sint.nat n + 1 := by word
      rw [hn1]
      iframe
      ipureintro
      refine ⟨by word, by omega, ?_⟩
      exact Hn.2.2.step HCs.disj Hc0 hLmuC Hpost
  · ihave %Hcsl := ownSlice_len _ _ _ $$ Hcs
    simp only [List.length_map] at Hcsl
    have hnfin : sint.nat n = Cs.length := by have := Hn.2.1; rw [Hcsl.1] at this ⊢; word
    have Hcl : mvcc.SwCLoop σ0 σi Cs Cs.length := hnfin ▸ Hn.2.2
    have hL : σi.Lmu = σ.Lmu := Hcl.lmu.trans hσ0Lmu
    have hWo : σi.Wo = σ.Wo := by rw [Hcl.wo, ← hσ0D]
    have hM : σi.M = σ.M := Hcl.m.trans hσ0M
    iunfold mvcc.swHeld at Hheld
    iNamed Hheld
    wp_auto_lc 1
    -- the slot back in the readers' pool, the watchable store's deposit back (S5a)
    imod mvcc.readerPool_checkin_ws_p γ.st p _ o $$ Hlc1 HpoolS Hcur [HtiP HrtR] Htkw with ⟨HtkR, Hwsd, Hcur⟩
    · iunfold mvcc.idxSlot; iframe HtiP HrtR
    iunfold mvcc.wsDep at Hwsd
    ihave %Hvsl := ownSlice_len _ _ _ $$ Hvs
    ihave IH : iprop(∃ (n vz : w64) (vv : GoMap),
        "i" ∷ i_ptr ↦ n ∗ "vsz" ∷ vsz_ptr ↦ vz ∗ "v" ∷ v_ptr ↦ vv ∗ "Hvs" ∷ σi.vs ↦* σi.vbs ∗
        "Hvbs" ∷ ([∗list] x ∈ σi.vbs.zip σi.VB, mvcc.ownWatcherBatch x.1 x.2) ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z σi.vs.len⌝) $$ [i vsz v Hvs Hvbs]
    · iexists W64 0, W64 0, _
      simp only [named]
      iframe
      ipureintro; exact ⟨by decide, Hvsl.2⟩
    wp_for IH
    wp_if_destruct
    · have Hlt : sint.nat n < σi.vbs.length := by rw [Hvsl.1]; word
      obtain ⟨vmap, Hvn⟩ : ∃ vmap, σi.vbs[sint.nat n]? = some vmap := ⟨_, List.getElem?_eq_getElem Hlt⟩
      have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z σi.vs.len := ⟨Hn.1, Hif⟩
      simp only [Hbnd, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index σi.vs (sint.Z n) σi.vbs (DFrac.own 1) vmap Hn.1 $$ [Hvs] as Hvs
      · iframe; ipureintro; exact Hvn
      (try wp_auto)
      obtain ⟨Bn, HBn⟩ : ∃ Bn, σi.VB[sint.nat n]? = some Bn :=
        ⟨_, List.getElem?_eq_getElem (by rw [← Hvlen]; exact Hlt)⟩
      have hz : (σi.vbs.zip σi.VB)[sint.nat n]? = some (vmap, Bn) := by
        rw [List.getElem?_zip_eq_some]; exact ⟨Hvn, HBn⟩
      icases (BigSepL.bigSepL_lookup_acc hz).1 $$ Hvbs with ⟨Hb, Hback⟩
      iunfold mvcc.ownWatcherBatch at Hb
      icases Hb with ⟨%PBn, Hbm, %HBn', Hbs⟩
      wp_apply wp_map_len_lt $$ Hbm as ⟨Hbm, -⟩
      (try wp_auto)
      wp_for_post_core
      ihave Hvbs := Hback $$ [Hbm Hbs]
      · iunfold mvcc.ownWatcherBatch; iexists PBn; iframe; ipureintro; exact HBn'
      (try wp_auto)
      iframe
      iexists n + W64 1, _, _
      simp only [named]
      iframe
      isplitl [Hvbs]
      · rw [mvcc.set_same hz]; iexact Hvbs
      ipureintro; constructor <;> word
    wp_apply (hSize (mvcc.unsyncedAddr s) σi.Wu 1) $$ [$Hunsynced] as ⟨Hunsynced, -⟩
    (try wp_auto)
    iunfold gaugeSetSpec at HgSet
    rw [HgEq]
    wp_apply HgSet
    (try wp_auto)
    wp_apply (hSize (mvcc.unsyncedAddr s) σi.Wu 1) $$ [$Hunsynced] as ⟨Hunsynced, -⟩
    (try wp_auto)
    -- the deferred `s.store.revMu.RUnlock()`
    wp_apply +noauto sync.RWMutex.wp_RUnlock $$ [$Hrl HrevQ HclogQ HbucketQ HtoksQ HlogQ HcmpQ HcrevQ HXQ HrstR]
      as HrevMuR
    · inext
      have ecr : mvcc.crevUB (GF := GF) { γ.st.idx with nev := p.nev, cmp := p.cmp }
          sync.rfrac.half.half cQ = mvcc.crevUB γ.st.idx sync.rfrac.half.half cQ :=
        mvcc.crevUB_withPhys γ.st p _ _
      iapply mvcc.revMuInv_close; iframe HrstR; iunfold mvcc.revMuBody
      iexists C, ntok, cQ
      simp only [named]
      iframe
      iframe #
      ipureintro; exact ⟨HneQ, HbudgetQ, HcQ⟩
    (try wp_auto)
    imod ghostVar_update σi γ.wst σ $$ Hσ with Hσ
    ihave #Hwfz2 := mvcc.wsWatchFrozen_mono γ σ σi (fun h => by rw [hM]; exact h) $$ Hwfz
    ihave #Hcert2 : mvcc.idxCert γ.st.idx σi.Lmu $$ []
    · rw [hL]; iexact Hcert
    ihave HPf : mvcc.watchStoreBody s γ 1 σi $$ [Hσ Hwlog Hsynced Hunsynced Hvf Hvs Hvcap Hvbs Hst Hwo
        Hmeta Hwt Hmem]
    · iunfold mvcc.watchStoreBody
      simp only [named]
      rw [hWo, hM]
      iframe Hσ Hcert2 Hwfz2 Hsynced Hunsynced Hvf Hvs Hvcap Hvbs Hst Hwo Hmeta Hwt Hmfix Hmem
      isplitl [Hwlog]
      · rw [hL]; iexact Hwlog
      isplitr
      · ipureintro; exact Hvlen
      isplitr
      · iapply (BigSepM.bigSepM_mono (fun {k x} _ => by unfold mvcc.outRes; rw [hM]; (try exact .rfl))) $$ Hout
      ipureintro; exact Hcl.ok
    ihave Hrel : mvcc.relAuth γ 1 σi.Lmu $$ [Hrel]
    · rw [hL]; iexact Hrel

    ihave Hwsf : mvcc.fieldShare st γ.st (1 : Qp).half.half $$ [Hcur Hfb Hfidx Hfsch Hfstop Hfrst]
    · iunfold mvcc.fieldShare; iexists p, o
      iunfold mvcc.fieldShareAt
      simp only [named]
      iframe Hcur Hfrst Hph
      iunfold mvcc.storeFields; simp only [named]; iframe Hfb Hfidx Hfsch Hfstop
    ihave Hwsf : mvcc.wsFields s γ 1 $$ [Hwsf Hwsd]
    · iunfold mvcc.wsFields; iexists st; iframe Hstp Hwsf Hwsd
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hwl HPf Hrel Hwsf]
    · inext; iunfold mvcc.watchStoreInv; iexists σi; iframe HPf Hrel Hwsf; ipureintro
      refine ⟨Hcl.set, by unfold mvcc.WsState.srBelow at Hsrb ⊢; rw [hM, hL]; exact Hsrb, ?_⟩
      -- (D22 receiver epochs, S6) the unsynced members kept are below the notified log, the others
      -- untouched (not chosen: no reset)
      intro k stk hu hst
      rw [hL]
      by_cases hk : ∃ c ∈ Cs.take Cs.length, (c.2.2 !! k).isSome
      · left
        have := Hcl.uns k stk hk hu hst
        rw [hσ0Lmu] at this; exact this
      · obtain ⟨h1, h2, -⟩ := Hcl.rest k (fun c hc => by
          cases e : c.2.2 !! k with
          | none => rfl
          | some r => exact absurd ⟨c, hc, by rw [e]; rfl⟩ hk)
        rw [hσ0ST] at h1; rw [hσ0Wu] at h2
        have hst' : ST0 !! k = some stk := by rw [← h1]; exact hst
        have hu1 : (Wu1 !! k).isSome := by rw [← h2]; exact hu
        have hu' : (σ.Wu !! k).isSome := by
          rcases hWu1 k with e | ⟨-, e⟩
          · rw [← e]; exact hu1
          · rw [e] at hu1; cases hu1
        rw [hST0] at hst'
        cases h0 : σ.ST !! k with
        | none => rw [h0] at hst'; cases hst'
        | some st0 =>
          rw [h0] at hst'
          simp only [Option.map_some, Option.some.injEq] at hst'
          subst hst'
          by_cases hc : (Cm !! k).isSome
          · -- (watches across a compaction) sent the compaction response, kept unsynced (the copy
            -- branch): behind the compaction revision, so below the notified log
            left
            obtain ⟨-, st1, hst1, hlt⟩ := hCm k hc
            rw [hSTu, if_pos hu', h0] at hst1; cases hst1
            rw [mvcc.chooseF_minRev]; rw [hcQ] at hlt
            show _ < (σ.Lmu.length : Int)
            rw [← HCL]; have := HcQ.2; omega
          · by_cases hd : (domSet W0 !! k).isSome
            · -- chosen and in no cohort: behind the compaction revision
              left
              have hk0 : (W0 !! k).isSome := by
                rw [GMap.domSet, GMap.lookup_fmap] at hd; simpa using hd
              obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.1 hk0
              have hr' : W' !! k = some r0 := by
                rw [← hW'D, mvcc.sw_filter_lookup, hr0]; simp [hc]
              have hst0' : ST0 !! k =
                  some (mvcc.chooseF (W64 ((C.length : Int) - 1)) (domSet W0) Cm k st0) := by
                rw [hST0, h0]; rfl
              have hlt : ¬ sint.Z (W64 cQ : w64) ≤ sint.Z st0.minRev := by
                intro hq
                obtain ⟨c, hc', hcw⟩ := HCs.cover k r0 _ hr' hst0' (by rw [mvcc.chooseF_minRev]; exact hq)
                exact hk ⟨c, by rw [List.take_length]; exact hc', by rw [hcw]; rfl⟩
              rw [mvcc.chooseF_minRev]; rw [hcQ] at hlt
              show _ < (σ.Lmu.length : Int)
              rw [← HCL]; have := HcQ.2; omega
            · have hd' : (domSet W0 !! k).isSome = false := by simpa using hd
              rw [mvcc.chooseF_of _ _ _ _ _ hd' (by simpa using hc)]
              exact Hurst k st0 hu' h0
    (try wp_auto)
    iapply HΦ
    iunfold mvcc.watchReader
    iframe Hmur
    iunfold mvcc.storeReader; iunfold mvcc.storeReaderC
    simp only [named]
    iframe


end proof
end EtcdGrove
end Perennial
