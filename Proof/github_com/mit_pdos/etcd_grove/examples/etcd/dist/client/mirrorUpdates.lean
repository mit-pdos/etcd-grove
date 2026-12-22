/- Lean-first (no Rocq counterpart); #102 item 8, 2026-12-22.

The proof of `mirrorUpdates`. A response without an error is, whatever its kind, a list of the prefix's events `evs`
that takes the copy at the cursor `c` to the copy at the new one `c'` (`mirror_resp`: none for a created or progress
response), the first of them just above a revision at which the copy is still the one at `c`, the last at `c'`. The loop
over the watch channel (`wp_respChan_receive`) keeps the copy at the cursor and, once there was an update, at the last
update's revision (`last`); the inner one applies the events in order, `last` the last applied one's revision.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.mirrorUpdates
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.mirrorCheck
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.mirrorOf
public import Spec.go_etcd_io.etcd.client.v3.WatchResponse__Err

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- **A response's events, applied to the copy** (see the file header). -/
theorem mirror_resp (γh : GName) (σ₀ : KVState) (o : OpFull) (hk : o.key = mirrorPfx)
    (he : o.base.rangeEnd = prefixRangeEnd mirrorPfx)
    (hnf : o.base.filterPut = false ∧ o.base.filterDelete = false) (c c' : w64) (hc : 1 ≤ sint.Z c)
    (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel) (hne : ¬ watchErr v)
    (M : GMap GoString client.mirrorKV) :
    etcdstart.stateOkD (GF := GF) o (mirSeen (Gg := hG.goose_globalGS) γh σ₀) c c' v r ∗
        mirAt (Gg := hG.goose_globalGS) γh σ₀ M (sint.nat c) ⊢
      ∃ evs : List mvcc.EvM, eventsIs r.events evs ∗ ⌜1 ≤ sint.Z c'⌝ ∗
        mirAt (Gg := hG.goose_globalGS) γh σ₀ (evs.foldl mirApply M) (sint.nat c') ∗
        (⌜evs = []⌝ ∨ (⌜evs.getLast?.map (fun ev => ev.kv.modRev) = some c' ∧
              ∀ ev ∈ evs, ev.kv.modRev ≠ W64 0⌝ ∗
            ∃ (ev0 : mvcc.EvM) (r0 : Nat), ⌜evs[0]? = some ev0 ∧ ev0.kv.modRev = W64 ((r0 + 1 : Nat) : Int) ∧
                1 ≤ r0 ∧ r0 + 1 < 2 ^ 63⌝ ∗
              mirAt (Gg := hG.goose_globalGS) γh σ₀ M r0)) := by
  iintro ⟨Hok, #Hat⟩
  iunfold etcdstart.stateOkD at Hok
  icases Hok with ⟨%σ, #HQ, #Hr⟩
  iunfold watchStateRespOk at Hr
  have hnil : ∀ (P : IProp GF), P ⊢ eventsIs (GF := GF) [] [] := by
    intro P
    unfold eventsIs
    iintro -
    isplitl []
    · ipureintro; rfl
    iintro !> %i %e %ev %h
    simp at h
  icases Hr with (⟨%H, -⟩ | %H | %H | ⟨%H, #Hev⟩)
  · exact absurd H.1 hne
  · -- no event, the cursor stays
    obtain ⟨-, he0, -, rfl⟩ := H
    iexists []
    rw [he0]
    isplitl []
    · iapply hnil iprop(True); itrivial
    isplitl []
    · ipureintro; exact hc
    isplitl []
    · simp only [List.foldl_nil]; iexact Hat
    ileft; ipureintro; rfl
  · -- a progress notification: no event of the prefix up to its revision
    obtain ⟨-, hp, h0, h1, rfl, h2, hno, hlog⟩ := H
    have he0 := isProgressNotify_events hp
    ihave #Hs : □ mirSeen (Gg := hG.goose_globalGS) γh σ₀ σ $$ []
    · iapply HQ; ipureintro; exact ⟨hne, Or.inr hp⟩
    have hcn : sint.nat c ≤ sint.nat r.hdrRev := by
      have e1 : sint.nat c = (sint.Z c).toNat := rfl
      have e2 : sint.nat r.hdrRev = (sint.Z r.hdrRev).toNat := rfl
      omega
    have hr' : sint.nat r.hdrRev ≤ σ.rev := by
      have e2 : sint.nat r.hdrRev = (sint.Z r.hdrRev).toNat := rfl
      omega
    ihave %HM := mirAt_in (Gg := hG.goose_globalGS) γh σ₀ M (sint.nat c) σ (by omega) $$ Hat Hs
    have HM' := mirOk_rangeEvents mirrorPfx_ne hk he hnf hcn hlog HM
    rw [hno] at HM'
    iexists []
    rw [he0]
    isplitl []
    · iapply hnil iprop(True); itrivial
    isplitl []
    · ipureintro; omega
    isplitl []
    · iunfold mirAt
      iexists σ
      iframe Hs
      ipureintro; exact ⟨hr', HM'⟩
    ileft; ipureintro; rfl
  · -- the prefix's events of `(c, c']`
    obtain ⟨-, hev, h0, h1, h2, hlast, hlog⟩ := H
    ihave #Hs : □ mirSeen (Gg := hG.goose_globalGS) γh σ₀ σ $$ []
    · iapply HQ; ipureintro; exact ⟨hne, Or.inl hev⟩
    have e1 : sint.nat c = (sint.Z c).toNat := rfl
    have e2 : sint.nat c' = (sint.Z c').toNat := rfl
    have hcn : sint.nat c ≤ sint.nat c' := by omega
    have hr' : sint.nat c' ≤ σ.rev := by omega
    ihave %HM := mirAt_in (Gg := hG.goose_globalGS) γh σ₀ M (sint.nat c) σ (by omega) $$ Hat Hs
    have HM' := mirOk_rangeEvents mirrorPfx_ne hk he hnf hcn hlog HM
    ihave #Hev' := Hev
    iunfold eventsIs at Hev'
    icases Hev' with ⟨%hlen, #Hall⟩
    generalize hE : σ.rangeEvents o (sint.nat c + 1) (sint.nat c' + 1) = evs at HM' hlen
    -- the events' revisions are the model's
    ihave %hrevs : ⌜∀ (i : Nat) (e : EvModel) (ev : mvcc.EvM), r.events[i]? = some e → evs[i]? = some ev →
        e.rev = ev.kv.modRev⌝ $$ []
    · iintro %i %e %ev %h1 %h2
      ihave #H := Hall $$ %i %e %ev %h1 %h2
      iunfold eventIs at H
      icases H with ⟨%h, -⟩
      ipureintro; exact h.2.2
    have hmap := client.map_rev_eq r.events evs hlen hrevs
    have hlast' : evs.getLast?.map (fun ev => ev.kv.modRev) = some c' := by
      rw [← List.getLast?_map, ← hmap, List.getLast?_map]; exact hlast
    obtain ⟨ev0, evs', hcons⟩ : ∃ ev0 evs', evs = ev0 :: evs' := by
      cases evs with
      | nil => simp at hlast'
      | cons a l => exact ⟨a, l, rfl⟩
    obtain ⟨r0, hm0, hr0, hr1, HM0⟩ := mirOk_before_first mirrorPfx_ne hk he hnf hcn hlog HM (hE.trans hcons)
    have h63 := hlog.2.2.1
    iexists evs
    isplitl []
    · iexact Hev
    isplitl []
    · ipureintro; omega
    isplitl []
    · iunfold mirAt
      iexists σ
      iframe Hs
      ipureintro; exact ⟨hr', HM'⟩
    iright
    isplitl []
    · ipureintro
      refine ⟨hlast', fun ev hmem h => ?_⟩
      rw [← hE] at hmem
      obtain ⟨j, hj1, hj2, hj⟩ := rangeEvents_rev hlog hmem
      rw [h] at hj
      have := mvcc.W64_inj_of_lt (a := 0) (b := j) (by omega) (by omega) hj
      omega
    iexists ev0, r0
    isplitl []
    · ipureintro
      exact ⟨by rw [hcons]; rfl, hm0, by omega, by omega⟩
    iunfold mirAt
    iexists σ
    iframe Hs
    ipureintro; exact ⟨by omega, HM0⟩

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 8192 in
theorem mirrorUpdates.wp_proof
    (wp_Err : WatchResponse.Err.spec (GF := GF) (hG := hG))
    (wp_mirrorOf : mirrorOf.spec (GF := GF) (hG := hG))
    (wp_mirrorCheck : mirrorCheck.spec (GF := GF) (hG := hG)) :
    mirrorUpdates.spec (GF := GF) (hG := hG) := by
  intro cl api m wch upTo Γ γh σ₀ M0 γw o c0 hAs hk he hnf
  wp_start as ⟨Hlt, #Hkc, #Hmi, Hm, #Hat0, %Hc0, #Hw, Hcons⟩
  obtain ⟨Hc0, HupTo⟩ := Hc0
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  (try wp_auto)
  ihave IH : (∃ (M : GMap GoString client.mirrorKV) (n : Nat) (c lst : w64),
      "last" ∷ last_ptr ↦ lst ∗ "Hm" ∷ m ↦$ M ∗ "Hcons" ∷ etcdWatchConsumer γw n c ∗ "Hlt" ∷ levelTok 0 ∗
      "%Hc" ∷ ⌜1 ≤ sint.Z c⌝ ∗ "#Hat" ∷ mirAt (Gg := hG.goose_globalGS) γh σ₀ M (sint.nat c) ∗
      "#Hl" ∷ (⌜lst = W64 0⌝ ∨ (⌜1 ≤ sint.Z lst⌝ ∗ mirAt (Gg := hG.goose_globalGS) γh σ₀ M (sint.nat lst))) :
      IProp GF) $$ [last Hm Hcons Hlt]
  · iexists M0, 0, c0, _
    simp only [named]
    iframe
    iframe #
    isplitl []
    · ipureintro; exact Hc0
    ileft; ipureintro; rfl
  wp_for IH
  wp_apply (etcdstart.wp_respChan_receive wch γw _ n c) $$ [Hcons] as %v %ok H
  · iframe #; iframe
  cases ok
  · -- the channel closed
    simp only [Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    wp_for_post
    (try wp_auto)
    iapply HΦ
    iframe
    ipureintro; decide
  simp only [↓reduceIte]
  imod H with ⟨%r, %c', #Hr, #Hok, Hcons⟩
  (try wp_auto)
  ihave #Hcse := etcdstart.stateOkD_closeErr _ _ c c' v r $$ Hok
  wp_apply wp_Err wresp_ptr v (DFrac.own 1) $$ [$wresp $Hcse] as %err ⟨wresp, %Herr, -⟩
  cases err with
  | ok e =>
    -- an error response
    (try wp_auto)
    wp_for_post
    iapply HΦ
    iframe
    ipureintro; decide
  | nil =>
  have hnw : ¬ watchErr v := by
    have h := Herr.1 rfl
    unfold watchErr
    rintro (h' | h' | h') <;> simp_all
  ihave ⟨%evs, #Hevs, %Hc', #Hat', #Hevr⟩ := mirror_resp γh σ₀ o hk he hnf c c' Hc v r hnw M $$ [Hok Hat]
  · iframe #
  icases respAt_elim $$ Hr with ⟨#Hea, -, -⟩
  icases eventsAt_elim $$ Hea with ⟨%ls, #Hls, %Hlen, #Hev⟩
  iunfold eventsIs at Hevs
  icases Hevs with ⟨%Hlen', #Hall⟩
  ihave %Hlsl := ownSlice_len $$ Hls
  (try wp_auto)
  -- the events, applied in order
  ihave IJ : (∃ (j : w64) (e0 : Loc) (lv : w64),
      "i" ∷ i_ptr ↦ j ∗ "e" ∷ e_ptr ↦ e0 ∗ "last" ∷ last_ptr ↦ lv ∗
      "Hm" ∷ m ↦$ ((evs.take (sint.nat j)).foldl mirApply M) ∗ "Hlt" ∷ levelTok 0 ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z v.Events'.len ∧ (sint.nat j = 0 → lv = lst) ∧
        ∀ i, sint.nat j = i + 1 → ∃ ev, evs[i]? = some ev ∧ lv = ev.kv.modRev⌝ :
      IProp GF) $$ [i e last Hm Hlt]
  · iexists W64 0, _, lst
    simp only [named, show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.foldl_nil]
    iframe
    ipureintro
    refine ⟨by decide, by word, ?_, ?_⟩
    · simp
    · intro i h; simp at h
  wp_for IJ
  split
  · -- an event
    rename_i Hif
    have Hif' : sint.Z j < sint.Z v.Events'.len :=
      Classical.byContradiction fun h => by
        rw [decide_eq_false h] at Hif
        cases Hif
    have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z v.Events'.len := ⟨Hj.1, Hif'⟩
    have Hjl : sint.nat j < ls.length := by have := Hlsl.1; word
    obtain ⟨p, hp⟩ : ∃ p, ls[sint.nat j]? = some p := ⟨_, List.getElem?_eq_getElem Hjl⟩
    obtain ⟨em, hem⟩ : ∃ em, r.events[sint.nat j]? = some em :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨ev, hev⟩ : ∃ ev, evs[sint.nat j]? = some ev := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
    have hstep : (evs.take (sint.nat (j + W64 1))).foldl mirApply M =
        mirApply ((evs.take (sint.nat j)).foldl mirApply M) ev := by
      rw [hj1, List.take_add_one, hev, Option.toList_some, List.foldl_append]; rfl
    icases Hevr with (%Hev0 | ⟨%Hevz, %ev0, %r0, %Hr0, #Hat0'⟩)
    · rw [Hev0] at hev; simp at hev
    (try wp_auto)
    simp only [Hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index v.Events' (sint.Z j) ls DFrac.discard p Hj.1 $$ [Hls] as -
    · iframe #; ipureintro; exact hp
    ihave #Hpe := Hev $$ %(sint.nat j) %p %em %hp %hem
    ihave #Hei := Hall $$ %(sint.nat j) %em %ev %hem %hev
    icases eventAt_elim $$ Hpe with ⟨%ks0, #Hty, #Hkvf, -, -, -⟩
    iunfold eventIs at Hei
    icases Hei with ⟨%Hem, #Hkvv⟩
    ihave #Hkvv' := Hkvv
    iunfold kvValAt at Hkvv'
    icases Hkvv' with ⟨%keySl, %valSl, #HkF, #HkS, -, #HmF, -, -, -, -⟩
    rw [Hem.1]
    (try wp_auto)
    wp_bind (If _ _ _)
    iapply wp_wand (Φ := fun w => iprop(⌜w = executeVal⌝ ∗ levelTok 0 ∗
      m ↦$ ((evs.take (sint.nat j)).foldl mirApply M) ∗ cli_ptr ↦ cl ∗ m_ptr ↦ m ∗ e_ptr ↦ p ∗ last_ptr ↦ lv))
      $$ [Hlt Hm cli m e last]
    · wp_if_destruct
      · -- the first update: the copy is still the one at the revision before it
        have hj0 : sint.nat j = 0 := by
          apply Classical.byContradiction; intro hne
          obtain ⟨ev', hev', hlv⟩ := Hj.2.2.2 (sint.nat j - 1) (by omega)
          exact Hevz.2 ev' (List.mem_of_getElem? hev') hlv.symm
        have he0 : ev0 = ev := by
          have := Hr0.1; rw [← hj0, hev] at this; exact (Option.some.inj this).symm
        subst he0
        (try wp_auto)
        rw [Hr0.2.1, show W64 ((r0 + 1 : Nat) : Int) - W64 1 = W64 (r0 : Int) from by word]
        rw [hj0, List.take_zero, List.foldl_nil]
        wp_apply (wp_mirrorCheck cl api m Γ γh σ₀ M r0 hAs) $$ [$Hlt $Hm] as %b ⟨Hlt, Hm⟩
        · iframe #
          ipureintro; exact ⟨Hr0.2.2.1, by omega⟩
        (try wp_auto)
        iframe
        ipureintro; rfl
      · (try wp_auto)
        iframe
    iintro %w ⟨%Hwv, Hlt, Hm, cli, m, e, last⟩
    subst Hwv
    (try wp_auto)
    cases hdel : ev.del
    · -- a put
      simp only [hdel, Bool.false_eq_true, ↓reduceIte]
      (try wp_auto)
      wp_apply wp_mirrorOf em.kv ev.kv $$ [Hkvv]
      · iframe #
      (try wp_auto)
      wp_apply wp_bytes_to_string keySl ev.kv.key DFrac.discard $$ [HkS] as -
      · iframe #
      (try wp_auto)
      wp_apply (wp_mapInsert go.string m _ ev.kv.key (mkvOf ev.kv)) $$ [$Hm] as Hm
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, p, ev.kv.modRev
      simp only [named]
      rw [hstep]
      simp only [mirApply, hdel, Bool.false_eq_true, ↓reduceIte]
      iframe
      ipureintro
      refine ⟨by word, by word, fun h => by omega, fun i hi => ⟨ev, ?_, rfl⟩⟩
      rw [show i = sint.nat j by omega]; exact hev
    · -- a delete
      simp only [hdel, ↓reduceIte]
      (try wp_auto)
      wp_apply wp_bytes_to_string keySl ev.kv.key DFrac.discard $$ [HkS] as -
      · iframe #
      (try wp_auto)
      wp_apply (wp_mapDelete m _ ev.kv.key go.string client.mirrorKV.ty) $$ [$Hm] as Hm
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, p, ev.kv.modRev
      simp only [named]
      rw [hstep]
      simp only [mirApply, hdel, ↓reduceIte]
      iframe
      ipureintro
      refine ⟨by word, by word, fun h => by omega, fun i hi => ⟨ev, ?_, rfl⟩⟩
      rw [show i = sint.nat j by omega]; exact hev
  · -- the response's events applied
    rename_i Hif
    have Hif' : ¬ sint.Z j < sint.Z v.Events'.len := fun h => Hif (by
      rw [decide_eq_true h])
    have hjn : sint.nat j = evs.length := by have := Hlsl.1; have := Hj.1; have := Hj.2.1; word
    rw [hjn, List.take_length]
    ihave #Hl' : (⌜lv = W64 0⌝ ∨ (⌜1 ≤ sint.Z lv⌝ ∗
        mirAt (Gg := hG.goose_globalGS) γh σ₀ (evs.foldl mirApply M) (sint.nat lv)) : IProp GF) $$ []
    · icases Hevr with (%Hev0 | ⟨%Hevz, -⟩)
      · subst Hev0
        rw [Hj.2.2.1 hjn]
        simp only [List.foldl_nil]
        iexact Hl
      · iright
        obtain ⟨evl, hevl, hlv⟩ := Hj.2.2.2 (evs.length - 1) (by
          have : evs ≠ [] := by intro h; rw [h] at Hevz; simp at Hevz
          have := List.length_pos_iff.2 this
          omega)
        have hlc : lv = c' := by
          have h1 := Hevz.1
          rw [List.getLast?_eq_getElem?, hevl] at h1
          rw [hlv]; simpa using h1
        rw [hlc]
        iframe Hat'
        ipureintro; exact Hc'
    (try wp_auto)
    wp_if_destruct
    · -- the updates have reached `upTo`: the last comparison
      icases Hl' with (%H0 | ⟨%Hlv, #Hatl⟩)
      · exfalso; subst H0; word
      (try wp_auto)
      have hlvn : W64 ((sint.nat lv : Nat) : Int) = lv := by word
      have hchk := wp_mirrorCheck cl api m Γ γh σ₀ (evs.foldl mirApply M) (sint.nat lv) hAs
      rw [hlvn] at hchk
      wp_apply hchk $$ [Hlt Hm]
        as %b ⟨Hlt, Hm⟩
      · iframe
        iframe #
        ipureintro; constructor <;> word
      cases b
      · (try wp_auto)
        wp_for_post
        iapply HΦ
        iframe
        ipureintro; decide
      · (try wp_auto)
        wp_for_post
        iapply HΦ
        iframe
        ipureintro; omega
    · (try wp_auto)
      wp_for_post
      iframe
      iexists (evs.foldl mirApply M), n + 1, c', lv
      simp only [named]
      iframe
      iframe #
      ipureintro; exact Hc'

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
