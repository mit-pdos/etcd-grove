/- Lean-first (no Rocq counterpart). The proof of `cacheGet` (`Spec/.../dist/client/cacheGet.lean`).

`NewProph()` gives the header revision `w` the call will resolve (`0` on an error). The reader's slot is
used first (`pendH_attempt`). Then by cases on `w`:

* `w = 0`: lintest's update is kept. An error commits it with the failed read (`pendH_readErr`), and returns
  `errOutM`'s output. A success is impossible: its header revision is at least `1` (`etcdReached 1`, from the
  boot's lower bound).
* `w ≠ 0`: the reader registers at `r = w` (`pendH_register`), with the lower bound `l`, and passes
  `etcdReached l.length` to `Cache.Get`. An error resolves `0 ≠ w`. A success resolves its header revision
  `h = w ≥ l.length`, so the reader is registered, not below `l`. The cache's answer is etcd's state under
  the prefix at `h`, a log the client saw (of `h` changes or more), so `pendH_collect` gives the
  continuation at the model's output at the state `σr` of revision `h`. That output is the key's key-values
  of `σr` (`rangeOut_cache`), and the cache's answer holds the same ones, index by index (`filterKey_idx`,
  `underPfx_filterKey`, the log's agreement `stateAt_of_prefix`, `bootForm_kvs`): the loop copies them into
  the output's `KVs`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheGet
public import Spec.go_etcd_io.etcd.cache.v3.Cache__Get
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CacheGetDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Proph
public import Perennial.Proof.context.Link
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote EtcdGrove.etcd_txnlin
open github_com.mit_pdos.etcd_grove.examples.lib.remote

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [tw_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

set_option maxHeartbeats 1600000 in
set_option linter.unusedVariables false in
theorem cacheGet.wp_proof
    (wp_CGet : ∀ [EM : EtcdModel GF], Cache.Get.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_NewProph : github_com.goose_lang.primitive.NewProph.spec (GF := GF) (hG := hG))
    (wp_ResolveU64 : github_com.goose_lang.primitive.ProphId.ResolveU64.spec (GF := GF) (hG := hG)) :
    cacheGet.spec (GF := GF) (hG := hG) := by
  intro c cf γr γd cap γkm γ L cl j k K hk hpk hAs
  have hrd := rdIn_cacheRange hk
  wp_start as ⟨Hlt, #Hcf, Hrd, #Hinv, #Hb0, #Hslots, Hslot, HU⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pcache : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.cache.v3 $$ []
  · iPkgInit
  wp_auto_lc 4
  imod pendH_attemptW γ L cl j (cacheRangeM k) ⊤ (fun _ _ => CoPset.mem_full) $$ Hslots Hslot
    with ⟨Hused, #Hatt⟩
  wp_apply context.wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %cctx %ccd %ccancel ⟨#Hccancel, -, -, #Hcctx, #HcctxO⟩
  (try wp_auto)
  wp_apply (linkv.wp_NewProph_typed (τ := w64) wp_NewProph) as %rp %ws Hrp
  (try wp_auto)
  imod monoNatLbOwn_0 (GF := GF) cf.γs.rev with #Hlb0
  ihave #Hsrl : storeRevLb (GF := GF) cf.γs (W64 0) $$ []
  · unfold storeRevLb; rw [show sint.nat (W64 0) = 0 from rfl]; iexact Hlb0
  ihave #Hnil := optsAt_nil (GF := GF)
  have hnp : ¬ opGetPanics ([] : List (OpFull → OpFull)) := by simp [opGetPanics, op_simps]
  ihave #Prpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  have herr : ansOf errOutM = .err := rfl
  by_cases Hw0 : ws.headD (W64 0) = W64 0
  · -- the prophecy says `0` (an error): lintest's update is kept for the failed read
    ihave ⟨#Hr1, -⟩ := client.km_reached_of γkm [[]] 1 (by simp) (by decide) $$ Hb0
    wp_apply (wp_CGet (EM := client.etcdModelOfKV γkm) c cf γr γd cap (W64 0) cctx ccd k slice.nil []
        (W64 ((1 : Nat) : Int))) $$ [$Hlt Hrd] as %resp %err ⟨Hlt, Hrd, Hres⟩
    · iframe #
      iframe Hrd
      ipureintro; exact hnp
    (try wp_auto)
    wp_apply Hccancel
    (try wp_auto)
    icases cacheGetResult_cases (EM := client.etcdModelOfKV γkm) _ _ _ _ _ _ _ $$ Hres with
      (⟨%Hnull, Herr⟩ | ⟨%Hnil, Hok⟩)
    · -- an error: the failed read commits
      ihave %Hne := cacheGetErr_ne_nil (EM := client.etcdModelOfKV γkm) cf (W64 0) ccd k _ err
        $$ Pcache Prpc Herr
      cases err with
      | nil => exact absurd rfl Hne
      | ok e =>
        imod pendH_readErr γkm γ (cacheRangeM k) hrd K $$ Hinv Hlc1 [HU] with HK
        · inext; iexact HU
        wp_auto
        wp_apply (linkv.wp_ptr_ResolveU64_typed wp_ResolveU64 revProph_ptr _ rp ws _)
          $$ [revProph Hrp] as %ws' ⟨%Hws, -, -⟩
        · iframe
        iapply HΦ
        iframe Hused Hrd
        isplitl [Hlt]
        · iexact Hlt
        iexists errOutM
        rw [herr]
        iframe HK
        iapply outOwn_mk_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · -- an answer: its header revision is at least `1`, not the prophecy's `0`
      subst Hnil
      irevert Hok
      simp only [cacheGetOk, OpModel.zero, Bool.false_eq_true, ↓reduceIte]
      iintro Hok
      icases Hok with ⟨%hdr, %kvsSl, %st, %r, %m, Hresp, Hhdr, Hkvs, Hcap, #Hkat, #Hm, -, %Hpure,
        %srv, #Hsrv, %Hsrvle⟩
      wp_auto
      wp_apply (linkv.wp_ptr_ResolveU64_typed wp_ResolveU64 revProph_ptr _ rp ws _)
        $$ [revProph Hrp] as %ws' ⟨%Hws, -, -⟩
      · iframe
      exfalso
      rw [Hws] at Hw0
      simp only [List.headD_cons] at Hw0
      obtain ⟨-, h1, h2⟩ := Hsrvle
      rw [Hw0] at h2
      have e1 : sint.Z (W64 ((1 : Nat) : Int)) = 1 := by decide
      have e0 : sint.Z (W64 0) = 0 := by decide
      omega
  · -- the prophecy says `w ≠ 0`: the reader registers at `w`
    imod pendH_register γkm γ (cacheRangeM k) hrd (uint.nat (ws.headD (W64 0))) K
      $$ Hinv Hlc1 Hlc2 Hlc3 [HU] with ⟨%l, #Hl, Hreg⟩
    · inext; iexact HU
    imod pendH_lb_len γkm γ l $$ Hinv Hl with %Hll
    ihave ⟨#Hr1, -⟩ := client.km_reached_of γkm l l.length (Nat.le_refl _) Hll $$ Hl
    wp_apply (wp_CGet (EM := client.etcdModelOfKV γkm) c cf γr γd cap (W64 0) cctx ccd k slice.nil []
        (W64 (l.length : Int))) $$ [$Hlt Hrd] as %resp %err ⟨Hlt, Hrd, Hres⟩
    · iframe #
      iframe Hrd
      ipureintro; exact hnp
    (try wp_auto)
    wp_apply Hccancel
    (try wp_auto)
    icases cacheGetResult_cases (EM := client.etcdModelOfKV γkm) _ _ _ _ _ _ _ $$ Hres with
      (⟨%Hnull, Herr⟩ | ⟨%Hnil, Hok⟩)
    · -- an error resolves `0`, not the prophecy's `w`
      ihave %Hne := cacheGetErr_ne_nil (EM := client.etcdModelOfKV γkm) cf (W64 0) ccd k _ err
        $$ Pcache Prpc Herr
      cases err with
      | nil => exact absurd rfl Hne
      | ok e =>
        wp_auto
        wp_apply (linkv.wp_ptr_ResolveU64_typed wp_ResolveU64 revProph_ptr _ rp ws _)
          $$ [revProph Hrp] as %ws' ⟨%Hws, -, -⟩
        · iframe
        exfalso
        rw [Hws] at Hw0
        exact Hw0 rfl
    · -- an answer at the header revision `h`, which the prophecy says is `w`
      subst Hnil
      irevert Hok
      simp only [cacheGetOk, OpModel.zero, Bool.false_eq_true, ↓reduceIte]
      iintro Hok
      icases Hok with ⟨%hdr, %kvsSl, %st, %r, %m, Hresp, Hhdr, Hkvs, Hcap, #Hkat, #Hm, -, %Hpure,
        %srv, #Hsrv, %Hsrvle⟩
      wp_auto
      wp_apply (linkv.wp_ptr_ResolveU64_typed wp_ResolveU64 revProph_ptr _ rp ws _)
        $$ [revProph Hrp] as %ws' ⟨%Hws, -, -⟩
      · iframe
      have hw : ws.headD (W64 0) = st.latestRev := by rw [Hws]; rfl
      have hl1 : sint.Z (W64 (l.length : Int)) = l.length := by word
      have hh : (l.length : Int) ≤ sint.Z st.latestRev := by omega
      have hu : (uint.nat st.latestRev : Int) = sint.Z st.latestRev := by word
      icases Hreg with (%Hlt' | ⟨%n, %γd', %γt, %Hle, Htokr⟩)
      · exfalso
        rw [hw] at Hlt'
        omega
      -- the cache's answer: etcd's state under the prefix at `h`, of a log the client saw
      iunfold isEtcdKvs at Hm
      icases Hm with ⟨%s, #Hst, %Hk, %Hwf, #Hv⟩
      ihave Hst' : client.kmEtcdState γkm st.latestRev cf.pfx s $$ []
      · rw [← client.etcdModelOfKV_etcdState]; iexact Hst
      icases client.kmEtcdState_elim _ _ _ _ $$ Hst' with ⟨%Lg, #HL, %HLs⟩
      iunfold client.kmLog at HL
      icases HL with ⟨%l2, #Hl2, %Hl2p⟩
      have hle2 : (⟨uint.nat (ws.headD (W64 0)), cacheRangeM k, γd', γt⟩ : RRec).r ≤ l2.length := by
        have := Hl2p.1.length_le
        simp only [List.length_cons] at this
        simp only
        rw [hw]
        omega
      -- the reader fired at the state `σr` of revision `h`
      imod pendH_collect γkm γ n _ K l2 hle2 $$ Hinv Htokr Hl2 Hlc4 with ⟨%o, %σr, HK, #Hσr, %Hf⟩
      ihave %Hcmp := mono_list_lb_valid γkm.ch σr.changes l2 $$ Hσr Hl2
      have hrv : σr.rev = uint.nat st.latestRev := by rw [Hf.1]; simp only; rw [hw]
      have hlen : σr.changes.length = uint.nat st.latestRev := by rw [← Hf.2.1.rev]; exact hrv
      have hs : s = txn.underPfx cf.pfx σr.kvs := by
        obtain ⟨L', h1, h2, -⟩ := client.km_longer_log Hcmp
        rw [HLs.2.2, bootForm_kvs Hf.2.1]
        have ht : (sint.Z st.latestRev).toNat = uint.nat st.latestRev := by omega
        rw [ht, hlen]
        congr 1
        exact stateAt_of_prefix (M := [] :: L') (Hl2p.1.trans ((List.prefix_cons_inj _).2 h2))
          ((List.prefix_cons_inj _).2 h1) _ (by omega) (by simp [hlen])
      have hrev : W64 (σr.rev : Int) = st.latestRev := by rw [hrv]; word
      have ho : o = ⟨false, W64 0, st.latestRev, W64 0, false, [],
          (σr.kvs.filter (fun v => decide (v.key = k))).map kvOfE,
          W64 ((σr.kvs.filter (fun v => decide (v.key = k))).length : Int), false, []⟩ := by
        rw [Hf.2.2.2]; simp only; rw [rangeOut_cache, hrev]
      have hsf : s.filter (fun v => decide (v.key = k)) = σr.kvs.filter (fun v => decide (v.key = k)) := by
        rw [hs]; exact underPfx_filterKey cf.pfx k hpk σr.kvs
      obtain ⟨hfl, hfi⟩ := filterKey_idx k m s Hk
      rw [hsf] at hfl hfi
      have hkr : kvRange k [] m = m.filter (fun e => decide (e.1 = k)) := by simp [kvRange]
      irevert Hkvs Hresp Hcap
      rw [hkr]
      iintro Hkvs Hresp Hcap
      ihave %Hsl := ownSlice_len _ _ _ $$ Hkvs
      -- the loop copies the key's key-values into the output's `KVs`
      ihave HI : (∃ (j : w64) (k1 : Loc) (os : GoSlice),
          "i" ∷ i_ptr ↦ j ∗ "kv" ∷ kv_ptr ↦ k1 ∗
          "out" ∷ out_ptr ↦ (Output.mk false 0 st.latestRev 0 false slice.nil os
            (W64 ((m.filter (fun e => decide (e.1 = k))).length : Int)) false slice.nil) ∗
          "Hkvs" ∷ kvsSl ↦* (m.filter (fun e => decide (e.1 = k))).map Prod.snd ∗
          "Hos" ∷ os ↦* (((σr.kvs.filter (fun v => decide (v.key = k))).take (sint.nat j)).map kvOfE) ∗
          "Hoscap" ∷ ownSliceCap KV os (DFrac.own 1) ∗
          "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z kvsSl.len⌝ : IProp GF)
        $$ [i kv out Hkvs]
      · iexists W64 0, _, slice.nil
        rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.map_nil]
        iframe
        isplitr
        · iapply ownSlice_nil
        isplitr
        · iapply ownSliceCap_nil
        ipureintro; word
      wp_for HI
      by_cases Hif : sint.Z j < sint.Z kvsSl.len
      · (try simp only [decide_eq_true Hif]); wp_pures; cleanup_bool_decide
        (try wp_auto); cleanup_bool_decide
        obtain ⟨p, Hp_lookup⟩ : ∃ p, ((m.filter (fun e => decide (e.1 = k))).map Prod.snd)[sint.nat j]? =
            some p :=
          ⟨_, List.getElem?_eq_getElem (by rw [Hsl.1]; word)⟩
        rw [if_pos (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z kvsSl.len from ⟨Hj.1, Hif⟩)]
        wp_apply wp_load_slice_index kvsSl (sint.Z j) _ (DFrac.own 1) p Hj.1 $$ [Hkvs] as Hkvs
        · iframe Hkvs; ipureintro; exact Hp_lookup
        obtain ⟨e, he, hep⟩ : ∃ e, (m.filter (fun e => decide (e.1 = k)))[sint.nat j]? = some e ∧
            e.2 = p := by
          rw [List.getElem?_map] at Hp_lookup
          obtain ⟨e, he, hep⟩ := Option.map_eq_some_iff.1 Hp_lookup
          exact ⟨e, he, hep⟩
        obtain ⟨v, hv⟩ : ∃ v, (σr.kvs.filter (fun v => decide (v.key = k)))[sint.nat j]? = some v := by
          have : sint.nat j < (σr.kvs.filter (fun v => decide (v.key = k))).length := by
            rw [← hfl]; exact (List.getElem?_eq_some_iff.1 he).1
          exact ⟨_, List.getElem?_eq_getElem this⟩
        obtain ⟨i0, hi1, hi2⟩ := hfi (sint.nat j) e v he hv
        ihave #Hkv := kvValsAt_at m s i0 e v hi1 hi2 $$ Hv
        subst hep
        icases (kvValAt_elim (GF := GF) (l := e.2) (v := v)) $$ Hkv with ⟨%keySl, %valSl, #HkF, #HkS, #HcF, #HmF, #HvF, #HvalF, #HvalS, -⟩
        (try wp_auto)
        wp_apply wp_bytes_to_string keySl v.key DFrac.discard $$ [HkS] as -
        · iframe #
        (try wp_auto)
        wp_apply wp_bytes_to_string valSl v.value DFrac.discard $$ [HvalS] as -
        · iframe #
        (try wp_auto)
        wp_apply wp_slice_literal (l := [kvOfE v])
        isplitr
        · ipureintro; rfl
        iintro %lsl ⟨Hl1, _⟩
        wp_apply wp_slice_append $$ [$Hos $Hoscap $Hl1] as %os' ⟨Hos, Hoscap, -⟩
        wp_for_post
        iframe
        iexists j + W64 1, _, os'
        have Htk : ((σr.kvs.filter (fun v => decide (v.key = k))).take (sint.nat (j + W64 1))).map kvOfE =
            ((σr.kvs.filter (fun v => decide (v.key = k))).take (sint.nat j)).map kvOfE ++ [kvOfE v] := by
          rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, hv]
          simp
        rw [Htk]
        iframe
        ipureintro; word
      · have hall : (σr.kvs.filter (fun v => decide (v.key = k))).take (sint.nat j) =
            σr.kvs.filter (fun v => decide (v.key = k)) :=
          List.take_of_length_le (by rw [← hfl]; simp only [List.length_map] at Hsl; word)
        rw [hall]
        (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte]); wp_pures
        cleanup_bool_decide
        ipersist Hos
        (try wp_auto); cleanup_bool_decide
        iapply HΦ
        iframe Hused Hrd Hlt
        iexists o
        isplitl [HK]
        · have hans : ansOf o = .ok o := by rw [ho]; rfl
          rw [hans]; iexact HK
        rw [ho]
        iapply outOwn_mk _ _ [] ⟨rfl, rfl, rfl, rfl, rfl, by rw [hfl], rfl⟩
        isplit
        · iapply ownSlice_nil
        isplit
        · iapply BigSepL2.bigSepL2_nil.2; iempintro
        · iexact Hos

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
