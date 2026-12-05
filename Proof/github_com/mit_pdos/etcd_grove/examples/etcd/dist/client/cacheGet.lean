/- Lean-first (no Rocq counterpart). The proof of `cacheGet` (`Spec/.../dist/client/cacheGet.lean`).

`NewProph()` gives the header revision `w` the call will resolve (`0` on an error). The reader's slot is
used first (`pendH_attempt`). Then by cases on `w`:

* `w = 0`: lintest's update is kept. An error commits it with the failed read (`pendH_readErr`). A success
  is impossible: its header revision is at least `1` (`etcdReached 1`, from the boot's lower bound).
* `w ≠ 0`: the reader registers at `r = w` (`pendH_register`), with the lower bound `l`, and passes
  `etcdReached l.length` to `Cache.Get`. An error resolves `0 ≠ w`. A success resolves its header revision
  `h = w ≥ l.length`, so the reader is registered, not below `l`. The cache's answer is etcd's state under
  the prefix at `h`, a log the client saw (of `h` changes or more), so `pendH_collect` gives the
  continuation at the model's output at the state `σr` of revision `h`. That output is `getOut` of `σr`'s
  key-values (`firedOut_get`), and the cache's answer is the same (`cacheAnswer`, the log's agreement
  `stateAt_of_prefix`, `bootForm_kvs`).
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
  intro c cf γr γd cap γkm γ L cl j x k K hx hpk hAs
  wp_start as ⟨Htok, #Hcf, Hrd, #Hinv, #Hb0, #Hslots, Hslot, HU⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pcache : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.cache.v3 $$ []
  · iPkgInit
  wp_auto_lc 4
  imod pendH_attemptW γ L cl j x.1 ⊤ (fun _ _ => CoPset.mem_full) $$ Hslots Hslot with ⟨Hused, #Hatt⟩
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
  icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, Htok1⟩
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
        imod pendH_readErr γkm γ x (get_isWrite hx) K $$ Hinv Hlc1 [HU] with HK
        · inext; iexact HU
        wp_auto
        wp_apply (linkv.wp_ptr_ResolveU64_typed wp_ResolveU64 revProph_ptr _ rp ws _)
          $$ [revProph Hrp] as %ws' ⟨%Hws, -, -⟩
        · iframe
        iapply HΦ
        iframe Hused Hrd
        isplitl [Hlt Htok1]
        · iapply (threadTok_level0 (GF := GF)).2; iframe
        isplitl [HK]
        · have hc : ∀ y : Output, y = errOut → (K (boxOut errOut) ⊢ K (boxOut y)) :=
            fun y h => h ▸ .rfl
          iapply hc _ (by rfl)
          iexact HK
        iapply ioOk_get γkm x hx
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
    imod pendH_register γkm γ x (get_isWrite hx) (uint.nat (ws.headD (W64 0))) K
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
      have hle2 : (⟨uint.nat (ws.headD (W64 0)), x, γd', γt⟩ : RRec).r ≤ l2.length := by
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
      have ho := firedOut_get _ σr o Hf hx
      have hrev : W64 (σr.rev : Int) = st.latestRev := by rw [hrv]; word
      rw [hrev] at ho
      obtain ⟨hA1, hA2⟩ := cacheAnswer cf.pfx k hpk σr.kvs m (by rw [Hk, hs])
      have hkr : kvRange k [] m = m.filter (fun e => decide (e.1 = k)) := by simp [kvRange]
      irevert Hkvs
      rw [hkr]
      iintro Hkvs
      ihave %Hsl := ownSlice_len _ _ _ $$ Hkvs
      have hc : ∀ y y' : Output, y = y' → (K (boxOut y) ⊢ K (boxOut y')) :=
        fun y y' h => h ▸ .rfl
      wp_if_destruct
      · -- a key-value: the KV's at the key
        obtain ⟨e, rest, hfe⟩ : ∃ e rest, m.filter (fun e => decide (e.1 = k)) = e :: rest := by
          cases hf : m.filter (fun e => decide (e.1 = k)) with
          | nil => rw [hf] at Hsl; simp at Hsl; word
          | cons e rest => exact ⟨e, rest, rfl⟩
        obtain ⟨i, v, hmi, hsi, rest', hkf⟩ := hA2 e rest hfe
        rw [← hs] at hsi
        ihave #Hkv := kvValsAt_at m s i e v hmi hsi $$ Hv
        icases kvValAt_elim $$ Hkv with ⟨%keySl, %valSl, -, -, -, #HmodF, #HverF, #HvalF, #HvalS, -⟩
        rw [hkf] at ho
        have Hbnd0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z kvsSl.len := ⟨by decide, Hif⟩
        simp only [Hbnd0, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index kvsSl (sint.Z (W64 0)) _ (DFrac.own 1) e.2 Hbnd0.1 $$ [Hkvs]
          as Hkvs
        · iframe Hkvs; ipureintro; rw [hfe]; rfl
        (try wp_auto)
        wp_apply (wp_bytes_to_string valSl v.value DFrac.discard) $$ [HvalS] as -
        · iexact HvalS
        (try wp_auto)
        iapply HΦ
        iframe Hused Hrd
        isplitl [Hlt Htok1]
        · iapply (threadTok_level0 (GF := GF)).2; iframe
        isplitl [HK]
        · iapply hc o.1 _ (by rw [ho]; rfl)
          iexact HK
        iapply ioOk_get γkm x hx
      · -- no key-value: the KV has none at the key
        have hnil : m.filter (fun e => decide (e.1 = k)) = [] := by
          cases hf : m.filter (fun e => decide (e.1 = k)) with
          | nil => rfl
          | cons e rest => rw [hf] at Hsl; simp at Hsl; word
        rw [hA1 hnil] at ho
        (try wp_auto)
        iapply HΦ
        iframe Hused Hrd
        isplitl [Hlt Htok1]
        · iapply (threadTok_level0 (GF := GF)).2; iframe
        isplitl [HK]
        · iapply hc o.1 _ (by rw [ho]; rfl)
          iexact HK
        iapply ioOk_get γkm x hx

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
