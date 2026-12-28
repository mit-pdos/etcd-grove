/-
What a response of `waitPeers`' watch says of the registrations. Lean-first (discovery, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Contract
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Ops

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery
  go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- A removal's event has no value. -/
theorem event_deleted {σ : KVState} (h : kvLogOk σ) (hnd : txn.NoDupKeysPerRev σ.log) {r : Nat}
    (h0 : 0 < r) (hr : r ≤ σ.rev) {ev : mvcc.EvM} (hev : ev ∈ σ.revEvents r) (hd : ev.del = true) : ev.kv.value = [] := by
  obtain ⟨hwf, hl, hb⟩ := log_facts h
  rw [revEvents_log h h0 hr] at hev
  have hs := (evsOfRevM_state σ.log hwf (by omega) hnd r h0 (by omega) ev hev).2.2.2 hd
  have hrl : r < σ.log.length := by omega
  have hsb := mvcc.stateAt_sorted σ.log (r - 1)
  have hst : mvcc.stateAt σ.log r = mvcc.applyChanges (W64 (r : Int)) (mvcc.stateAt σ.log (r - 1)) σ.log[r] := by
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
    rw [txn.stateAt_succ σ.log j hrl, show j + 1 - 1 = j by omega]
  have hgd : σ.log.getD r [] = σ.log[r] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl]; rfl
  have hndr : (σ.log[r].map mvcc.Change.key).Nodup := hnd _ (List.getElem_mem hrl)
  rw [hgd] at hev
  unfold mvcc.evsOfRevM at hev
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hev
  obtain ⟨kv, hkv, rfl⟩ := Option.map_eq_some_iff.1 hi
  have hval : (mvcc.evOfKv r kv).kv.value = kv.value := by unfold mvcc.evOfKv; split <;> rfl
  have hkey : (mvcc.evOfKv r kv).kv.key = kv.key := by unfold mvcc.evOfKv; split <;> rfl
  rw [hval]
  rw [hkey] at hs
  unfold mvcc.changeKv at hkv
  cases hc : σ.log[r][i]? with
  | none => rw [hc] at hkv; cases hkv
  | some c =>
    rw [hc] at hkv
    cases c with
    | del k => cases hkv; rfl
    | put k v l =>
      exfalso
      simp only at hkv
      have hk : kv.key = k := mvcc.findKey_key hkv
      have hil := (List.getElem?_eq_some_iff.1 hc).1
      have hsplit : σ.log[r] = σ.log[r].take (i + 1) ++ σ.log[r].drop (i + 1) := (List.take_append_drop _ _).symm
      have hnot : k ∉ (σ.log[r].drop (i + 1)).map mvcc.Change.key := by
        intro hin
        rw [hsplit, List.map_append, List.nodup_append] at hndr
        refine hndr.2.2 k (List.mem_map.2 ⟨mvcc.Change.put k v l, ?_, rfl⟩) k hin rfl
        exact List.mem_of_getElem? (i := i) (by rw [List.getElem?_take_of_lt (by omega)]; exact hc)
      have hfin : mvcc.findKey k (mvcc.stateAt σ.log r) = some kv := by
        rw [hst, hsplit, show ∀ (w : w64) (s : List EtcdKv) (a b : List mvcc.Change), mvcc.applyChanges w s (a ++ b) =
            mvcc.applyChanges w (mvcc.applyChanges w s a) b from fun w s a b => by
          unfold mvcc.applyChanges; rw [List.foldl_append],
          findKey_applyChanges_other _ _ _ _ (mvcc.applyChanges_sorted _ _ hsb) hnot]
        exact hkv
      exact hs kv (mvcc.findKey_mem hfin) rfl

/-- What the watch delivers up to `n` is registered at a later `c`, or has no value. -/
theorem regEvs_reg {tok : GoString} {size : w64} {σ : KVState} (h : DiscLaw tok size σ) {lo n c : Nat} (hn : n ≤ c)
    (hc : c ≤ σ.rev) {ev : mvcc.EvM} (hev : ev ∈ regEvs tok σ (lo + 1) (n + 1)) :
    Reg tok σ c (regOf ev.kv) ∨ ev.kv.value = [] := by
  obtain ⟨⟨r, h1, h2, he⟩, hp⟩ := mem_regEvs.1 hev
  cases hd : ev.del
  · exact Or.inl (h.keep r c _ (by omega) hc (reg_of_event h.log h.once (by omega) (by omega) he hd hp))
  · exact Or.inr (event_deleted h.log h.once (by omega) (by omega) he hd)

/-- States that agree have the same events. -/
theorem regEvs_agree {tok : GoString} {σ σ' : KVState}
    (ha : ∀ r, 0 < r → r ≤ σ.rev → r ≤ σ'.rev → (σ.at r).kvs = (σ'.at r).kvs ∧ σ.revEvents r = σ'.revEvents r)
    {lo n : Nat} (hn : n ≤ σ.rev) (hn' : n ≤ σ'.rev) : regEvs tok σ (lo + 1) (n + 1) = regEvs tok σ' (lo + 1) (n + 1) := by
  unfold regEvs
  congr 2
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range'_1] at hr
  exact (ha r (by omega) (by omega) (by omega)).2

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **What a response adds to the registrations at `c`**, the watch at `cw ≤ c`: it moves to `cw'`, and at some `c' ≥ c`,
`cw' ≤ c'`, the registrations are those at `c` and the events'. -/
theorem discWatch_elem (γ : KVNames) (tok : GoString) (size : w64) (ms : List memberInfo) (rev : w64) (γw : EtcdWatchNames)
    (R : IProp GF) (i c n : Nat) (cw : w64) (hcw : sint.nat cw ≤ c)
    (v : go_etcd_io.etcd.client.v3.WatchResponse) (Q : KVState → IProp GF) :
    (□ ∀ σ : KVState, Q σ ={⊤}=∗ kvPast γ σ ∗ ⌜n ≤ σ.rev⌝) ∗ discLaw γ tok size ∗
      watchStateElemPD γ γw (opWatchModel (memberPfx tok) [withPrefixM, withRevM rev]).watchNorm Q R (i : Int) v ∗
      monoListIdxOwn γw.cur i cw ∗ regsAt γ tok size c ms ={⊤}=∗
    ∃ (r : RespModel) (cw' : w64) (evs : List mvcc.EvM) (σ : KVState) (c' : Nat), respAt v r ∗
      monoListIdxOwn γw.cur (i + 1) cw' ∗ eventsIs r.events evs ∗ kvPast γ σ ∗
      ⌜DiscLaw tok size σ ∧ c ≤ c' ∧ c' ≤ σ.rev ∧ sint.nat cw' ≤ c' ∧ (∀ m ∈ ms, Reg tok σ c' m) ∧
        (∀ ev ∈ evs, Reg tok σ c' (regOf ev.kv) ∨ ev.kv.value = []) ∧
        ∀ m, Reg tok σ c' m → m ∈ ms ∨ m ∈ evs.map fun ev => regOf ev.kv⌝ := by
  iintro ⟨#HQp, #Hlaw, He, #Hi, #Hregs⟩
  unfold watchStateElemPD respAtP watchStateRespOkP
  icases He with ⟨%r, %σ, %c0, %c1, ⟨#Hr, -⟩, #HQ, #H0, #H1, ⟨#Hok, -⟩, -, -⟩
  rw [show ((i : Nat) : Int).toNat = i by omega]
  ihave %h := mono_list_idx_agree _ _ _ _ $$ Hi H0
  subst h
  iunfold regsAt at Hregs
  icases Hregs with ⟨%σ1, #Hp1, %h1⟩
  obtain ⟨Hw1, hc1, hr1⟩ := h1
  have hsame : ∀ m, Reg tok σ1 c m → m ∈ ms ∨ m ∈ ([] : List mvcc.EvM).map fun ev => regOf ev.kv :=
    fun m hm => Or.inl ((hr1.2.2 m).2 hm)
  iunfold watchStateRespOk at Hok
  -- a response without events, the watch where it was
  have hnil : ∀ es : List EvModel, es = [] → ⊢ eventsIs (GF := GF) es [] := by
    intro es h; subst h; unfold eventsIs
    isplitl []
    · ipureintro; rfl
    iintro !> %j %e %ev %hj; simp at hj
  ihave Hcase : (⌜r.events = [] ∧ c1 = cw⌝ ∨ (□ Q σ ∗ ⌜0 ≤ sint.Z cw ∧ sint.Z cw ≤ sint.Z c1 ∧ sint.Z c1 ≤ (σ.rev : Int)⌝ ∗
      eventsIs r.events (regEvs tok σ (sint.nat cw + 1) (sint.nat c1 + 1))) : IProp GF) $$ []
  · icases Hok with (⟨%H, -⟩ | %H | %H | ⟨%H, #Hes⟩)
    · ileft; ipureintro; exact ⟨H.2.2, H.2.1⟩
    · ileft; ipureintro; exact ⟨H.2.1, H.2.2.2⟩
    · obtain ⟨hv, hp, h0, h1, hc, hrv, hev, -⟩ := H
      subst hc
      rw [memsWatch_events] at hev
      iright
      isplitl []
      · iapply HQ; ipureintro; exact ⟨hv, Or.inr hp⟩
      isplitl []
      · ipureintro; exact ⟨h0, h1, hrv⟩
      rw [hev]
      iapply hnil _ (isProgressNotify_events hp)
    · obtain ⟨hv, hre, h0, h1, hrv, -, -⟩ := H
      rw [memsWatch_events]
      iright
      isplitl []
      · iapply HQ; ipureintro; exact ⟨hv, Or.inl hre⟩
      isplitl []
      · ipureintro; exact ⟨h0, by omega, hrv⟩
      iexact Hes
  icases Hcase with (%H | ⟨#Hq, %H, #Hes⟩)
  · obtain ⟨hre, rfl⟩ := H
    imodintro
    iexists r, c1, [], σ1, c
    iframe Hr H1 Hp1
    isplitl []
    · iapply hnil _ hre
    ipureintro
    exact ⟨Hw1, Nat.le_refl _, hc1, hcw, fun m hm => (hr1.2.2 m).1 hm, by simp, hsame⟩
  obtain ⟨h0, hle, hrv⟩ := H
  imod HQp $$ %σ Hq with ⟨#Hp, -⟩
  iunfold discLaw at Hlaw
  imod Hlaw $$ %σ Hp with %Hw
  ihave %ha := past_agree γ σ1 σ $$ [$Hp1 $Hp]
  imodintro
  by_cases hcc : sint.nat c1 ≤ c
  · -- the events are of revisions already read
    have hee : regEvs tok σ1 (sint.nat cw + 1) (sint.nat c1 + 1) = regEvs tok σ (sint.nat cw + 1) (sint.nat c1 + 1) :=
      regEvs_agree ha (by omega) (by word)
    iexists r, c1, _, σ1, c
    iframe Hr H1 Hp1 Hes
    ipureintro
    refine ⟨Hw1, Nat.le_refl _, hc1, hcc, fun m hm => (hr1.2.2 m).1 hm, ?_, fun m hm => Or.inl ((hr1.2.2 m).2 hm)⟩
    intro ev hev
    rw [← hee] at hev
    exact regEvs_reg Hw1 hcc hc1 hev
  · have hcr : sint.nat c1 ≤ σ.rev := by word
    iexists r, c1, _, σ, sint.nat c1
    iframe Hr H1 Hp Hes
    ipureintro
    refine ⟨Hw, by omega, hcr, Nat.le_refl _, ?_, fun ev hev => regEvs_reg Hw (Nat.le_refl _) hcr hev, ?_⟩
    · intro m hm
      exact Hw.keep c _ m (by omega) hcr ((reg_agree Hw1 Hw ha hc1 (by omega) m).1 ((hr1.2.2 m).1 hm))
    · intro m hm
      by_cases hmc : Reg tok σ c m
      · exact Or.inl ((hr1.2.2 m).2 ((reg_agree Hw1 Hw ha hc1 (by omega) m).2 hmc))
      · obtain ⟨ev, hev, -, hre⟩ := event_between Hw.log Hw.once (sint.nat c1) (by omega) hcr hm hmc
        refine Or.inr (List.mem_map.2 ⟨ev, ?_, hre⟩)
        obtain ⟨⟨x, a, b, e⟩, p⟩ := mem_regEvs.1 hev
        exact mem_regEvs.2 ⟨⟨x, by omega, b, e⟩, p⟩

end defs

end v3discovery
end EtcdGrove
end Perennial
