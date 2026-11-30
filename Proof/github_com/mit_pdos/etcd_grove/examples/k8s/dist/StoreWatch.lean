/-
Lean-first (no Rocq counterpart).

# k8s-dist K8-22: a watcher's watch over the shared KV (the scope's step K8-6)

`WatchQ.lean`'s watch lemmas (stage E of 7f-6) over the store's invariant on the shared KV (`kInvD`):
- `watchQD`: `watchQ` with `KHistID` (one change per revision under `/registry/` only) and `kvKeysShortP` of the
  store's prefix (K8-12); its facts at a state are owed `runWatch.spec` (`watchQD_pure`, `watchQD_same`).
- `writesDec_ofP` (`writesDec_of` with one change per revision under `/registry/` only: the foreign changes
  beside a put under the prefix keep the view under `/registry/`), `khistW_ofD`, `sameHist_of_khistD`.
- `watchD_read_au`/`watchD_readAus`: the read update fires at the share's state `σ`, which may be ahead of the
  store's by foreign revisions; the firing catches the invariant up (`kInvDV_catchup`, as `getD_read_au`), so the
  lower bound `Q` records is of the store's history (the model has a quiet revision for each foreign one).
- `watchD_commit`: the observation at the invariant's state (`kOkD_obs`).
- `kInvD_lb_seed`: the store's history is at least the seeded one (the model's histories only grow).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CallD
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.WatchCommit

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode k8s k8s_etcd3
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj item)
open go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- A put under `/registry/` whose revision's other later changes are foreign is in the revision's state. -/
theorem mem_applyChanges_put (W : w64) (s : List EtcdKv) (hs : s.Pairwise etcdKvLess)
    (pre post : List mvcc.Change) (k v : GoString) (l : w64) (hreg : regP <+: k)
    (hpost : ∀ c' ∈ post, ¬ regP <+: c'.key) :
    ∃ nv ∈ mvcc.applyChanges W s (pre ++ mvcc.Change.put k v l :: post), nv.key = k ∧ nv.value = v := by
  have hs1 := mvcc.applyChanges_sorted W pre hs
  obtain ⟨nv, hf, hk, hv⟩ := client.findKey_putKv_value _ hs1 W k v l
  have hm1 : nv ∈ mvcc.applyChange W (mvcc.applyChanges W s pre) (.put k v l) := by
    simp only [mvcc.applyChange]; exact List.mem_of_find?_eq_some hf
  have hm2 : nv ∈ (mvcc.applyChange W (mvcc.applyChanges W s pre) (.put k v l)).filter
      (fun v => decide (regP <+: v.key)) := List.mem_filter.2 ⟨hm1, by simpa [hk] using hreg⟩
  rw [← etcd_dist.filter_applyChanges_other regP W post hpost] at hm2
  refine ⟨nv, ?_, hk, hv⟩
  have e : mvcc.applyChanges W s (pre ++ mvcc.Change.put k v l :: post) =
      mvcc.applyChanges W (mvcc.applyChange W (mvcc.applyChanges W s pre) (.put k v l)) post := by
    simp only [mvcc.applyChanges, List.foldl_append, List.foldl_cons]
  rw [e]; exact (List.mem_filter.1 hm2).1

/-- **Every put under the prefix decodes** (`writesDec_of` on the shared KV): a revision's one change under
`/registry/` is in its state, the foreign changes after it touching no key under `/registry/`. -/
theorem writesDec_ofP (c : StoreCfg GF DObj) (hcd : CfgD c) (σ : KVState) (hw : kvWfHist c σ)
    (ho : OneChangeP σ) (hc0 : σ.compacted = 0) : kvWritesDec c σ := by
  intro r hr ch hch k v l hput hpfx
  subst hput
  have hreg : regP <+: k := List.IsPrefix.trans (by rw [hcd.2]; exact regP_kpfxD) hpfx
  unfold KVState.changesAt at hch
  rw [hc0] at hch
  split at hch
  · simp at hch
  rename_i hr0
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hrev : σ.rev = σ.changes.length := by unfold KVState.rev; rw [hc0, Nat.zero_add]
  have hr1 : r' < σ.changes.length := by omega
  simp only [Nat.sub_zero, Nat.add_sub_cancel, List.getElem?_eq_getElem hr1, Option.getD_some]
    at hch
  obtain ⟨pre, post, hcs⟩ := List.append_of_mem hch
  have hlen := ho _ (List.getElem_mem hr1)
  rw [hcs] at hlen
  have hkey : decide (regP <+: (mvcc.Change.put k v l).key) = true := by
    show decide (regP <+: k) = true
    exact decide_eq_true hreg
  rw [List.filter_append, List.filter_cons_of_pos (p := fun ch : mvcc.Change => decide (regP <+: ch.key)) hkey, List.length_append, List.length_cons] at hlen
  have hpost : ∀ c' ∈ post, ¬ regP <+: c'.key := by
    intro c' hc' hk'
    have : 0 < (post.filter fun ch => decide (regP <+: ch.key)).length :=
      List.length_pos_of_mem (List.mem_filter.2 ⟨hc', by simpa using hk'⟩)
    omega
  have hat := KVState.at_kvs σ (r' + 1) (by omega)
  have htake : σ.changes.take (r' + 1 - σ.compacted) = σ.changes.take r' ++ [σ.changes[r']] := by
    rw [hc0, Nat.sub_zero, List.take_add_one, List.getElem?_eq_getElem hr1]
    simp
  rw [htake, runFrom_append, hcs] at hat
  obtain ⟨nv, hmem, hk, hv⟩ : ∃ nv ∈ (σ.at (r' + 1)).kvs, nv.key = k ∧ nv.value = v := by
    rw [hat]
    exact mem_applyChanges_put _ _ (runFrom_sorted σ.compacted (σ.changes.take r')
      (KVStore.kvs_sorted σ.base)) pre post k v l hreg hpost
  have := (hw (r' + 1) hr nv hmem).1 (hk ▸ hpfx)
  rwa [hv] at this

/-- **etcd's history as the watch check's bridge needs it** (`khistW_of` on the shared KV). -/
theorem khistW_ofD (c : StoreCfg GF DObj) (hc : CfgD c) (γ : KNames) (σ : KVState)
    (hw : kvWfHist c σ) (hk : KHistID γ σ) : KHistW σ := by
  refine ⟨hk.1, fun r hr v hv => ?_, fun r hr => ?_⟩
  · have := hw r hr v hv
    rw [hc.1, hc.2] at this
    exact this
  · have hsub : ∀ cs : List mvcc.Change, (cs.filter fun ch => decide (kpfxD <+: ch.key)).length ≤
        (cs.filter fun ch => decide (regP <+: ch.key)).length := fun cs =>
      by
        rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
        exact List.countP_mono_left (fun ch _ h => by
          simp only [decide_eq_true_eq] at h ⊢; exact regP_kpfxD.trans h)
    unfold KVState.changesAt
    split
    · simp
    · cases h : σ.changes[r - σ.compacted - 1]? with
      | none => simp
      | some cs =>
        simp only [Option.getD_some]
        exact Nat.le_trans (hsub cs) (hk.2.2.1 cs (List.mem_of_getElem? h))

/-- Two states of etcd's history (`KHistID`), one's changes a prefix of the other's: one history,
not older (`sameHist_of_khist`). -/
theorem sameHist_of_khistD {γ : KNames} {σ σe : KVState} (h : KHistID γ σ) (he : KHistID γ σe)
    (hp : σ.changes <+: σe.changes) : kvSameHist σ σe ∧ σ.rev ≤ σe.rev := by
  refine ⟨⟨h.1.trans he.1.symm, h.2.1.trans he.2.1.symm, Or.inl hp⟩, ?_⟩
  unfold KVState.rev; rw [h.1, he.1]; have := hp.length_le; omega

/-- `KHistID` is of the compaction, base and changes only. -/
theorem khistID_sameL {γ : KNames} {σc σ : KVState} (hs : SameL σc σ) (h : KHistID γ σc) :
    KHistID γ σ := by
  obtain ⟨er, -⟩ := at_congr hs.1.symm hs.2.1.symm hs.2.2.symm
  obtain ⟨h0, hb, ho, h1⟩ := h
  refine ⟨hs.1 ▸ h0, hs.2.1 ▸ hb, ?_, er ▸ h1⟩
  intro cs hcs; exact ho cs (hs.2.2 ▸ hcs)

/-- The model's step keeps or extends the history. -/
theorem kSpec_hist_le (h0 : HSt) (i : Input) (st : HSt) :
    st.hist.length ≤ ((kSpec h0).step i st).1.hist.length := by
  show st.hist.length ≤ (kstepL i st).1.hist.length
  unfold kstepL
  split
  · simp
  · unfold advanceL
    split <;> simp_all

/-- Silent steps keep or extend the history. -/
theorem sReach_hist_le {h0 : HSt} {c c' : GCfg} (h : SReach h0 c c') :
    c.st.hist.length ≤ c'.st.hist.length := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hs _ ih =>
    refine Nat.le_trans ?_ ih
    cases hs with
    | pend _ hp =>
      cases hp with
      | apply i _ => exact kSpec_hist_le _ i _
      | perm p _ => exact Nat.le_refl _
    | foreign _ => simp [foreignL]

/-- **The configurations a run of the model with foreign revisions reaches have histories at least the
seeded one's** (`run_hist_ge`). -/
theorem runF_hist_ge (g0 : HSt) {α : Type} (dec : α → Option (Input × linkv.Ans Output)) :
    ∀ (l : List α) (S S' : linkv.PSet HSt Input), (∀ c, S c → g0.hist.length ≤ c.st.hist.length) →
      run (pMF g0 dec) S l = some S' → ∀ c, S' c → g0.hist.length ≤ c.st.hist.length := by
  intro l
  induction l with
  | nil =>
    intro S S' hS h
    simp only [run] at h
    cases h; exact hS
  | cons a l ih =>
    intro S S' hS h
    simp only [run] at h
    split at h
    · rename_i S1 hS1
      refine ih S1 S' (fun c hc => ?_) h
      simp only [pMF] at hS1
      obtain ⟨⟨i, o⟩, -, hst⟩ := Option.bind_eq_some_iff.1 hS1
      rw [pSeqF_step_some hst] at hc
      obtain ⟨c₀, c₁, c₂, hS0, hr0, -, hs, hr1⟩ := hc
      have h1 := Nat.le_trans (hS c₀ hS0) (sReach_hist_le hr0)
      have h2 := pStep_inv (fun st : HSt => g0.hist.length ≤ st.hist.length)
        (fun i s hs => Nat.le_trans hs (kSpec_hist_le g0 i s)) hs h1
      exact Nat.le_trans h2 (sReach_hist_le hr1)
    · cases h

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **A watch's read update's result on the shared KV** (`watchQ`). -/
def watchQD (γ : KNames) (c : StoreCfg GF DObj) (lb : Nat) (σ : KVState) : IProp GF :=
  iprop(⌜lb ≤ σ.rev ∧ kvWf c σ ∧ kvWfHist c σ ∧ kvKeysShortP c.pfx σ ∧ kvWritesDec c σ ∧
      kvRevFits σ.rev ∧ KHistID γ σ⌝ ∗ ⌜σ.rev + 1 ≤ 2 ^ 61⌝ ∗ monoListLbOwn γ.ch σ.changes)

instance watchQD_persistent (γ : KNames) (c : StoreCfg GF DObj) (lb : Nat) (σ : KVState) :
    Persistent (watchQD γ c lb σ) := by
  unfold watchQD; infer_instance

/-- `runWatch.spec`'s first premise on `Q`. -/
theorem watchQD_pure (γ : KNames) (c : StoreCfg GF DObj) (lb : Nat) (σ : KVState) :
    watchQD γ c lb σ ⊢ ⌜lb ≤ σ.rev ∧ kvWf c σ ∧ kvWfHist c σ ∧ kvKeysShortP c.pfx σ ∧
      kvWritesDec c σ ∧ kvRevFits σ.rev⌝ := by
  unfold watchQD
  iintro ⟨%H, -⟩
  ipureintro; exact ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1⟩

/-- `runWatch.spec`'s second premise on `Q`: two firings are of one history. -/
theorem watchQD_same (γ : KNames) (c : StoreCfg GF DObj) (lb lb' : Nat) (σ σ' : KVState) :
    watchQD γ c lb σ ∗ watchQD γ c lb' σ' ⊢ ⌜kvSameHist σ σ'⌝ := by
  unfold watchQD
  iintro ⟨⟨%H, -, #Hl⟩, ⟨%H', -, #Hl'⟩⟩
  ihave %Hp := mono_list_lb_valid γ.ch σ.changes σ'.changes $$ Hl Hl'
  ipureintro
  obtain ⟨hc, hb, -⟩ := H.2.2.2.2.2.2
  obtain ⟨hc', hb', -⟩ := H'.2.2.2.2.2.2
  exact ⟨hc.trans hc'.symm, hb.trans hb'.symm, Hp⟩

/-- A lower bound of the store's changes is a prefix of its state's; the state's own lower bound. -/
theorem revOwnD_lb (γ : KNames) (σ : KVState) (l : List (List mvcc.Change)) :
    revOwnD (GF := GF) γ σ ∗ monoListLbOwn γ.ch l ⊢
      revOwnD γ σ ∗ monoListLbOwn γ.ch σ.changes ∗ ⌜l <+: σ.changes ∧ KHistID γ σ⌝ := by
  iintro ⟨H, #Hl⟩
  iunfold revOwnD at H
  icases H with ⟨%Mr, HA, #He, %Hok, Hch, %Hkh⟩
  ihave %Hp := mono_list_auth_lb_valid γ.ch 1 σ.changes l $$ Hch Hl
  ihave #Hlb := monoListLbOwn_get γ.ch 1 σ.changes $$ Hch
  iframe Hlb
  isplitl
  · iunfold revOwnD
    iexists Mr
    iframe He HA Hch
    ipureintro; exact ⟨Hok, Hkh⟩
  ipureintro; exact ⟨Hp.2, Hkh⟩

/-- **A watch's read update on the shared KV** (`watch_read_au`): the firing at the share's state `σ` catches
the store up to `σc` (`SameL σc σ`), whose changes `σ`'s are, past the lower bound `l`. -/
theorem watchD_read_au (γ : KNames) (c : StoreCfg GF DObj) (hc : CfgD c) (g0 : HSt) (γk : KVNames)
    (γs γsh : GName) (okS : mvcc.Change → Prop) (σ₀ : KVState) (l0 : List (List mvcc.Change))
    (l : List (List mvcc.Change)) (lb : Nat) (hlb : lb ≤ l.length) :
    etcd_dist.kvPfxHP γk regP γs okS γsh σ₀ ∗ kInvD γ c g0 γs γsh σ₀ ∗ monoListLbOwn γsh l0 ∗
      monoListLbOwn γ.ch l ⊢ kvReadAu γk (watchQD γ c lb) := by
  unfold kInvD drvDInvN kInvDBody
  iintro ⟨#Hpfx, ⟨#Hinv, %HbD⟩, #Hl0, #Hl⟩
  iapply (kvPfxP_readAuHG γk regP γs okS γsh σ₀ "k8s" (by decide) (kInvDV γ c g0 γsh σ₀) l0)
  isplitl []
  · iexact Hpfx
  isplitl []
  · iexact Hinv
  isplitl []
  · iexact Hl0
  iintro !> %σ %Hpre Ha HW
  obtain ⟨-, he, -, hroom, hrcpt⟩ := Hpre
  have hrb : RevBoundD σ := by unfold RevBoundD; unfold kvRoom at hroom; omega
  imod (kInvDV_catchup γ c hc g0 γsh he hrb) $$ [Ha HW] with ⟨Ha, %σc, %hs, H⟩
  · iframe
  iunfold kInvDW at H
  icases H with ⟨%h, %S, %M, %nx, Hh, HM, Hr, Hs, %Hpure⟩
  obtain ⟨hel, hrun, hok⟩ := Hpure
  ihave ⟨Hr, #Hlbσ, %Hpk⟩ := revOwnD_lb γ σc l $$ [Hr]
  · iframe Hr Hl
  obtain ⟨hpre, hkh⟩ := Hpk
  ihave HW : kInvDW γ c g0 σ₀ σc $$ [Hh HM Hr Hs]
  · iunfold kInvDW
    iexists h, S, M, nx
    iframe
    ipureintro; exact ⟨hel, hrun, hok⟩
  ihave ⟨Ha, HW⟩ := kInvDV_of_sameL γ c g0 γsh (1 : Qp) hs $$ [Ha HW]
  · iframe
  imodintro
  iframe Ha HW
  imodintro
  iunfold watchQD
  rw [← hs.2.2]
  iframe Hlbσ
  isplitr
  rotate_left
  · ipureintro; omega
  ipureintro
  obtain ⟨er, -⟩ := at_congr hs.1.symm hs.2.1.symm hs.2.2.symm
  have hkhσ := khistID_sameL hs hkh
  have hwh : kvWfHist c σ := kvWfHist_congr c hs.1.symm hs.2.1.symm hs.2.2.symm hok.hwf
  have hrev : σc.rev = σc.changes.length := by unfold KVState.rev; rw [hkh.1, Nat.zero_add]
  refine ⟨?_, (kvWf_sameL c hs).1 hok.wf, hwh,
    kvKeysShortP_mono (by rw [hc.2]; exact regP_kpfxD) (keysOkP_shortP σ ((keysOkP_sameL hs).1 hok.keys)),
    writesDec_ofP c hc σ hwh hkhσ.2.2.1 hkhσ.1, ?_, hkhσ⟩
  · have := hpre.length_le; rw [er]; omega
  · unfold kvRevFits; unfold kvRoom at hroom; omega

/-- **The read updates at every member** (`readAus`), every member's KV names the share's. -/
theorem readAus_of_eq (c : StoreCfg GF DObj) (γk : KVNames) (Q : KVState → IProp GF)
    (hmem : ∀ sv ∈ c.K.kvs, sv = γk) : □ kvReadAu γk Q ⊢ readAus c γk Q := by
  unfold readAus
  refine intuitionistically_sep_idem.2.trans (sep_mono intuitionistically_elim
    (BigSepL.bigSepL_intro fun k x hx => ?_))
  rw [hmem x (List.mem_of_getElem? hx)]
  exact intuitionistically_elim

/-- `watchD_read_au` at every member (`watch_readAus`). -/
theorem watchD_readAus (γ : KNames) (c : StoreCfg GF DObj) (hc : CfgD c) (g0 : HSt) (γk : KVNames)
    (γs γsh : GName) (okS : mvcc.Change → Prop) (σ₀ : KVState) (l0 : List (List mvcc.Change))
    (hmem : ∀ sv ∈ c.K.kvs, sv = γk) (l : List (List mvcc.Change)) (lb : Nat) (hlb : lb ≤ l.length) :
    etcd_dist.kvPfxHP γk regP γs okS γsh σ₀ ∗ kInvD γ c g0 γs γsh σ₀ ∗ monoListLbOwn γsh l0 ∗
      monoListLbOwn γ.ch l ⊢ readAus c γk (watchQD γ c lb) := by
  iintro ⟨#Hpfx, #Hinv, #Hl0, #Hl⟩
  ihave #Ha : kvReadAu γk (watchQD γ c lb) $$ []
  · iapply watchD_read_au γ c hc g0 γk γs γsh okS σ₀ l0 l lb hlb
    iframe #
  iapply (readAus_of_eq c γk _ hmem)
  imodintro
  iexact Ha

/-- **A watch's commit on the shared KV** (`watch_commit`): at the invariant's state `σl`, whose changes
extend the lower bound `l`. -/
theorem watchD_commit (γ : KNames) (c : StoreCfg GF DObj) (g0 : HSt) (γs γsh : GName) (σ₀ : KVState)
    (x : Input) (y : Output) (hk5 : x.Kind' = W64 5) (hE : y.Err' ≠ W64 4)
    (l : List (List mvcc.Change)) (Φ : val → IProp GF) (P : Prop)
    (hw : ∀ (σe : KVState) (cf : linkv.PCfg HSt Input), l <+: σe.changes → KHistID γ σe →
      kvWfHist c σe → KRelH cf.st σe → cf.st.hist.length = σe.rev → watchOkL x y cf.st = true)
    (hP : ∀ (σe : KVState) (cf : linkv.PCfg HSt Input), l <+: σe.changes → KHistID γ σe →
      kvWfHist c σe → KRelH cf.st σe → cf.st.hist.length = σe.rev → P) :
    kInvD γ c g0 γs γsh σ₀ ∗ linUD γ g0 (boxIn x) Φ ∗ monoListLbOwn γ.ch l ⊢
      |={⊤}=> contAt g0 x y Φ ∗ ⌜P⌝ := by
  have HE := drvED_mask_top
  iintro ⟨#Hinv, HU, #Hl⟩
  iunfold kInvD at Hinv
  icases Hinv with ⟨#Hinv, %HbD⟩
  iinv Hinv with >Hi Hclose
  iunfold kInvDBody at Hi
  icases Hi with ⟨%v, Hg, HV⟩
  iunfold kInvDV at HV
  icases HV with ⟨%σl, %Hv, #Hlb, HW⟩
  iunfold kInvDW at HW
  icases HW with ⟨%h, %S, %M, %nx, Hh, Hp, Hr, Hs, %Hpure⟩
  obtain ⟨hel, hrun, hok⟩ := Hpure
  ihave ⟨Hr, -, %Hpk⟩ := revOwnD_lb γ σl l $$ [Hr]
  · iframe Hr Hl
  obtain ⟨Hpre, Hkh⟩ := Hpk
  have HPp : P := by
    obtain ⟨cf, -, hst, hlen, -⟩ := hok.cfg
    exact hP σl cf Hpre Hkh hok.hwf hst hlen
  obtain ⟨S', HS', Hok'⟩ := kOkD_obs hok x (plainOut y) hk5
    (fun cf _ hst hlen => hw σl cf Hpre Hkh hok.hwf hst hlen)
  have Hst : (pMF g0 decOp).step S (boxIn x, boxOut y) = some S' := by
    rw [stepF_box (GF := GF)]
    have e : ansOf (plainOut y) = .ok (plainOut y) := by
      unfold ansOf; rw [if_neg (show ¬ (plainOut y).Err' = W64 4 from hE)]
    rw [e]; exact HS'
  imod (fupd_mask_subseteq HE) with Hclose3
  imod (linUD_commit γ g0 x _ Φ h S S' hrun Hst Hok'.nowrap) $$ [Hh HU] with ⟨Hh, HΦ⟩
  · iframe
  imod Hclose3 with -
  imod Hclose $$ [Hg Hh Hp Hr Hs] with -
  · inext
    iunfold kInvDBody
    iexists v
    iframe Hg
    iunfold kInvDV
    iexists σl
    iframe Hlb
    isplitr
    · ipureintro; exact Hv
    iunfold kInvDW
    iexists _, S', M, nx
    iframe
    ipureintro; exact ⟨hel, runF_snoc g0 h S S' _ hrun Hst, Hok'⟩
  imodintro
  iframe HΦ
  ipureintro; exact HPp

/-- **A lower bound of the store's changes past the seeded revision** (`kInv_lb_seed`). -/
theorem kInvD_lb_seed (γ : KNames) (c : StoreCfg GF DObj) (g0 : HSt) (γs γsh : GName) (σ₀ : KVState)
    (hg : uint.nat g0.st.rv ≤ g0.hist.length) :
    kInvD γ c g0 γs γsh σ₀ ⊢ |={⊤}=> ∃ l : List (List mvcc.Change), monoListLbOwn γ.ch l ∗
      ⌜uint.nat g0.st.rv ≤ l.length⌝ := by
  iintro #Hinv
  iunfold kInvD at Hinv
  icases Hinv with ⟨#Hinv, %HbD⟩
  iinv Hinv with >Hi Hclose
  iunfold kInvDBody at Hi
  icases Hi with ⟨%v, Hg, HV⟩
  iunfold kInvDV at HV
  icases HV with ⟨%σl, %Hv, #Hlb, HW⟩
  iunfold kInvDW at HW
  icases HW with ⟨%h, %S, %M, %nx, Hh, Hp, Hr, Hs, %Hpure⟩
  obtain ⟨hel, hrun, hok⟩ := Hpure
  ihave Hl0 := monoListLbOwn_nil (GF := GF) (A := List mvcc.Change) γ.ch
  imod Hl0 with #Hl0
  ihave ⟨Hr, #Hlσ, %Hpk⟩ := revOwnD_lb γ σl [] $$ [Hr]
  · iframe Hr Hl0
  have hrev : σl.rev = σl.changes.length := by unfold KVState.rev; rw [Hpk.2.1, Nat.zero_add]
  obtain ⟨cf, hcf, -, hlen, -⟩ := hok.cfg
  have hge := runF_hist_ge g0 decOp h (fInit g0) S (fun c hc => sReach_hist_le hc) hrun cf hcf
  imod Hclose $$ [Hg Hh Hp Hr Hs] with -
  · inext
    iunfold kInvDBody
    iexists v
    iframe Hg
    iunfold kInvDV
    iexists σl
    iframe Hlb
    isplitr
    · ipureintro; exact Hv
    iunfold kInvDW
    iexists h, S, M, nx
    iframe
    ipureintro; exact ⟨hel, hrun, hok⟩
  imodintro
  iexists σl.changes
  iframe Hlσ
  ipureintro; omega

end defs

end k8s_dist
end EtcdGrove
end Perennial
