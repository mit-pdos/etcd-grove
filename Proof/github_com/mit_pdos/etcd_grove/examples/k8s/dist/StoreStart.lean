/- Lean-first (no Rocq counterpart).

# The store's start (k8s-dist K12b-19, S8)

What `k8s_start` needs for the store beyond the seed phase (`SeedPhase.lean`): the seed puts' facts
(`seedAU`'s arguments at `fA := kvOpStep (seedOp kA)`, `fB := kvOpStep (seedOp kB)`, the prefix `regP`,
`okS := fun _ => True`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.SeedPhase
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreInv
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreFire
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Seed
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SeedSharedDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVOpStepRev

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode k8s
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj item)
open go_etcd_io.etcd.server.v3.etcdserver etcd_dist k8s_etcd3

section pure
variable [GooseExts]

/-- **A seed put is local to `regP`** (`pfxLocal_putKey` at its key `mkeyL k`). -/
theorem seedOp_local (k : GoString) : PfxLocal regP (kvOpStep (seedOp k)) :=
  pfxLocal_putKey regP (mkeyL k) (v0 k) (regP_mkeyL k)

/-- A local update's changes extend the state's. -/
theorem pfxLocal_changes_prefix {p : GoString} {f : KVState → KVState} (hf : PfxLocal p f)
    (σ : KVState) : σ.changes <+: (f σ).changes := by
  obtain ⟨-, -, new, hn, -⟩ := hf.2 σ
  exact ⟨new, hn.symm⟩

/-- A seed put's changes extend the state's. -/
theorem seedOp_changes_prefix (k : GoString) (σ : KVState) :
    σ.changes <+: (kvOpStep (seedOp k) σ).changes :=
  pfxLocal_changes_prefix (seedOp_local k) σ

/-- A seed put raises the revision by at most one. -/
theorem seedOp_rev_le (k : GoString) (σ : KVState) : (kvOpStep (seedOp k) σ).rev ≤ σ.rev + 1 :=
  etcd_authlease.kvOpStep_rev_le_succ _ σ

/-- `seedAU`'s `hf` at seed `A` or `B`. -/
theorem seedOp_local_if (b : Bool) :
    PfxLocal regP (if b then kvOpStep (seedOp kA) else kvOpStep (seedOp kB)) := by
  cases b <;> exact seedOp_local _

/-- `seedAU`'s `h1` at seed `A` or `B`. -/
theorem seedOp_rev_le_if (b : Bool) (σ : KVState) :
    ((if b then kvOpStep (seedOp kA) else kvOpStep (seedOp kB)) σ).rev ≤ σ.rev + 1 := by
  cases b <;> exact seedOp_rev_le _ σ

/-- `seedAU`'s `hok` at `okS := fun _ => True`. -/
theorem seedOp_ok_if (b : Bool) :
    ∀ σ new, ((if b then kvOpStep (seedOp kA) else kvOpStep (seedOp kB)) σ).changes = σ.changes ++ new →
      ∀ cs ∈ new, ∀ c ∈ cs, (fun _ : mvcc.Change => True) c :=
  fun _ _ _ _ _ _ _ => trivial

/-- A seed put's state: its key's put at the next revision, nothing else. -/
theorem seedOp_kvs (k : GoString) (σ : KVState) :
    (kvOpStep (seedOp k) σ).kvs = putKv (W64 ((σ.rev + 1 : Nat) : Int)) (mkeyL k) (v0 k) (W64 0) σ.kvs :=
  kvOpStep_putKey_kvs' (mkeyL k) (v0 k) σ

/-- **A seed put appends one revision of one change** (the compaction revision and the base kept). -/
theorem seedOp_hist (k : GoString) (σ : KVState) :
    (kvOpStep (seedOp k) σ).compacted = σ.compacted ∧ (kvOpStep (seedOp k) σ).base = σ.base ∧
      ∃ ch : mvcc.Change, (kvOpStep (seedOp k) σ).changes = σ.changes ++ [[ch]] := by
  rw [show kvOpStep (seedOp k) σ = _ from kvOpStep_putKey_eq' (mkeyL k) (v0 k) σ]
  simp only [KVState.commit, reduceCtorEq, ite_false]
  exact ⟨trivial, trivial, _, rfl⟩

/-- A seed put keeps the key-values of every other key. -/
theorem seedOp_kvs_other (k : GoString) (σ : KVState) (k' : GoString) (hk : k' ≠ mkeyL k) :
    (kvOpStep (seedOp k) σ).kvs.filter (fun v => decide (v.key = k')) =
      σ.kvs.filter (fun v => decide (v.key = k')) := by
  rw [seedOp_kvs]
  apply filter_putKv_other
  intro v hv
  simp only [decide_eq_true_eq] at hv
  rw [hv]; exact hk

/-- A seed put extends the state it starts from. -/
theorem seedOp_ext (k : GoString) (σ : KVState) : KVExt σ (kvOpStep (seedOp k) σ) :=
  ⟨(seedOp_hist k σ).1, (seedOp_hist k σ).2.1, seedOp_changes_prefix k σ⟩

theorem kvExt_trans {σa σb σc : KVState} (h1 : KVExt σa σb) (h2 : KVExt σb σc) : KVExt σa σc :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h1.2.2.trans h2.2.2⟩

/-- **The seed phase's foreign stretches** (from `seedInv_end`'s facts): the revisions from the start to the
first seed's state, and from the first seed's post-state to the second's state, change no key under `regP`. -/
theorem seeded_foreign {σ₀ σ1 σ2 : KVState} (k1 : GoString) (h1 : KVExt σ₀ σ1) (h2 : KVExt σ₀ σ2)
    (e1 : pfxVH regP σ1 = pfxVH regP σ₀) (hp : (kvOpStep (seedOp k1) σ1).changes <+: σ2.changes)
    (e2 : pfxVH regP σ2 = pfxVH regP (kvOpStep (seedOp k1) σ1)) :
    (∀ cs ∈ σ1.changes.drop σ₀.changes.length, ∀ ch ∈ cs, ¬ regP <+: ch.key) ∧
    (∀ cs ∈ σ2.changes.drop (kvOpStep (seedOp k1) σ1).changes.length, ∀ ch ∈ cs, ¬ regP <+: ch.key) := by
  have hA : KVExt σ₀ (kvOpStep (seedOp k1) σ1) := kvExt_trans h1 (seedOp_ext k1 σ1)
  exact ⟨pfxChs_same_ext (σ₀ := σ₀) ⟨rfl, rfl, List.prefix_refl _⟩ h1 h1.2.2 (congrArg Prod.snd e1),
    pfxChs_same_ext hA h2 hp (congrArg Prod.snd e2)⟩

/-! ### The seeded history as foreign steps and seed steps -/

/-- **One seed put on the model's history**: the store with `k`'s seed item at the next revision. -/
def seedL (h : HSt) (k : GoString) : HSt :=
  ⟨⟨setItemL h.st.items (seedItem k (h.st.rv + W64 1)), h.st.rv + W64 1⟩,
    h.hist ++ [⟨setItemL h.st.items (seedItem k (h.st.rv + W64 1)), h.st.rv + W64 1⟩]⟩

theorem w64_succ (a : Nat) : W64 (a : Int) + W64 1 = W64 ((a + 1 : Nat) : Int) := by
  push_cast; word

/-- `n` foreign steps. -/
def foreignN : Nat → HSt → HSt
  | 0, h => h
  | n + 1, h => foreignN n (foreignL h)

theorem foreignN_succ' : ∀ (n : Nat) (h : HSt), foreignN (n + 1) h = foreignL (foreignN n h)
  | 0, _ => rfl
  | n + 1, h => by rw [foreignN, foreignN_succ' n (foreignL h)]; rfl

/-- **`n` foreign steps** (the closed form): the store repeated at each revision after its own. -/
theorem foreignL_iter (h : HSt) : ∀ n, uint.nat h.st.rv + n < 2 ^ 64 →
    foreignN n h = ⟨⟨h.st.items, W64 ((uint.nat h.st.rv + n : Nat) : Int)⟩,
      h.hist ++ padL h.st.items (uint.nat h.st.rv + 1) (uint.nat h.st.rv + n + 1)⟩
  | 0, _ => by
    obtain ⟨⟨its, rv⟩, hs⟩ := h
    simp only [foreignN, padL_self, List.append_nil, Nat.add_zero]
    congr 2; word
  | n + 1, hn => by
    rw [foreignN_succ', foreignL_iter h n (by omega)]
    simp only [foreignL, w64_succ]
    rw [show uint.nat h.st.rv + (n + 1) + 1 = (uint.nat h.st.rv + n + 1) + 1 by omega,
      padL_snoc h.st.items (uint.nat h.st.rv + 1) (uint.nat h.st.rv + n + 1) (by omega), List.append_assoc,
      show uint.nat h.st.rv + (n + 1) = uint.nat h.st.rv + n + 1 by omega]

/-- **`seedStepL` is foreign steps up to the revision before `rv`, then a seed put.** -/
theorem seedStepL_eq (h : HSt) (k : GoString) (rv : w64) (hlt : uint.nat h.st.rv < uint.nat rv) :
    seedStepL h k rv = seedL (foreignN (uint.nat rv - uint.nat h.st.rv - 1) h) k := by
  have hb : uint.nat rv < 2 ^ 64 := by word
  rw [foreignL_iter h _ (by omega)]
  have e : W64 ((uint.nat h.st.rv + (uint.nat rv - uint.nat h.st.rv - 1) : Nat) : Int) + W64 1 = rv := by
    rw [w64_succ, show uint.nat h.st.rv + (uint.nat rv - uint.nat h.st.rv - 1) + 1 = uint.nat rv by omega]
    word
  simp only [seedStepL, seedL, e, List.append_assoc]
  rw [show uint.nat h.st.rv + (uint.nat rv - uint.nat h.st.rv - 1) + 1 = uint.nat rv by omega]

end pure

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`kInvD`'s allocation, the ghost half** (D4): from regP's owner half at the seeded state `σl`, a lower
bound of `σl`'s changes in the share's history, the store's history at `σl`, and the pure facts at `σl` (the
relation at the model's initial state, `KHistID`'s parts, the revision room), the store's invariant on the
shared KV and lintest's initial state (for `pendD_alloc`). -/
theorem kInvD_alloc_of (c : StoreCfg GF DObj) (g0 : HSt) (γs γsh : GName) (σ₀ σl : KVState) (E : CoPset)
    (hext : KVExt σ₀ σl) (hok : KOkD c g0 (fInit g0) σl (∅ : GMap Nat Input) 0)
    (hh : σl.compacted = 0 ∧ OneChangeP σl ∧ 1 ≤ σl.rev) (hb : σ₀.rev + receiptBound GF ≤ 2 ^ 61) :
    ghostVar (GF := GF) γs (1 : Qp).half (pfxVH regP σl) ∗ monoListLbOwn γsh σl.changes ∗ shistOwn c σl ⊢
      |={E}=> ∃ γ : KNames, kInvD γ c g0 γs γsh σ₀ ∗ kStateD γ g0 (fInit g0) := by
  iintro ⟨Hs, #Hlb, Hsh⟩
  imod ghostVar_alloc (GF := GF) ([] : List OpV) with ⟨%γh, Hh⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Input) with ⟨%γp, Hp⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := KVState) with ⟨%γr, Hr⟩
  imod ghost_map_insert_persist σl.rev σl rfl $$ Hr with ⟨Hr, #He⟩
  imod (mono_list_own_alloc (GF := GF) σl.changes) with ⟨%γch, Hch, -⟩
  icases (ghostVar_split_half γh 1 ([] : List OpV)).1 $$ Hh with ⟨Hh1, Hh2⟩
  imod inv_alloc drvDInvN E (kInvDBody (GF := GF) ⟨γh, γp, γr, γch, σl.base⟩ c g0 γs γsh σ₀)
    $$ [Hh1 Hs Hp Hr Hch Hsh] with #Hinv
  · inext
    iunfold kInvDBody
    iexists (pfxVH regP σl)
    iframe Hs
    iunfold kInvDV
    iexists σl
    isplit
    · ipureintro; rfl
    iframe Hlb
    iunfold kInvDW
    iexists [], fInit g0, ∅, 0
    iframe Hh1 Hp Hsh
    isplitl [Hr Hch]
    · iunfold revOwnD
      iexists _
      iframe He Hr Hch
      ipureintro
      refine ⟨⟨GMap.lookup_insert _ _ _, fun n hn => by
        rw [GMap.lookup_insert_ne _ _ (by omega)]; rfl, fun n s hs => ?_⟩,
        ⟨hh.1, rfl, hh.2.1, hh.2.2⟩⟩
      by_cases e : σl.rev = n
      · subst e; rw [GMap.lookup_insert] at hs; cases hs; exact kvExt_refl _
      · rw [GMap.lookup_insert_ne _ _ e] at hs; cases hs
    · ipureintro; exact ⟨hext, rfl, hok⟩
  imodintro
  iexists ⟨γh, γp, γr, γch, σl.base⟩
  iunfold kInvD
  iframe Hinv
  isplitr
  · ipureintro; exact hb
  iunfold kStateD
  iexists []
  iframe Hh2
  ipureintro; rfl

open Classical in
/-- **A step keeping the key-values of every key but `K` changes at most one key** (under any prefix). -/
theorem chgOf_one_key (K q : GoString) (σa σb : KVState)
    (h : ∀ k', k' ≠ K → σb.kvs.filter (fun v => decide (v.key = k')) =
      σa.kvs.filter (fun v => decide (v.key = k'))) :
    (((chgOf σa σb).map Prod.fst).filter (fun k => decide (q <+: k))).length ≤ 1 := by
  have hall : ∀ a ∈ ((chgOf σa σb).map Prod.fst).filter (fun k => decide (q <+: k)), a = K := by
    intro a ha
    simp only [List.mem_filter, List.mem_map] at ha
    obtain ⟨⟨⟨a', x⟩, hax, rfl⟩, -⟩ := ha
    show a' = K
    by_cases hne : a' = K
    · exact hne
    exfalso
    have he := h a' hne
    have hmem : ∀ v : EtcdKv, v.key = a' → (v ∈ σb.kvs ↔ v ∈ σa.kvs) := fun v hv => by
      have := congrArg (v ∈ ·) he
      simpa [List.mem_filter, hv] using this
    rcases chgOf_keys σa σb a' x hax with ⟨v, hv, hv0, hk⟩ | ⟨⟨v, hv, hk⟩, hd⟩
    · exact hv0 ((hmem v hk).1 hv)
    · exact hd v ((hmem v hk).2 hv) hk
  have hnd : (((chgOf σa σb).map Prod.fst).filter (fun k => decide (q <+: k))).Nodup :=
    (chgOf_nodup σa σb σa.kvs_sorted σb.kvs_sorted).sublist List.filter_sublist
  generalize ((chgOf σa σb).map Prod.fst).filter (fun k => decide (q <+: k)) = L at hall hnd ⊢
  match L, hall, hnd with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: _, hall, hnd =>
    have ha := hall a (by simp)
    have hb := hall b (by simp)
    rw [List.nodup_cons] at hnd
    exact absurd (by simp [ha, hb]) hnd.1

/-- **The store's history over one revision changing at most one key under its prefix**
(`shistOwn_foreign1` with the entry's bound given instead of its foreignness). -/
theorem shistOwn_one1 (c : StoreCfg GF DObj) {σa σb : KVState} {cs : List mvcc.Change}
    (hc : σb.compacted = σa.compacted) (hb : σb.base = σa.base) (hm : σb.changes = σa.changes ++ [cs])
    (h1 : (((chgOf σa σb).map Prod.fst).filter (fun k => decide (c.pfx <+: k))).length ≤ 1)
    (hr : σb.rev < 2 ^ 63) :
    shistOwn (GF := GF) c σa ⊢ |==> shistOwn c σb := by
  obtain ⟨hrb, hkb⟩ := kvs_snoc hc hb hm
  have hnew : ∀ v ∈ σb.kvs, v ∈ σa.kvs ∨ v.modRev = W64 ((σb.rev : Nat) : Int) := by
    intro v hv
    rw [hkb] at hv
    by_cases hmr : v.modRev = W64 ((σa.rev + 1 : Nat) : Int)
    · right; rw [hmr, hrb]
    · left; exact txn.mem_applyChanges_modRev cs σa.kvs v hv hmr
  iintro H
  iunfold shistOwn at H
  icases H with ⟨Hh, #Ho⟩
  imod (histAuth_step c.γh σa σb hrb hnew (by omega)) $$ Hh with ⟨Hh, #Hs⟩
  imodintro
  iunfold shistOwn
  iframe Hh
  iunfold oneKeyRevs
  imodintro
  iintro %r %hr'
  by_cases hlast : r = σb.rev
  · subst hlast
    iunfold revSeen at Hs
    ihave He := Hs $$ %hrb
    iexists (chgOf σa σb)
    isplit
    · iexact He
    · ipureintro; exact h1
  · iunfold oneKeyRevs at Ho
    iapply Ho
    ipureintro; omega

/-- **The store's history over a seed put.** -/
theorem shistOwn_seed1 (c : StoreCfg GF DObj) (k : GoString) (σ : KVState)
    (hr : (kvOpStep (seedOp k) σ).rev < 2 ^ 63) :
    shistOwn (GF := GF) c σ ⊢ |==> shistOwn c (kvOpStep (seedOp k) σ) := by
  obtain ⟨hc, hb, ch, hm⟩ := seedOp_hist k σ
  exact shistOwn_one1 c hc hb hm (chgOf_one_key (mkeyL k) c.pfx σ _ (seedOp_kvs_other k σ)) hr

/-- `shistOwn` reads the state's compaction revision, base and changes only. -/
theorem shistOwn_congr (c : StoreCfg GF DObj) {σ σ' : KVState} (hc : σ'.compacted = σ.compacted)
    (hb : σ'.base = σ.base) (hch : σ'.changes = σ.changes) :
    shistOwn (GF := GF) c σ ⊢ shistOwn c σ' := by
  obtain ⟨c1, b1, ch1, l1⟩ := σ
  obtain ⟨c2, b2, ch2, l2⟩ := σ'
  simp only at hc hb hch
  subst hc hb hch
  exact .rfl

/-- **The store's history over foreign revisions, none or more** (`shistOwn_catchup` at an extension). -/
theorem shistOwn_catchup0 (c : StoreCfg GF DObj) (hcd : CfgD c) (σl σ : KVState) (hext : KVExt σl σ)
    (hf : ∀ cs ∈ σ.changes.drop σl.changes.length, ∀ ch ∈ cs, ¬ regP <+: ch.key) (hr : σ.rev < 2 ^ 63) :
    shistOwn (GF := GF) c σl ⊢ |==> shistOwn c σ := by
  obtain ⟨m, hm⟩ := hext.2.2
  have hd : σ.changes.drop σl.changes.length = m := by rw [← hm, List.drop_left]
  rw [hd] at hf
  by_cases hne : m = []
  · subst hne
    rw [List.append_nil] at hm
    iintro H
    imodintro
    iapply (shistOwn_congr c hext.1 hext.2.1 hm.symm)
    iexact H
  · exact shistOwn_catchup c hcd σl m σ hne hext.1 hext.2.1 hm.symm hf hr

/-- **The store's history through the seed phase** (K12b-19 plan, step 2): from the start `σ₀` to the second
seed's post-state, over the foreign stretches and the two seeds (`seedInv_end`'s facts). -/
theorem shistOwn_seeded (c : StoreCfg GF DObj) (hcd : CfgD c) {σ₀ σ1 σ2 : KVState} (k1 k2 : GoString)
    (h1 : KVExt σ₀ σ1) (h2 : KVExt σ₀ σ2)
    (e1 : pfxVH regP σ1 = pfxVH regP σ₀) (hp : (kvOpStep (seedOp k1) σ1).changes <+: σ2.changes)
    (e2 : pfxVH regP σ2 = pfxVH regP (kvOpStep (seedOp k1) σ1))
    (hr : (kvOpStep (seedOp k2) σ2).rev < 2 ^ 63) :
    shistOwn (GF := GF) c σ₀ ⊢ |==> shistOwn c (kvOpStep (seedOp k2) σ2) := by
  obtain ⟨hf1, hf2⟩ := seeded_foreign k1 h1 h2 e1 hp e2
  have hA : KVExt σ₀ (kvOpStep (seedOp k1) σ1) := kvExt_trans h1 (seedOp_ext k1 σ1)
  have hA2 : KVExt (kvOpStep (seedOp k1) σ1) σ2 := ⟨h2.1.trans hA.1.symm, h2.2.1.trans hA.2.1.symm, hp⟩
  have r1 := (seedOp_ext k1 σ1).rev_le
  have r2 := hA2.rev_le
  have r3 := (seedOp_ext k2 σ2).rev_le
  iintro H
  imod (shistOwn_catchup0 c hcd σ₀ σ1 h1 hf1 (by omega)) $$ H with H
  imod (shistOwn_seed1 c k1 σ1 (by omega)) $$ H with H
  imod (shistOwn_catchup0 c hcd _ σ2 hA2 hf2 (by omega)) $$ H with H
  iapply (shistOwn_seed1 c k2 σ2 hr)
  iexact H

/-! ### The relation at the seeded state (`kOkD_init`'s premises) -/

/-- `kOkD_init`'s premises but `kvWf`: the relation, the history's length, every revision the store's, the
workload's keys and short values under `/registry/`. -/
def SeedOk (c : StoreCfg GF DObj) (h : HSt) (σ : KVState) : Prop :=
  KRelH h σ ∧ h.hist.length = σ.rev ∧ kvWfHist c σ ∧ keysOkP σ ∧ valsOkP σ

/-- **Foreign revisions** (`kOkD_foreign_aux` without the configurations). -/
theorem seedOk_foreignN (c : StoreCfg GF DObj) (hcd : CfgD c) :
    ∀ (m : List (List mvcc.Change)) (h : HSt) (σa σb : KVState), SeedOk c h σa →
      σb.compacted = σa.compacted → σb.base = σa.base → σb.changes = σa.changes ++ m →
      (∀ cs ∈ m, ∀ ch ∈ cs, ¬ regP <+: ch.key) → σb.rev < 2 ^ 63 → SeedOk c (foreignN m.length h) σb
  | [], h, σa, σb, H, hc, hb, hm, hf, _ => by
    obtain ⟨er, -⟩ := at_congr hc hb (by simpa using hm)
    exact ⟨krelH_congr hc hb (by simpa using hm) H.1, by rw [er]; exact H.2.1,
      kvWfHist_congr c hc hb (by simpa using hm) H.2.2.1, keysOkP_foreign hc hb hm hf H.2.2.2.1,
      valsOkP_foreign hc hb hm hf H.2.2.2.2⟩
  | cs :: m, h, σa, σb, H, hc, hb, hm, hf, hr => by
    let σ' : KVState := { σa with changes := σa.changes ++ [cs] }
    have hcs : ∀ ch ∈ cs, ¬ regP <+: ch.key := hf cs List.mem_cons_self
    have hcs' : ∀ cs' ∈ [cs], ∀ ch ∈ cs', ¬ regP <+: ch.key := by simpa using hcs
    have hm' : σb.changes = σ'.changes ++ m := by rw [hm]; simp [σ']
    have hr' : σ'.rev < 2 ^ 63 := by
      have e1 : σb.rev = σa.compacted + σa.changes.length + (m.length + 1) := by
        unfold KVState.rev; rw [hc, hm]; simp; omega
      have e2 : σ'.rev = σa.compacted + σa.changes.length + 1 := by
        unfold KVState.rev; simp [σ']; omega
      omega
    obtain ⟨hk, hl⟩ := krelH_foreign1 (σa := σa) (σb := σ') H.1 H.2.1 rfl rfl rfl hcs hr'
    have H' : SeedOk c (foreignL h) σ' :=
      ⟨hk, hl, kvWfHist_foreign1 c hcd (σa := σa) (σb := σ') H.2.2.1 rfl rfl rfl hcs hr',
        keysOkP_foreign (σl := σa) (σ := σ') rfl rfl rfl hcs' H.2.2.2.1,
        valsOkP_foreign (σl := σa) (σ := σ') rfl rfl rfl hcs' H.2.2.2.2⟩
    exact seedOk_foreignN c hcd m (foreignL h) σ' σb H' hc hb hm'
      (fun cs' h' => hf cs' (List.mem_cons_of_mem _ h')) hr

theorem putKvNew_modRev (r : w64) (k val : GoString) (l : w64) (s : List EtcdKv) :
    (putKvNew r k val l s).modRev = r := by
  unfold putKvNew; split <;> rfl

/-- **One seed put** of a workload key whose seed value decodes to a short object. -/
theorem seedOk_seed1 (c : StoreCfg GF DObj) (hcd : CfgD c) (k : GoString) (d : DObj)
    (hi : ∀ rv, seedItem k rv = ⟨k, d.toObj rv, false⟩) (hd : driverCodec.dec (v0 k) = some (d, false))
    (hdl : d.val.length ≤ 2 ^ 20) (hkw : k ∈ wkKeysL) {h : HSt} {σa : KVState}
    (H : SeedOk c h σa) (hr : σa.rev + 1 < 2 ^ 63) :
    SeedOk c (seedL h k) (kvOpStep (seedOp k) σa) := by
  obtain ⟨hrel, hlen, hw, hk, hv⟩ := H
  obtain ⟨hc, hb, ch, hm⟩ := seedOp_hist k σa
  obtain ⟨hrb, -⟩ := kvs_snoc hc hb hm
  have hkvs := seedOp_kvs k σa
  have hsort : σa.kvs.Pairwise etcdKvLess := KVStore.kvs_sorted _
  have hat : ∀ r ≤ σa.rev, (kvOpStep (seedOp k) σa).at r = σa.at r :=
    kvNext_at (k8s.kvNext_step _ _ (by simp [seedOp, KVOp.isKV]) (seedOp_one _ _))
  -- the new revision's key-values: the seed's, or one of the last revision's
  have hmem : ∀ v ∈ ((kvOpStep (seedOp k) σa).at (kvOpStep (seedOp k) σa).rev).kvs,
      (v.key = mkeyL k ∧ v.value = v0 k ∧ v.modRev = W64 ((σa.rev + 1 : Nat) : Int)) ∨ v ∈ σa.kvs := by
    intro v hv'
    have hv'' : v ∈ (kvOpStep (seedOp k) σa).kvs := hv'
    rw [hkvs] at hv''
    rcases mem_putKv hv'' with rfl | h
    · exact Or.inl ⟨putKvNew_key _ _ _ _ _, putKvNew_value _ _ _ _ _, putKvNew_modRev _ _ _ _ _⟩
    · exact Or.inr h
  have hlast : ∀ v ∈ σa.kvs, v ∈ (σa.at σa.rev).kvs := fun v h => h
  have hrv : h.st.rv + W64 1 = W64 ((σa.rev + 1 : Nat) : Int) := by rw [← hrel.2.1.2.1, w64_succ]
  -- the current store
  have hS : KRelS (kvOpStep (seedOp k) σa).store (kvOpStep (seedOp k) σa).rev (seedL h k).st := by
    show KRelS _ _ ⟨setItemL h.st.items (seedItem k (h.st.rv + W64 1)), h.st.rv + W64 1⟩
    refine ⟨sortedI_setItemL _ _ hrel.2.1.1, by rw [hrv, hrb], fun n => ?_⟩
    rw [absK_mkeyL, lookupL_setItemL _ _ hrel.2.1.1, hi]
    have hk2 : (kvOpStep (seedOp k) σa).store.kvs = putKv (W64 ((σa.rev + 1 : Nat) : Int)) (mkeyL k) (v0 k)
        (W64 0) σa.kvs := hkvs
    rw [hk2]
    by_cases hn : k = n
    · subst hn
      rw [if_pos rfl, mvcc.findKey_putKv_self_eq hsort]
      have e : uint.nat (W64 ((σa.rev + 1 : Nat) : Int)) = σa.rev + 1 := by
        simp only [W64, uint.nat, BitVec.toNat_ofInt]; omega
      cases mvcc.findKey (mkeyL k) σa.kvs <;>
        simp only [Option.bind_some, hd, Option.map_some, PairRelH, ItemRelH, e, hrv] <;>
        first | trivial | exact ⟨rfl, rfl⟩
    · rw [if_neg hn, mvcc.findKey_putKv_other hsort _ _ _ _ _ (fun e => hn (mkeyL_inj e))]
      have := hrel.2.1.2.2 n
      rw [absK_mkeyL] at this
      exact this
  refine ⟨⟨by omega, hS, fun r h1 h2 => ?_, fun r hr' v hv' => ?_⟩, by simp [seedL, hlen, hrb], ?_, ?_, ?_⟩
  · have hrw : uint.nat (W64 (r : Int)) = r := by simp only [W64, uint.nat, BitVec.toNat_ofInt]; omega
    by_cases hle : r ≤ σa.rev
    · rw [hat r hle, show (seedL h k).hist = h.hist ++ [(seedL h k).st] from rfl,
        histAtL_snoc_le _ _ _ (by rw [hrw, hlen]; exact hle)]
      exact hrel.2.2.1 r h1 hle
    · have hre : r = (kvOpStep (seedOp k) σa).rev := by omega
      rw [show (seedL h k).hist = h.hist ++ [(seedL h k).st] from rfl,
        histAtL_snoc_gt _ _ _ (by rw [hrw, hlen]; omega), hre]
      exact hS
  · by_cases hle : r ≤ σa.rev
    · rw [hat r hle] at hv'; exact hrel.2.2.2 r hle v hv'
    · have hre : r = (kvOpStep (seedOp k) σa).rev := by omega
      subst hre
      rcases hmem v hv' with ⟨-, -, e⟩ | h'
      · rw [e]; simp only [W64, uint.Z, BitVec.toInt_ofInt] at *; word
      · exact hrel.2.2.2 σa.rev (Nat.le_refl _) v h'
  · intro r hr' v hv'
    by_cases hle : r ≤ σa.rev
    · rw [hat r hle] at hv'; exact hw r hle v hv'
    · have hre : r = (kvOpStep (seedOp k) σa).rev := by omega
      subst hre
      rcases hmem v hv' with ⟨-, e1, e⟩ | h'
      · refine ⟨fun _ => ?_, ?_, ?_⟩
        · rw [hcd.1, e1, hd]; simp
        all_goals rw [e]; simp only [W64, uint.nat, BitVec.toNat_ofInt]; omega
      · have := hw σa.rev (Nat.le_refl _) v h'
        exact ⟨this.1, this.2.1, by omega⟩
  · intro r hr' v hv' hp
    by_cases hle : r ≤ σa.rev
    · rw [hat r hle] at hv'; exact hk r hle v hv' hp
    · have hre : r = (kvOpStep (seedOp k) σa).rev := by omega
      subst hre
      rcases hmem v hv' with ⟨e0, -, -⟩ | h'
      · rw [e0]; exact List.mem_map_of_mem hkw
      · exact hk σa.rev (Nat.le_refl _) v h' hp
  · intro r hr' v hv' hp
    by_cases hle : r ≤ σa.rev
    · rw [hat r hle] at hv'; exact hv r hle v hv' hp
    · have hre : r = (kvOpStep (seedOp k) σa).rev := by omega
      subst hre
      rcases hmem v hv' with ⟨-, e1, -⟩ | h'
      · intro d' hd'
        rw [e1, hd] at hd'; cases hd'; exact hdl
      · exact hv σa.rev (Nat.le_refl _) v h' hp

/-- **The start** (the boot state: no key-value, one revision of no change, nothing compacted). -/
theorem seedOk_init (c : StoreCfg GF DObj) (σ₀ : KVState) (hk : σ₀.kvs = []) (hch : σ₀.changes = [[]])
    (hc0 : σ₀.compacted = 0) : SeedOk c seedInitL σ₀ := by
  have hrev : σ₀.rev = 1 := by unfold KVState.rev; rw [hc0, hch]; rfl
  have hb : σ₀.base.kvs = [] := by
    have := KVState.kvs_eq σ₀
    rw [hk, hc0, hch] at this
    simpa [runFrom, mvcc.applyChanges] using this.symm
  have hz : ∀ r, (σ₀.at r).kvs = [] := by
    intro r
    rw [KVState.at_kvs σ₀ r (by omega), hc0, hch]
    rcases r with _ | r
    · simp [runFrom, hb]
    · simp [runFrom, mvcc.applyChanges, hb]
  have h1 : uint.nat (W64 1) = 1 := by simp only [W64, uint.nat, BitVec.toNat_ofInt]; omega
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, by rw [hrev]; rfl, ?_, ?_, ?_⟩
  all_goals try (intro r _ v hv; rw [hz] at hv; cases hv)
  · rw [hrev]; exact krelS_st1 σ₀.store (hz σ₀.rev)
  · intro r hr1 hr2
    obtain rfl : r = 1 := by omega
    rw [show seedInitL.hist = [] ++ [st1] from rfl, histAtL_snoc_gt _ _ _ (by
      rw [show ((1 : Nat) : Int) = 1 from rfl, h1]; simp)]
    exact krelS_st1 _ (hz 1)

/-- **The seeded state** (`seedInv_end`'s facts at seeds `A` then `B`, the seeds' revisions `r1`, `r2`): the
seeded history `seedSharedL r1 r2` and the second seed's post-state satisfy `kOkD_init`'s premises. -/
theorem seedOk_seeded (c : StoreCfg GF DObj) (hcd : CfgD c) {σ₀ σ1 σ2 : KVState}
    (hk : σ₀.kvs = []) (hch : σ₀.changes = [[]]) (hc0 : σ₀.compacted = 0)
    (h1 : KVExt σ₀ σ1) (h2 : KVExt σ₀ σ2)
    (e1 : pfxVH regP σ1 = pfxVH regP σ₀) (hp : (kvOpStep (seedOp kA) σ1).changes <+: σ2.changes)
    (e2 : pfxVH regP σ2 = pfxVH regP (kvOpStep (seedOp kA) σ1)) (r1 r2 : w64)
    (hr1 : uint.nat r1 = σ1.rev + 1) (hr2 : uint.nat r2 = σ2.rev + 1)
    (hr : (kvOpStep (seedOp kB) σ2).rev + 1 < 2 ^ 63) :
    SeedOk c (seedSharedL r1 r2) (kvOpStep (seedOp kB) σ2) := by
  obtain ⟨hf1, hf2⟩ := seeded_foreign kA h1 h2 e1 hp e2
  have hA : KVExt σ₀ (kvOpStep (seedOp kA) σ1) := kvExt_trans h1 (seedOp_ext kA σ1)
  have hA2 : KVExt (kvOpStep (seedOp kA) σ1) σ2 := ⟨h2.1.trans hA.1.symm, h2.2.1.trans hA.2.1.symm, hp⟩
  obtain ⟨m1, hm1⟩ := h1.2.2
  obtain ⟨m2, hm2⟩ := hA2.2.2
  rw [← hm1, List.drop_left] at hf1
  rw [← hm2, List.drop_left] at hf2
  have hrev0 : σ₀.rev = 1 := by unfold KVState.rev; rw [hc0, hch]; rfl
  have hrev1 : σ1.rev = 1 + m1.length := by
    unfold KVState.rev; rw [h1.1, ← hm1, hc0, hch]; simp; omega
  obtain ⟨hca, hba, cha, hma⟩ := seedOp_hist kA σ1
  have hrevA : (kvOpStep (seedOp kA) σ1).rev = σ1.rev + 1 := (kvs_snoc hca hba hma).1
  have hrev2 : σ2.rev = (kvOpStep (seedOp kA) σ1).rev + m2.length := by
    unfold KVState.rev; rw [hA2.1, ← hm2]; simp; omega
  obtain ⟨hcb, hbb, chb, hmb⟩ := seedOp_hist kB σ2
  have hrevB : (kvOpStep (seedOp kB) σ2).rev = σ2.rev + 1 := (kvs_snoc hcb hbb hmb).1
  have S1 := seedOk_foreignN c hcd m1 seedInitL σ₀ σ1 (seedOk_init c σ₀ hk hch hc0) h1.1 h1.2.1 hm1.symm hf1
    (by omega)
  have SA := seedOk_seed1 c hcd kA dA seedItem_kA dec_v0A (by simp [dA]) (by simp [wkKeysL]) S1 (by omega)
  have h1n : uint.nat seedInitL.st.rv = 1 := by
    show uint.nat (W64 1) = 1; simp only [W64, uint.nat, BitVec.toNat_ofInt]; omega
  have eA : seedStepL seedInitL kA r1 = seedL (foreignN m1.length seedInitL) kA := by
    rw [seedStepL_eq _ _ _ (by omega), show uint.nat r1 - uint.nat seedInitL.st.rv - 1 = m1.length by omega]
  rw [← eA] at SA
  have S2 := seedOk_foreignN c hcd m2 _ _ σ2 SA hA2.1 hA2.2.1 hm2.symm hf2 (by omega)
  have SB := seedOk_seed1 c hcd kB dB seedItem_kB dec_v0B (by simp [dB]) (by simp [wkKeysL]) S2 (by omega)
  have eB : seedSharedL r1 r2 = seedL (foreignN m2.length (seedStepL seedInitL kA r1)) kB := by
    have hrA : uint.nat (seedStepL seedInitL kA r1).st.rv = uint.nat r1 := rfl
    unfold seedSharedL
    rw [seedStepL_eq _ _ _ (by omega),
      show uint.nat r2 - uint.nat (seedStepL seedInitL kA r1).st.rv - 1 = m2.length by omega]
  rw [eB]; exact SB

/-- **The relation at the seeded state** (`kOkD_init` at `seedOk_seeded`): what `kInvD_alloc_of` takes. -/
theorem kOkD_seeded (c : StoreCfg GF DObj) (hcd : CfgD c) {σ₀ σ1 σ2 : KVState}
    (hk : σ₀.kvs = []) (hch : σ₀.changes = [[]]) (hc0 : σ₀.compacted = 0)
    (h1 : KVExt σ₀ σ1) (h2 : KVExt σ₀ σ2)
    (e1 : pfxVH regP σ1 = pfxVH regP σ₀) (hp : (kvOpStep (seedOp kA) σ1).changes <+: σ2.changes)
    (e2 : pfxVH regP σ2 = pfxVH regP (kvOpStep (seedOp kA) σ1)) (r1 r2 : w64)
    (hr1 : uint.nat r1 = σ1.rev + 1) (hr2 : uint.nat r2 = σ2.rev + 1)
    (hr : (kvOpStep (seedOp kB) σ2).rev + 1 < 2 ^ 63) :
    KOkD c (seedSharedL r1 r2) (fInit (seedSharedL r1 r2)) (kvOpStep (seedOp kB) σ2) (∅ : GMap Nat Input) 0 :=
  have H := seedOk_seeded c hcd hk hch hc0 h1 h2 e1 hp e2 r1 r2 hr1 hr2 hr
  kOkD_init _ (kvWf_of_hist c _ H.2.2.1 hr) H.2.2.1 H.2.2.2.1 H.2.2.2.2 H.1 H.2.1

/-- **One change per revision under `/registry/` at the seeded state.** -/
theorem oneChangeP_seeded {σ₀ σ1 σ2 : KVState} (hch : σ₀.changes = [[]])
    (h1 : KVExt σ₀ σ1) (h2 : KVExt σ₀ σ2)
    (e1 : pfxVH regP σ1 = pfxVH regP σ₀) (hp : (kvOpStep (seedOp kA) σ1).changes <+: σ2.changes)
    (e2 : pfxVH regP σ2 = pfxVH regP (kvOpStep (seedOp kA) σ1)) :
    OneChangeP (kvOpStep (seedOp kB) σ2) := by
  obtain ⟨hf1, hf2⟩ := seeded_foreign kA h1 h2 e1 hp e2
  obtain ⟨m1, hm1⟩ := h1.2.2
  obtain ⟨m2, hm2⟩ := hp
  rw [← hm1, List.drop_left] at hf1
  rw [← hm2, List.drop_left] at hf2
  obtain ⟨-, -, cha, hma⟩ := seedOp_hist kA σ1
  obtain ⟨-, -, chb, hmb⟩ := seedOp_hist kB σ2
  have hz : ∀ cs : List mvcc.Change, (∀ ch ∈ cs, ¬ regP <+: ch.key) →
      (cs.filter (fun ch => decide (regP <+: ch.key))).length ≤ 1 := by
    intro cs h
    rw [List.filter_eq_nil_iff.2 (fun ch hc => by simpa using h ch hc)]; simp
  intro cs hcs
  rw [hmb, ← hm2, hma, ← hm1, hch] at hcs
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcs
  rcases hcs with (((rfl | h) | rfl) | h) | rfl
  · simp
  · exact hz cs (hf1 cs h)
  · exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  · exact hz cs (hf2 cs h)
  · exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- **`kInvD`'s allocation** (D4) after the seed phase (`seedInv_end`'s facts at seeds `A` then `B`, the seeds'
revisions `r1`, `r2`): from regP's owner half and a lower bound of the share's history at the second seed's
post-state, and the store's history at the boot state `σ₀`, the store's invariant on the shared KV at the
seeded history `seedSharedL r1 r2` and lintest's initial state. -/
theorem kInvD_alloc (c : StoreCfg GF DObj) (hcd : CfgD c) (γs γsh : GName) {σ₀ σ1 σ2 : KVState} (E : CoPset)
    (hk : σ₀.kvs = []) (hch : σ₀.changes = [[]]) (hc0 : σ₀.compacted = 0)
    (h1 : KVExt σ₀ σ1) (h2 : KVExt σ₀ σ2)
    (e1 : pfxVH regP σ1 = pfxVH regP σ₀) (hp : (kvOpStep (seedOp kA) σ1).changes <+: σ2.changes)
    (e2 : pfxVH regP σ2 = pfxVH regP (kvOpStep (seedOp kA) σ1)) (r1 r2 : w64)
    (hr1 : uint.nat r1 = σ1.rev + 1) (hr2 : uint.nat r2 = σ2.rev + 1)
    (hr : (kvOpStep (seedOp kB) σ2).rev + 1 < 2 ^ 63) (hb : 1 + receiptBound GF ≤ 2 ^ 61) :
    ghostVar (GF := GF) γs (1 : Qp).half (pfxVH regP (kvOpStep (seedOp kB) σ2)) ∗
        monoListLbOwn γsh (kvOpStep (seedOp kB) σ2).changes ∗ shistOwn c σ₀ ⊢
      |={E}=> ∃ γ : KNames, kInvD γ c (seedSharedL r1 r2) γs γsh σ₀ ∗
        kStateD γ (seedSharedL r1 r2) (fInit (seedSharedL r1 r2)) := by
  have hext : KVExt σ₀ (kvOpStep (seedOp kB) σ2) := kvExt_trans h2 (seedOp_ext kB σ2)
  have hrev0 : σ₀.rev = 1 := by unfold KVState.rev; rw [hc0, hch]; rfl
  have hle := hext.rev_le
  iintro ⟨Hs, #Hlb, Hsh⟩
  imod (shistOwn_seeded c hcd kA kB h1 h2 e1 hp e2 (by omega)) $$ Hsh with Hsh
  iapply (kInvD_alloc_of c (seedSharedL r1 r2) γs γsh σ₀ _ E hext
    (kOkD_seeded c hcd hk hch hc0 h1 h2 e1 hp e2 r1 r2 hr1 hr2 hr)
    ⟨hext.1.trans hc0, oneChangeP_seeded hch h1 h2 e1 hp e2, by omega⟩ (by omega))
  iframe Hs Hsh
  iexact Hlb

end ghost

end k8s_dist
end EtcdGrove
end Perennial

end
