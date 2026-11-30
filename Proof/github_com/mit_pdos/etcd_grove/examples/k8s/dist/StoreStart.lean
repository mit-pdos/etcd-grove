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

end ghost

end k8s_dist
end EtcdGrove
end Perennial

end
