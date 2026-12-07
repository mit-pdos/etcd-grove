/-
Lean-first (no Rocq counterpart).

# txnwork: the generator's forest lemmas (kv scw, 2026-12-06)

The pure lemmas the proofs of `gen.op`/`gen.ops`/`gen.node` and `genAny` take `GenDefs.lean`'s
`NB` and `Ext` through:

- `NB_mono` (an extended forest), `NB_set` (a forest changed below the node), and **`NB_tooMany`**:
  a node within its budget is not refused for too many operations (`tooManyOpsL`);
- `Ext_refl`, `Ext_trans` (generating in sequence), **`Ext_node`** (`node`'s: the placeholder at
  `len(subs)` replaced by the node its comparisons and branches make);
- **`genShape_txn`**: a transaction `genAny` builds (its comparisons and branches `Gen`'s shapes, its
  nested transactions `Ext [] subs` of its branches' references within `128` less its count) is
  `GenShape`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.GenDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section pure
variable [GooseExts]

theorem refsOps_append (a b : List TOp) : refsOps (a ++ b) = refsOps a ++ refsOps b := by
  simp [refsOps]

theorem refsOf_append (a b : List NodeM) : refsOf (a ++ b) = refsOf a ++ refsOf b := by
  simp [refsOf, refsOps]

theorem refsOf_cons (n : NodeM) (a : List NodeM) :
    refsOf (n :: a) = refsOps (n.thn ++ n.els) ++ refsOf a := by
  simp [refsOf, refsOps]

theorem mem_refsOps {op : TOp} {os : List TOp} (h : op ∈ os) (hk : op.Kind' = W64 3) :
    sint.Z op.Sub' ∈ refsOps os := by
  simp only [refsOps, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨op, ⟨h, hk⟩, rfl⟩

theorem refsOps_length_le (os : List TOp) : (refsOps os).length ≤ os.length := by
  simp only [refsOps, List.length_map]
  exact List.length_filter_le _ _

theorem refsOf_length_le (ns : List NodeM) : (refsOf ns).length ≤ (ns.map nsize).sum := by
  induction ns with
  | nil => simp [refsOf, refsOps]
  | cons n ns ih =>
    rw [refsOf_cons, List.length_append, List.map_cons, List.sum_cons]
    have := refsOps_length_le (n.thn ++ n.els)
    simp only [List.length_append] at this
    simp only [nsize]
    omega

theorem NB_mono {ns ns' : List NodeM} (hpre : ns'.take ns.length = ns) {r b : Int}
    (h : NB ns r b) : NB ns' r b := by
  induction h with
  | mk r b n hr hn hopc hlt hk ih =>
    refine NB.mk r b n hr ?_ hopc hlt ih
    have hl : r.toNat < ns.length := (List.getElem?_eq_some_iff.1 hn).1
    have : ns[r.toNat]? = ns'[r.toNat]? := by
      conv => lhs; rw [← hpre]
      rw [List.getElem?_take]
      simp [hl]
    rw [← this]; exact hn

theorem NB_set {ns : List NodeM} {i : Nat} {x : NodeM} {r b : Int} (h : NB ns r b)
    (hi : (i : Int) < r) : NB (ns.set i x) r b := by
  revert hi
  induction h with
  | mk r b n hr hn hopc hlt hk ih =>
    intro hi
    refine NB.mk r b n hr ?_ hopc hlt (fun op hop hk3 => ih op hop hk3 (Int.lt_trans hi (hlt op hop hk3)))
    rw [List.getElem?_set]
    have : i ≠ r.toNat := by omega
    simp [this, hn]

theorem NB_tooMany (x : InM) {r b : Int} (h : NB x.subs r b) :
    ∀ fr : Int, fr < r → b < 2 ^ 63 → tooManyOpsL x (nodeTxL x fr r) (W64 b) = false := by
  induction h with
  | mk r b n hr hn hopc hlt hk ih =>
    intro fr hfr hb
    have hrl : r.toNat < x.subs.length := (List.getElem?_eq_some_iff.1 hn).1
    have hnt : nodeTxL x fr r = ⟨n.cmps, n.thn, n.els, r⟩ := by
      unfold nodeTxL
      rw [if_pos ⟨hfr, by omega⟩]
      simp [List.getD_eq_getElem?_getD, hn]
    have hb0 : 0 ≤ b := Int.le_trans (Int.natCast_nonneg _) hopc
    have hbz : sint.Z (W64 b) = b := by word
    rw [tooManyOpsL_unfold, hnt]
    simp only [opcN] at hopc
    simp only
    rw [if_neg (by rw [hbz]; omega), List.any_eq_false]
    intro op hop
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro hk3
    have hsub : W64 b - W64 ((max (max n.cmps.length n.thn.length) n.els.length : Nat) : Int) =
        W64 (b - ((max (max n.cmps.length n.thn.length) n.els.length : Nat) : Int)) := by
      word
    rw [hsub]
    have := ih op hop hk3 r (hlt op hop hk3) (by omega)
    simp only [opcN] at this
    rw [this]
    simp

theorem Ext_refl (ns : List NodeM) (bud b : Int) (h : 0 ≤ bud) : Ext ns ns [] bud bud b where
  pre := List.take_length
  le := Nat.le_refl _
  nodup := by simp [refsOf, refsOps]
  range := by simp [refsOf, refsOps]
  count := by simp [refsOf, refsOps]
  size := by simp
  bud0 := h
  nb := by simp
  shape := by simp

theorem drop_split {ns ns1 ns2 : List NodeM} (h1 : ns1.take ns.length = ns)
    (h2 : ns2.take ns1.length = ns1) (hle : ns.length ≤ ns1.length) :
    ns2.drop ns.length = ns1.drop ns.length ++ ns2.drop ns1.length := by
  have e : ns2 = ns1 ++ ns2.drop ns1.length := by
    conv => lhs; rw [← List.take_append_drop ns1.length ns2]
    rw [h2]
  conv => lhs; rw [e]
  rw [List.drop_append_of_le_length hle]

theorem Ext_trans {ns ns1 ns2 : List NodeM} {rs1 rs2 : List Int} {bud bud1 bud2 b : Int}
    (h1 : Ext ns ns1 rs1 bud bud1 b) (h2 : Ext ns1 ns2 rs2 bud1 bud2 b) :
    Ext ns ns2 (rs1 ++ rs2) bud bud2 b := by
  have hd := drop_split h1.pre h2.pre h1.le
  have hn1 := h1.nodup
  have hn2 := h2.nodup
  have hr1 := h1.range
  have hr2 := h2.range
  refine ⟨?_, Nat.le_trans h1.le h2.le, ?_, ?_, ?_, ?_, h2.bud0, ?_, ?_⟩
  · have := congrArg (List.take ns.length) h2.pre
    rw [List.take_take, Nat.min_eq_left h1.le] at this
    rw [this, h1.pre]
  · rw [hd, refsOf_append]
    have hp : (rs1 ++ rs2 ++ (refsOf (ns1.drop ns.length) ++ refsOf (ns2.drop ns1.length))).Perm
        ((rs1 ++ refsOf (ns1.drop ns.length)) ++ (rs2 ++ refsOf (ns2.drop ns1.length))) := by
      rw [List.perm_iff_count]; intro a; simp only [List.count_append]; omega
    rw [hp.nodup_iff, List.nodup_append]
    refine ⟨hn1, hn2, ?_⟩
    intro a ha c hc hac
    have := hr1 a ha
    have := hr2 c hc
    omega
  · rw [hd, refsOf_append]
    intro r hr
    simp only [List.mem_append] at hr
    have hl2 : ns1.length ≤ ns2.length := h2.le
    have hl1 : ns.length ≤ ns1.length := h1.le
    rcases hr with (hr | hr) | (hr | hr)
    · have := hr1 r (List.mem_append_left _ hr); omega
    · have := hr2 r (List.mem_append_left _ hr); omega
    · have := hr1 r (List.mem_append_right _ hr); omega
    · have := hr2 r (List.mem_append_right _ hr); omega
  · rw [hd, refsOf_append, List.length_append]
    have c1 := h1.count
    have c2 := h2.count
    simp only [List.length_append] at c1 c2 ⊢
    omega
  · rw [hd, List.map_append, List.sum_append]
    have s1 := h1.size
    have s2 := h2.size
    push_cast
    omega
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact NB_mono h2.pre (h1.nb r hr)
    · exact h2.nb r hr
  · rw [hd]
    intro n hn
    rcases List.mem_append.1 hn with hn | hn
    · exact h1.shape n hn
    · exact h2.shape n hn

theorem Ext_node (ns ns1 ns2 : List NodeM) (cs : List Cmp) (th el : List TOp)
    (bud budA bud1 bud2 b : Int)
    (hA : budA + cs.length + th.length + el.length = bud)
    (h1 : Ext (ns ++ [⟨[], [], []⟩]) ns1 (refsOps th) budA bud1 (b - opcN ⟨cs, th, el⟩))
    (h2 : Ext ns1 ns2 (refsOps el) bud1 bud2 (b - opcN ⟨cs, th, el⟩))
    (hopc : (opcN ⟨cs, th, el⟩ : Int) ≤ b)
    (hcs : ∀ c ∈ cs, cmpOkG c) (hops : ∀ op ∈ th ++ el, opOkG op) :
    Ext ns (ns2.set ns.length ⟨cs, th, el⟩) [(ns.length : Int)] bud bud2 b := by
  have h := Ext_trans h1 h2
  have hlen : (ns ++ [(⟨[], [], []⟩ : NodeM)]).length = ns.length + 1 := by simp
  have hpre := h.pre
  have hnd := h.nodup
  have hrg := h.range
  have hct := h.count
  have hsz := h.size
  have hsh := h.shape
  rw [hlen] at hpre hnd hrg hct hsz hsh
  generalize hrest : ns2.drop (ns.length + 1) = rest at hnd hrg hct hsz hsh
  have e2 : ns2 = ns ++ (⟨[], [], []⟩ : NodeM) :: rest := by
    rw [← List.take_append_drop (ns.length + 1) ns2, hpre, hrest]; simp
  have e3 : ns2.set ns.length ⟨cs, th, el⟩ = ns ++ (⟨cs, th, el⟩ : NodeM) :: rest := by
    rw [e2, List.set_append_right _ _ (Nat.le_refl _)]; simp
  have hl2 : ns2.length = ns.length + 1 + rest.length := by rw [e2]; simp; omega
  have hrefs : refsOf ((⟨cs, th, el⟩ : NodeM) :: rest) = refsOps th ++ refsOps el ++ refsOf rest := by
    rw [refsOf_cons, refsOps_append]
  have hdrop : (ns ++ (⟨cs, th, el⟩ : NodeM) :: rest).drop ns.length = ⟨cs, th, el⟩ :: rest := by simp
  have hgt : ∀ r ∈ refsOps th ++ refsOps el, (ns.length : Int) < r := by
    intro r hr; have := hrg r (List.mem_append_left _ hr); omega
  have hNB : NB (ns2.set ns.length ⟨cs, th, el⟩) (ns.length : Int) b := by
    refine NB.mk _ b ⟨cs, th, el⟩ (Int.natCast_nonneg _) ?_ hopc ?_ ?_
    · rw [e3]; simp
    · intro op hop hk
      have : sint.Z op.Sub' ∈ refsOps th ++ refsOps el := by
        rw [← refsOps_append]; exact mem_refsOps hop hk
      exact hgt _ this
    · intro op hop hk
      have hm : sint.Z op.Sub' ∈ refsOps th ++ refsOps el := by
        rw [← refsOps_append]; exact mem_refsOps hop hk
      exact NB_set (h.nb _ hm) (hgt _ hm)
  rw [e3] at hNB ⊢
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, h.bud0, ?_, ?_⟩
  · rw [hdrop, hrefs]
    simp only [List.singleton_append, List.nodup_cons]
    refine ⟨?_, hnd⟩
    intro hm
    rcases List.mem_append.1 hm with hm | hm
    · have := hgt _ hm; omega
    · have := hrg _ (List.mem_append_right _ hm); omega
  · rw [hdrop, hrefs]
    intro r hr
    simp only [List.singleton_append, List.mem_cons] at hr
    simp only [List.length_append, List.length_cons]
    rcases hr with rfl | hr
    · omega
    · have := hrg r hr; omega
  · rw [hdrop, hrefs]
    simp only [List.length_cons, List.singleton_append, List.length_append] at hct ⊢
    omega
  · rw [hdrop]
    simp only [List.map_cons, List.sum_cons, nsize]
    push_cast
    omega
  · intro r hr
    rw [List.mem_singleton.1 hr]; exact hNB
  · rw [hdrop]
    intro n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact ⟨hcs, hops⟩
    · exact hsh n hn

theorem sum_map_one_add (l : List NodeM) :
    (l.map fun n => 1 + n.cmps.length + n.thn.length + n.els.length).sum = l.length + (l.map nsize).sum := by
  induction l with
  | nil => simp
  | cons n l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, nsize]; omega

theorem allRefs_eq_refs (x : InM) : allRefs x = refsOps x.thn ++ refsOps x.els ++ refsOf x.subs := by
  simp [allRefs, refsOf, refsOps]

theorem genShape_txn (x : InM) (hk : x.kind = W64 3)
    (hc : x.cmps.length ≤ 128) (ht : x.thn.length ≤ 128) (he : x.els.length ≤ 128)
    (hne : x.thn ++ x.els ≠ [])
    (hcs : ∀ c ∈ x.cmps, cmpOkG c) (hops : ∀ op ∈ x.thn ++ x.els, opOkG op) (bud' : Int)
    (hx : Ext [] x.subs (refsOps x.thn ++ refsOps x.els) 1024 bud' (128 - opcN ⟨x.cmps, x.thn, x.els⟩)) :
    GenShape x := by
  have hnd := hx.nodup
  have hct := hx.count
  have hsz := hx.size
  have hsh := hx.shape
  have hrg := hx.range
  have hb0 := hx.bud0
  simp only [List.length_nil, List.drop_zero] at hnd hct hsz hsh hrg
  have hsum : ((x.subs.map nsize).sum : Int) ≤ 1024 := by omega
  have hops' : ∀ op ∈ x.thn ++ x.els ++ x.subs.flatMap (fun n => n.thn ++ n.els), opOkG op := by
    intro op hop
    rcases List.mem_append.1 hop with hop | hop
    · exact hops op hop
    · obtain ⟨n, hn, hop⟩ := List.mem_flatMap.1 hop
      exact (hsh n hn).2 op hop
  have hwork : WorkIn x := by
    refine ⟨by rw [allRefs_eq_refs]; exact hnd, ?_, ?_⟩
    · have h1 := refsOps_length_le x.thn
      have h2 := refsOps_length_le x.els
      have h3 := refsOf_length_le x.subs
      simp only [List.length_append] at hct
      unfold sizeIn
      rw [sum_map_one_add]
      omega
    · intro k hkp
      unfold putKeys at hkp
      rw [if_neg (by rw [hk]; decide), List.nil_append] at hkp
      obtain ⟨op, hop, rfl⟩ := List.mem_map.1 hkp
      obtain ⟨hop, hk1⟩ := List.mem_filter.1 hop
      exact ((hops' op hop).2.2.2.1 (of_decide_eq_true hk1)).1
  refine ⟨by rw [hk]; decide, by rw [hk]; decide, fun h => absurd (hk.symm.trans h) (by decide),
    fun h => absurd (hk.symm.trans h) (by decide), fun h => absurd (hk.symm.trans h) (by decide),
    hwork, fun _ => ⟨hc, ht, he, hne, ?_, hops', ?_, ?_⟩⟩
  · intro c hc'
    rcases List.mem_append.1 hc' with hc' | hc'
    · exact hcs c hc'
    · obtain ⟨n, hn, hc'⟩ := List.mem_flatMap.1 hc'
      exact (hsh n hn).1 c hc'
  · have : (x.subs.map fun n => n.cmps.length + n.thn.length + n.els.length) = x.subs.map nsize := rfl
    rw [this]; omega
  · have hopc : (opcN ⟨x.cmps, x.thn, x.els⟩ : Int) ≤ 128 := by simp only [opcN]; omega
    rw [tooManyOpsL_unfold]
    split
    · rename_i hlt
      exfalso
      simp only [topTxL, opcN] at hlt hopc
      rw [show sint.Z (W64 128) = 128 by decide] at hlt
      omega
    rw [List.any_eq_false]
    intro op hop
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro hk3
    simp only [topTxL] at hop ⊢
    have hm : sint.Z op.Sub' ∈ refsOps x.thn ++ refsOps x.els := by
      rw [← refsOps_append]; exact mem_refsOps hop hk3
    have hr := hrg _ (List.mem_append_left _ hm)
    have := NB_tooMany x (hx.nb _ hm) (-1) (by omega) (by simp only [opcN] at hopc ⊢; omega)
    simp only [opcN] at this
    have hsub : W64 128 - W64 ((max (max x.cmps.length x.thn.length) x.els.length : Nat) : Int) =
        W64 (128 - ((max (max x.cmps.length x.thn.length) x.els.length : Nat) : Int)) := by word
    rw [hsub, this]
    simp

theorem genShape_leaf (x : InM) (hc : x.cmps = []) (ht : x.thn = []) (he : x.els = [])
    (hs : x.subs = [])
    (hk : (x.kind = W64 0 ∧ x.key ∈ wksL ∧ endOkG x.end_ ∧ optOkG x.opt) ∨
      (x.kind = W64 1 ∧ x.key ∈ wksL ∧ ignValOkG x.ign x.val) ∨
      (x.kind = W64 2 ∧ x.key ∈ wksL ∧ endOkG x.end_)) : GenShape x := by
  have hwork : WorkIn x := by
    refine ⟨by simp [allRefs, ht, he, hs], by simp [sizeIn, hc, ht, he, hs], ?_⟩
    intro k hkp
    simp only [putKeys, ht, he, hs, List.append_nil, List.flatMap_nil, List.filter_nil,
      List.map_nil] at hkp
    split at hkp
    · rcases hk with ⟨h0, -⟩ | ⟨-, hkey, -⟩ | ⟨h2, -⟩
      · rename_i h1; rw [h1] at h0; exact absurd h0 (by decide)
      · simp only [List.mem_singleton] at hkp; rw [hkp]; exact hkey
      · rename_i h1; rw [h1] at h2; exact absurd h2 (by decide)
    · simp at hkp
  rcases hk with ⟨h0, hkey, hend, hopt⟩ | ⟨h1, hkey, hign⟩ | ⟨h2, hkey, hend⟩
  · refine ⟨by rw [h0]; decide, by rw [h0]; decide, fun _ => ⟨hkey, hend, hopt⟩,
      fun h => absurd (h0.symm.trans h) (by decide), fun h => absurd (h0.symm.trans h) (by decide),
      hwork, fun h => absurd (h0.symm.trans h) (by decide)⟩
  · refine ⟨by rw [h1]; decide, by rw [h1]; decide, fun h => absurd (h1.symm.trans h) (by decide),
      fun _ => ⟨hkey, hign⟩, fun h => absurd (h1.symm.trans h) (by decide),
      hwork, fun h => absurd (h1.symm.trans h) (by decide)⟩
  · refine ⟨by rw [h2]; decide, by rw [h2]; decide, fun h => absurd (h2.symm.trans h) (by decide),
      fun h => absurd (h2.symm.trans h) (by decide), fun _ => ⟨hkey, hend⟩,
      hwork, fun h => absurd (h2.symm.trans h) (by decide)⟩

end pure

end etcd_txnlin
end EtcdGrove
end Perennial
