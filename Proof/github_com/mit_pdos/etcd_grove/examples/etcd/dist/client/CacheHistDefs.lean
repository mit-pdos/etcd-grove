/- Lean-first (no Rocq counterpart).

# The cache workload's history: its vocabulary (cachelin step 5, `cacheHistory`, `RunCache`)

`cacheHistory` (`examples/etcd/dist/client/watch.go`) runs perclient's `History` at `2w` clients of `nops`
calls each, over txnwork's model family `txnFam`: clients `id < w` the writers (a Put of txnwork's key and
value spaces, `remote.Do` at the writer machine `nodes[id]`), clients `w ≤ id < 2w` the readers (a get of a
key of the key space through the cache, `cacheGet`).

* `CacheIn w id i`: the pure part of what the generator (`cacheGen w`) returns for client `id`
  (`cacheInOk`, `CacheStore.lean`): a boxed `Input` holding (in its scalar fields) an input `Gen` may
  return, a Put with no flags for a writer (`cacheG`), a one-key range for a reader (`cacheRangeM`).
* The per-call resource `cacheP` (perclient's `P`): a call slot `(c, j)` of the workload (`slotTok`, the
  pending-writes invariant's, and the readers' pool's ticket `rdTicket`, `CacheRdPool.lean`), and for a
  writer a call's worth of its machine's budget (`readTries` units). `cacheCalls` hands out `nops` of them
  per client from the share's slots and budgets (`cacheCalls_intro`).
* The per-call result `cacheQ` (perclient's `Q`): the slot used by the call's model input (`slotUsed`), whose
  scalar fields the boxed input holds, the pool's receipt for it (`rdDone`), and the call's fact
  `cacheOkFact`: a writer's successful Put's revision is the put of its key and value (`okFactKM`,
  `cachePuts`'s `Ok`; from `PendH`'s `putFact`, `okFact_put`).
* The count (`opsSlots`, `slotsUsed_nodup`, `slotsUsed_mem`, `slots_perm`): the history's `2w · nops`
  calls used distinct slots of the `2w · nops` slots, so every slot, so every attempted input is one of the
  history's (`attempted_ops`), and the pool's receipts are those of every slot.
* `kmSrc_of_pendH_upd`: `kmSrc_of_pendH` with its premise under an update (the count opens the slots'
  invariant).
* `lintestN_EappH`, `lintestN_cacheClock`: lintest's namespace is outside the workload's masks.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CacheRdPool
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CachePendSrc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CacheShareH
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Defs
public import Batteries.Data.List.Perm
public import Proof.go_etcd_io.etcd.cache.v3.InvCache
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WritesKM

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.anishathalye.porcupine
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open EtcdGrove.etcd_txnlin
open go_etcd_io.etcd.server.v3.etcdserver


/-! ## Pure facts -/

section pure
variable [GooseExts]

/-- A right element of a pointwise relation has a left one. -/
theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ b ∈ l2, ∃ a ∈ l1, R a b
  | _, _, .nil, _, hb => by simp at hb
  | a :: _, _ :: _, .cons hab hrest, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, hab⟩
    · obtain ⟨a', ha', h'⟩ := forall₂_mem_right hrest b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩
/-- **The call slots, client by client.** -/
theorem cacheSlots_succ (n m : Nat) :
    cacheSlots (n + 1) m = cacheSlots n m ++ (List.range m).map (fun j => (n, j)) := by
  unfold cacheSlots
  rw [Nat.succ_mul, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj : j < m := List.mem_range.1 hj
  have hm : 0 < m := by omega
  simp only [Function.comp_apply, Prod.mk.injEq]
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- Distinct elements of `L`, as many as `L`'s (distinct) elements, are all of them. -/
theorem slots_perm {α : Type} [DecidableEq α] {ks L : List α} (hk : ks.Nodup)
    (hsub : ∀ k ∈ ks, k ∈ L) (hlen : ks.length = L.length) : ks.Perm L :=
  (List.subperm_of_subset hk hsub).perm_of_length_le (by omega)

/-- **The cache workload's prefix** (`cachePrefix`, txnwork's `KeyPrefix`: `listFrom`, `"k"`). -/
abbrev cachePfx : GoString := go!"k"

/-- **txnwork's keys are under the cache workload's prefix**, and in the prefix's range. -/
theorem lf_keys : ∀ k ∈ wksL, cachePfx <+: k ∧
    keyPredForRange cachePfx (prefixRangeEnd cachePfx) k = true := by
  decide +kernel

/-- A writer's model input is a workload key's Put. -/
theorem cacheG_key {m : InM} (hg : GenIn m) (hm : cacheG m) : m.key ∈ wksL :=
  (hg.1.2.2.2.1 hm.1).1

/-- A reader's model input is a workload key's range. -/
theorem cacheRange_key {k : GoString} (hg : GenIn (cacheRangeM k)) : k ∈ wksL :=
  (hg.1.2.2.1 rfl).1

end pure

/-! ## The inputs -/

section inputs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- **The cache workload's input of client `id`, of `w` writers, pure** (see the file header): `cacheInOk`'s
facts, with the scalar fields `inOwn` says the boxed `Input` holds. -/
def CacheIn (w : Nat) (id : w64) (i : GoInterface) : Prop :=
  ∃ (x : Input) (m : InM), i = boxIn x ∧ GenIn m ∧
    (if sint.Z id < (w : Int) then cacheG m else ∃ k, m = cacheRangeM k) ∧
    x.Kind' = m.kind ∧ x.Key' = m.key ∧ x.Val' = m.val

/-- `cacheInOk`'s pure part. -/
theorem cacheInOk_pure (w : Nat) (id : w64) (i : GoInterface) :
    cacheInOk (GF := GF) w id i ⊢ ⌜CacheIn w id i⌝ := by
  unfold cacheInOk inOwn
  iintro ⟨%x, %m, %h, ⟨%hf, -⟩⟩
  ipureintro
  exact ⟨x, m, h.1, h.2.1, h.2.2, hf.1, hf.2.1, hf.2.2.1⟩

/-- The generator's facts, pure. -/
theorem bigSepL_inOk (w : Nat) : ∀ hs : List Operation,
    ([∗list] o ∈ hs, □ cacheInOk (GF := GF) w o.ClientId' o.Input') ⊢
      ⌜∀ o ∈ hs, CacheIn w o.ClientId' o.Input'⌝
  | [] => by
    iintro -
    ipureintro
    intro o ho
    simp at ho
  | o :: hs => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨#Ho, H⟩
    icases cacheInOk_pure w _ _ $$ Ho with %Ho
    icases bigSepL_inOk w hs $$ H with %Hs
    ipureintro
    intro o' ho'
    rcases List.mem_cons.1 ho' with rfl | h
    · exact Ho
    · exact Hs o' h

end inputs

/-! ## The calls' resources -/

section calls
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- **A call's resource** for client `c` (see the file header). -/
def cacheP (γ : PendHNames) (γp : RdNames) (ns : List GoString) (m : Nat) (c : Nat) : IProp GF :=
  iprop(∃ j, ⌜j < m⌝ ∗ slotTok γ c j ∗ rdTicket γp (c, j) ∗
    (if c < ns.length then budUnits (Gg := hG.goose_globalGS) (ns.getD c default) readTries
      else iprop(True)))

/-- **A call's fact** for client `id`, input `i` and output `o`, of `w` writers (see the file header): a
writer's successful Put's (`cachePuts`'s `Ok`). -/
def cacheOkFact (γkm : client.KMNames) (w : Nat) (id : w64) (i o : GoInterface) : IProp GF :=
  iprop(∀ (x : Input) (y : Output), ⌜sint.Z id < (w : Int) ∧ i = boxIn x ∧ o = boxOut y ∧ y.Err' = false⌝ -∗
    etcdstart.okFactKM γkm { Rev' := y.Rev', Key' := x.Key', Val' := x.Val' })

/-- **A call's result** for client `id`, input `i` and output `o` (see the file header). -/
def cacheQ (γkm : client.KMNames) (γ : PendHNames) (γp : RdNames) (w : Nat) (id : w64) (i o : GoInterface) :
    IProp GF :=
  iprop(∃ (j : Nat) (x : Input) (m : InM), ⌜i = boxIn x ∧ x.Kind' = m.kind ∧ x.Key' = m.key ∧ x.Val' = m.val⌝ ∗
    slotUsed γ (sint.nat id) j m ∗ rdDone γp (sint.nat id, j) ∗ □ cacheOkFact γkm w id i o)

/-- Client `c`'s budget for `n` calls (`readTries` units each, a writer's; nothing for a reader). -/
def cacheBud (ns : List GoString) (c n : Nat) : IProp GF :=
  if c < ns.length then budUnits (Gg := hG.goose_globalGS) (ns.getD c default) (n * readTries)
  else iprop(True)

/-- **`nops` calls of client `c`** from its slots `l` and its budget. -/
theorem cacheCalls_intro (γ : PendHNames) (γp : RdNames) (ns : List GoString) (m c : Nat) :
    ∀ l : List Nat, (∀ j ∈ l, j < m) →
      ([∗list] j ∈ l, slotTok γ c j ∗ rdTicket γp (c, j)) ∗ cacheBud (GF := GF) ns c l.length ⊢
      perclient.calls (cacheP γ γp ns m c) l.length
  | [], _ => by
    iintro -
    simp only [List.length_nil, perclient.calls]
    itrivial
  | j :: l, hl => by
    iintro ⟨Hs, Hb⟩
    simp only [List.length_cons]
    rw [perclient.calls_succ]
    icases BigSepL.bigSepL_cons.1 $$ Hs with ⟨⟨Ht, Hk⟩, Hs⟩
    ihave ⟨Hb1, Hb⟩ : (if c < ns.length then budUnits (Gg := hG.goose_globalGS) (ns.getD c default) readTries
        else (iprop(True) : IProp GF)) ∗ cacheBud (GF := GF) ns c l.length $$ [Hb]
    · unfold cacheBud
      by_cases hc : c < ns.length
      · simp only [hc, ↓reduceIte]
        rw [Nat.succ_mul]
        ihave ⟨Hn, Hm⟩ := budUnits_split (Gg := hG.goose_globalGS) _ readTries (l.length * readTries) $$ Hb
        iframe Hn Hm
      · simp only [hc, ↓reduceIte]
        isplitl [] <;> itrivial
    isplitl [Ht Hk Hb1]
    · iunfold cacheP
      iexists j
      iframe Ht Hk Hb1
      ipureintro; exact hl j List.mem_cons_self
    · iapply cacheCalls_intro γ γp ns m c l (fun j' hj' => hl j' (List.mem_cons_of_mem _ hj'))
      iframe Hs Hb

/-- A big separating conjunction over the call slots, client by client. -/
theorem bigSepL_cacheSlots (Φ : Nat × Nat → IProp GF) (m : Nat) : ∀ n,
    ([∗list] k ∈ cacheSlots n m, Φ k) ⊣⊢ [∗list] c ∈ List.range n, [∗list] j ∈ List.range m, Φ (c, j)
  | 0 => by simp [cacheSlots]
  | n + 1 => by
    rw [cacheSlots_succ, List.range_succ]
    refine BigSepL.bigSepL_append.trans ?_
    refine BiEntails.trans ?_ BigSepL.bigSepL_append.symm
    refine sep_congr (bigSepL_cacheSlots Φ m n) ?_
    rw [BigSepL.bigSepL_map]
    exact (BigSepL.bigSepL_singleton (Φ := fun (_ : Nat) (c : Nat) =>
      ([∗list] j ∈ List.range m, Φ (c, j) : IProp GF))).symm

/-- The writers' budgets, at every client (`True` at a reader's). -/
theorem budsFor (ns : List GoString) (k : Nat) :
    ([∗list] a ∈ ns, budUnits (Gg := hG.goose_globalGS) a k) ⊢
      [∗list] c ∈ List.range (2 * ns.length),
        if c < ns.length then budUnits (Gg := hG.goose_globalGS) (ns.getD c default) k
        else (iprop(True) : IProp GF) := by
  have hL : (List.range ns.length).map (fun c => ns.getD c default) = ns := by
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  conv => lhs; rw [← hL]
  rw [BigSepL.bigSepL_map]
  rw [show 2 * ns.length = ns.length + ns.length by omega, List.range_add]
  refine sep_emp.2.trans ((sep_mono ?_ ?_).trans BigSepL.bigSepL_append.2)
  · refine BigSepL.bigSepL_mono (fun {i c} hc => ?_)
    have hlt : c < ns.length := List.mem_range.1 (List.mem_of_getElem? hc)
    simp only [hlt, ↓reduceIte]
    exact .rfl
  · refine BigSepL.bigSepL_emp.2.trans (BigSepL.bigSepL_mono (fun {i c} hc => ?_))
    have hge : ¬ c < ns.length := by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hc)
      omega
    simp only [hge, ↓reduceIte]
    exact true_intro

/-- **Every client's `nops` calls** from the share's slots, the pool's tickets and the writers' budgets. -/
theorem cacheCalls (γ : PendHNames) (γp : RdNames) (ns : List GoString) (m : Nat) :
    ([∗list] k ∈ cacheSlots (2 * ns.length) m, slotTok γ k.1 k.2 ∗ rdTicket γp k) ∗
      ([∗list] a ∈ ns, budUnits (Gg := hG.goose_globalGS) a (m * readTries)) ⊢
      [∗list] c ∈ List.range (2 * ns.length), perclient.calls (cacheP γ γp ns m c) m := by
  iintro ⟨Hs, Hb⟩
  ihave Hb := budsFor ns (m * readTries) $$ Hb
  ihave Hs := (bigSepL_cacheSlots (fun k => iprop(slotTok γ k.1 k.2 ∗ rdTicket γp k)) m
    (2 * ns.length)).1 $$ Hs
  ihave H := BigSepL.bigSepL_sep_eqv_symm.1 $$ [Hs Hb]
  · iframe Hs Hb
  iapply BigSepL.bigSepL_mono _ $$ H
  intro i c _
  iintro ⟨Hs, Hb⟩
  have hl := cacheCalls_intro (GF := GF) γ γp ns m c (List.range m) (fun j hj => List.mem_range.1 hj)
  rw [List.length_range] at hl
  iapply hl
  iframe Hs
  unfold cacheBud
  iexact Hb

end calls

/-! ## The count -/

section count
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- A slot's model input and the boxed `Input` of the call that used it (its scalar fields). -/
def SlotOp (o : Operation) (p : (Nat × Nat) × InM) : Prop :=
  p.1.1 = sint.nat o.ClientId' ∧
    ∃ x : Input, o.Input' = boxIn x ∧ x.Kind' = p.2.kind ∧ x.Key' = p.2.key ∧ x.Val' = p.2.val

/-- The calls' results, as a list of their slots and model inputs, and their facts. -/
theorem opsSlots (γkm : client.KMNames) (γ : PendHNames) (γp : RdNames) (w : Nat) : ∀ hs : List Operation,
    ([∗list] o ∈ hs, cacheQ (GF := GF) γkm γ γp w o.ClientId' o.Input' o.Output') ⊢
      ∃ ks : List ((Nat × Nat) × InM), ⌜List.Forall₂ SlotOp hs ks⌝ ∗
        ([∗list] p ∈ ks, slotUsed γ p.1.1 p.1.2 p.2 ∗ rdDone γp p.1) ∗
        □ [∗list] o ∈ hs, cacheOkFact γkm w o.ClientId' o.Input' o.Output'
  | [] => by
    iintro -
    iexists []
    isplitr
    · ipureintro; exact List.Forall₂.nil
    isplitr
    · iapply BigSepL.bigSepL_nil.2; iempintro
    · imodintro; iapply BigSepL.bigSepL_nil.2; iempintro
  | o :: hs => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Ho, H⟩
    iunfold cacheQ at Ho
    icases Ho with ⟨%j, %x, %m, %Hx, Hu, Hd, #Hf⟩
    icases opsSlots γkm γ γp w hs $$ H with ⟨%ks, %Hks, H, #Hfs⟩
    iexists ((sint.nat o.ClientId', j), m) :: ks
    isplitr
    · ipureintro; exact List.Forall₂.cons ⟨rfl, x, Hx⟩ Hks
    isplitl [Hu Hd H]
    · iapply BigSepL.bigSepL_cons.2
      iframe Hu Hd H
    · imodintro
      iapply BigSepL.bigSepL_cons.2
      iframe Hf Hfs

/-- **The used slots are distinct**, and their attempts persistent. -/
theorem slotsUsed_nodup (γ : PendHNames) : ∀ ks : List ((Nat × Nat) × InM),
    ([∗list] p ∈ ks, slotUsed (GF := GF) γ p.1.1 p.1.2 p.2) ⊢
      ⌜(ks.map Prod.fst).Nodup⌝ ∗ □ [∗list] p ∈ ks, attemptedAt γ p.1.1 p.1.2 p.2
  | [] => by
    iintro -
    isplitr
    · ipureintro; exact List.nodup_nil
    · imodintro; iapply BigSepL.bigSepL_nil.2; iempintro
  | p :: ks => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hp, H⟩
    by_cases hm : p.1 ∈ ks.map Prod.fst
    · obtain ⟨q, hq, hqp⟩ := List.mem_map.1 hm
      ihave Hq := BigSepL.bigSepL_mem (Φ := fun p => slotUsed (GF := GF) γ p.1.1 p.1.2 p.2) hq $$ H
      rw [hqp]
      iexfalso
      iapply slotUsed_excl γ p.1.1 p.1.2 p.2 q.2 $$ Hp Hq
    · ihave #Ha : attemptedAt γ p.1.1 p.1.2 p.2 $$ [Hp]
      · iunfold slotUsed at Hp
        icases Hp with ⟨-, Ha⟩
        iexact Ha
      icases slotsUsed_nodup γ ks $$ H with ⟨%Hnd, #Has⟩
      isplitr
      · ipureintro
        simp only [List.map_cons]
        exact List.nodup_cons.2 ⟨hm, Hnd⟩
      · imodintro
        iapply BigSepL.bigSepL_cons.2
        iframe Ha Has

/-- **The used slots are slots of the workload.** -/
theorem slotsUsed_mem (γ : PendHNames) (L : List (Nat × Nat)) (E : CoPset) (hE : ↑slotsN ⊆ E) :
    ∀ ks : List ((Nat × Nat) × InM),
    ⊢ slotsCtx (GF := GF) γ L -∗ (□ [∗list] p ∈ ks, attemptedAt γ p.1.1 p.1.2 p.2) ={E}=∗
      ⌜∀ p ∈ ks, p.1 ∈ L⌝
  | [] => by
    iintro #_ #_
    imodintro
    ipureintro
    intro p hp
    simp at hp
  | p :: ks => by
    iintro #Hs #H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨#Hp, #H⟩
    imod attemptedAt_mem γ L p.1.1 p.1.2 p.2 E hE $$ Hs Hp with %h1
    imod slotsUsed_mem γ L E hE ks $$ Hs H with %h2
    imodintro
    ipureintro
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h1
    · exact h2 q hq

/-- **Every attempt is a call's**, once the calls used every slot. -/
theorem attempted_ops (γ : PendHNames) (L : List (Nat × Nat)) (hs : List Operation)
    (ks : List ((Nat × Nat) × InM)) (hF : List.Forall₂ SlotOp hs ks)
    (hperm : (ks.map Prod.fst).Perm L) :
    ⊢ slotsCtx (GF := GF) γ L -∗ (□ [∗list] p ∈ ks, attemptedAt γ p.1.1 p.1.2 p.2) -∗
      □ ∀ (c j : Nat) (m : InM), attemptedAt γ c j m ={⊤}=∗
        ⌜∃ o ∈ hs, sint.nat o.ClientId' = c ∧ ∃ x : Input, o.Input' = boxIn x ∧ x.Kind' = m.kind ∧
          x.Key' = m.key ∧ x.Val' = m.val⌝ := by
  iintro #Hs #Ht
  imodintro
  iintro %c %j %m #Hx
  imod attemptedAt_mem γ L c j m ⊤ (fun _ _ => CoPset.mem_full) $$ Hs Hx with %hL
  obtain ⟨p, hp, hpe⟩ := List.mem_map.1 (hperm.mem_iff.2 hL)
  ihave #Hp := BigSepL.bigSepL_mem (Φ := fun p => attemptedAt (GF := GF) γ p.1.1 p.1.2 p.2) hp $$ Ht
  rw [hpe]
  ihave %Hxy := attemptedAt_agree γ c j m p.2 $$ Hx Hp
  imodintro
  ipureintro
  subst Hxy
  obtain ⟨o, ho, h1, h2⟩ := forall₂_mem_right hF p hp
  exact ⟨o, ho, by rw [← h1, hpe], h2⟩

/-- The receipts of the used slots, as receipts of every slot. -/
theorem rdDone_perm (γp : RdNames) (L : List (Nat × Nat)) (ks : List ((Nat × Nat) × InM))
    (hperm : (ks.map Prod.fst).Perm L) :
    ([∗list] p ∈ ks, rdDone (GF := GF) γp p.1) ⊢ [∗list] k ∈ L, rdDone γp k := by
  rw [← BigSepL.bigSepL_map (Φ := fun _ k => rdDone (GF := GF) γp k) Prod.fst]
  exact (BigSepL.bigSepL_perm hperm).1

end count

/-! ## The cache's sources, from an update -/

section src
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem planList_upd (γ : PendHNames) (P : List (GoString × GoString)) :
    ∀ cs : List mvcc.Change,
    ⊢ (□ ∀ k v, attemptedPut (GF := GF) γ k v ={⊤}=∗ ⌜(k, v) ∈ P⌝) -∗
      (□ [∗list] c ∈ cs, ∃ k v, ⌜c = mvcc.Change.put k v (W64 0)⌝ ∗ attemptedPut γ k v) ={⊤}=∗
      ⌜∀ c ∈ cs, ∃ k v, c = mvcc.Change.put k v (W64 0) ∧ (k, v) ∈ P⌝
  | [] => by
    iintro #_ #_
    imodintro
    ipureintro
    intro c hc
    simp at hc
  | c :: cs => by
    iintro #HP #H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨#Hc, #H⟩
    icases Hc with ⟨%k, %v, %Hkv, #Ha⟩
    imod HP $$ %k %v Ha with %Hm
    imod planList_upd γ P cs $$ HP H with %Hcs
    imodintro
    ipureintro
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | h
    · exact ⟨k, v, Hkv, Hm⟩
    · exact Hcs c' h

theorem planOk_upd (γ : PendHNames) (P : List (GoString × GoString)) :
    ∀ l : List (List mvcc.Change),
    ⊢ (□ ∀ k v, attemptedPut (GF := GF) γ k v ={⊤}=∗ ⌜(k, v) ∈ P⌝) -∗
      (□ [∗list] cs ∈ l, [∗list] c ∈ cs, ∃ k v, ⌜c = mvcc.Change.put k v (W64 0)⌝ ∗
        attemptedPut γ k v) ={⊤}=∗
      ⌜∀ cs ∈ l, ∀ c ∈ cs, ∃ k v, c = mvcc.Change.put k v (W64 0) ∧ (k, v) ∈ P⌝
  | [] => by
    iintro #_ #_
    imodintro
    ipureintro
    intro c hc
    simp at hc
  | cs :: l => by
    iintro #HP #H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨#Hc, #H⟩
    imod planList_upd γ P cs $$ HP Hc with %H1
    imod planOk_upd γ P l $$ HP H with %H2
    imodintro
    ipureintro
    intro cs' hcs'
    rcases List.mem_cons.1 hcs' with rfl | h
    · exact H1
    · exact H2 cs' h

/-- **`kmSrc_of_pendH`, its premise under an update** (see the file header). -/
theorem kmSrc_of_pendH_upd (γkm : client.KMNames) (γ : PendHNames) (P : List (GoString × GoString)) :
    pendCtxH (GF := GF) γkm γ ∗ (□ ∀ k v, attemptedPut γ k v ={⊤}=∗ ⌜(k, v) ∈ P⌝) ⊢ kmSrc γkm P := by
  iintro ⟨#Hinv, #HP⟩
  iunfold kmSrc
  isplitr
  · iapply kmReadSrc_of_pendH γkm γ; iexact Hinv
  imodintro
  iintro %L #HL
  iunfold client.kmLog at HL
  icases HL with ⟨%l, #Hlb, %Hl⟩
  imod pendH_log_plan γkm γ l ⊤ (fun _ _ => CoPset.mem_full) $$ Hinv Hlb with #Hp
  iunfold planOk at Hp
  icases Hp with ⟨%Hs, #Hp⟩
  imod planOk_upd γ P l $$ HP Hp with %Hpp
  imodintro
  ipureintro
  by_cases hne : l = []
  · subst hne
    refine ⟨[[]], etcd_watch.wkW_start P, Hl.1.trans ?_⟩
    exact ⟨[[]], rfl⟩
  · exact ⟨l, wkW_of_plan P l Hs Hpp hne, Hl.1⟩

end src

/-! ## The calls' facts -/

section facts
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- **A writer's Put's fact** from `PendH`'s `putFact` of its model input `m` answered `o`, the boxed `Input`
holding `m` and the returned value holding `o`. -/
theorem okFact_put (γkm : client.KMNames) (w : Nat) (id : w64) (x : Input) (m : InM) (hm : cacheG m)
    (v : GoInterface) (o : OutM) :
    inOwn (GF := GF) x m ∗ (∃ y : Output, ⌜v = boxOut y⌝ ∗ outOwn y o) ∗ putFact γkm m o ⊢
      cacheOkFact γkm w id (boxIn x) v := by
  iintro ⟨Hx, ⟨%y, %hv, Hy⟩, #Hf⟩
  iunfold inOwn at Hx
  icases Hx with ⟨%hx, -⟩
  iunfold outOwn at Hy
  icases Hy with ⟨%hy, -⟩
  iunfold cacheOkFact
  iintro %x' %y' %h
  obtain ⟨-, h1, h2, h3⟩ := h
  have e1 := boxIn_inj (GF := GF) x x' h1
  have e2 := boxOut_inj (GF := GF) y y' (hv.symm.trans h2)
  subst e1 e2
  have he : o.err = false := by rw [← hy.1]; exact h3
  unfold putFact
  rw [if_pos ⟨hm.1, he⟩]
  rw [hx.2.1, hx.2.2.1, hy.2.2.1]
  unfold etcd_partition.okFactK etcdstart.okFactKM etcd_partition.revAtK etcdstart.kmRevAt
  iexact Hf

/-- **lintest's update** (perclient's `decApplySpecId` at `txnFam`, `libState` `pendLibH γ`) is the
pending-writes invariant's `linAUH` (the same model, `txnFamG`'s). -/
theorem linAUH_of_au (γ : PendHNames) (Q : DH → IProp GF) :
    iprop(|={⊤ \ EappH, ∅}=> ∃ s, pendLibH γ s ∗ ∀ s' d,
      (pendLibH γ s' ∗ ⌜(txnFam (GF := GF)).M.step s d = some s'⌝) -∗ |={∅, ⊤ \ EappH}=> Q d) ⊢
      linAUH γ Q := .rfl

/-- The store's received output, unfolded. -/
theorem cacheR_ovRcv (γkm : client.KMNames) (v : GoInterface) (o : VOut) :
    (kvR (GF := GF) cacheG (kvSysT γkm.kv (cacheT γkm.ch)) kvEop).ovRcv v o = iprop(∃ y : Output, ⌜v = boxOut y⌝ ∗ outOwn y o.1) := rfl

/-- The store's unknown output, unfolded. -/
theorem cacheR_unkRcv (γkm : client.KMNames) (x : VIn cacheG) (v : GoInterface) :
    (kvR (GF := GF) cacheG (kvSysT γkm.kv (cacheT γkm.ch)) kvEop).unkRcv x v = iprop(∃ y : Output, ⌜v = boxOut y⌝ ∗ outOwn y errM) := rfl

/-- A reader's call has no fact. -/
theorem okFact_reader (γkm : client.KMNames) (w : Nat) (id : w64) (i o : GoInterface)
    (h : ¬ sint.Z id < (w : Int)) : ⊢ cacheOkFact (GF := GF) γkm w id i o := by
  iunfold cacheOkFact
  iintro %x %y %hc
  exact absurd hc.1 h

/-- The history's operations' inputs and outputs are boxed. -/
theorem opsIoOk_box (L : List (OpV × (InM × OutM))) : ∀ hs : List Operation,
    opsIoOk (linkvtxnS (GF := GF) L) hs ⊢
      ⌜∀ o ∈ hs, ∃ (x : Input) (y : Output), o.Input' = boxIn x ∧ o.Output' = boxOut y⌝
  | [] => by
    iintro -
    ipureintro
    intro o ho
    simp at ho
  | o :: hs => by
    have ih := opsIoOk_box L hs
    unfold opsIoOk at ih ⊢
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Ho, H⟩
    ihave %Hs := ih $$ H
    unfold linkvtxnS
    simp only
    icases Ho with ⟨%x, %y, %xm, %ym, %Hxy, -⟩
    ipureintro
    intro o' ho'
    rcases List.mem_cons.1 ho' with rfl | h
    · exact ⟨x, y, Hxy.1, Hxy.2.1⟩
    · exact Hs o' h

/-- **The successful writers' Puts' facts** (`cachePuts`'s `Ok`), from the calls' facts. -/
theorem okFacts (γkm : client.KMNames) (w : Nat) (W : w64) (hW : sint.Z W = (w : Int)) :
    ∀ hs : List Operation,
    (□ [∗list] o ∈ hs, cacheOkFact (GF := GF) γkm w o.ClientId' o.Input' o.Output') ⊢
      □ [∗list] o ∈ hs, ∀ (x : Input) (y : Output), ⌜sint.Z o.ClientId' < sint.Z W ∧
        o.Input' = boxIn x ∧ o.Output' = boxOut y ∧ y.Err' = false⌝ -∗
        etcdstart.okFactKM γkm { Rev' := y.Rev', Key' := x.Key', Val' := x.Val' }
  | [] => by
    iintro -
    imodintro
    iapply BigSepL.bigSepL_nil.2; iempintro
  | o :: hs => by
    iintro #H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨#Ho, #H⟩
    ihave #Hs := okFacts γkm w W hW hs $$ H
    imodintro
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iintro %x %y %Hc
      iunfold cacheOkFact at Ho
      iapply Ho
      ipureintro
      exact ⟨by rw [← hW]; exact Hc.1, Hc.2⟩
    · iexact Hs

include sem package_sem hG in
/-- **The tried Puts' keys are txnwork's** (a writer's input is a Put `Gen` may return). -/
theorem tried_keys (w : Nat) (W : w64) (hW : sint.Z W = (w : Int)) (hs : List Operation)
    (tried : List etcdstart.wkv) (hin : ∀ o ∈ hs, CacheIn w o.ClientId' o.Input')
    (hT : ∀ p ∈ tried, ∃ o ∈ hs, sint.Z o.ClientId' < sint.Z W ∧ ∃ x : Input, o.Input' = boxIn x ∧
      p.Key' = x.Key' ∧ p.Val' = x.Val') :
    ∀ p ∈ tried, p.Key' ∈ wksL := by
  intro p hp
  obtain ⟨o, ho, hw, x, hx, hk, -⟩ := hT p hp
  obtain ⟨x0, m, hx0, hg, hc, -, hkey, -⟩ := hin o ho
  rw [ite_cond_eq_true _ _ (eq_true (by rw [← hW]; exact hw))] at hc
  rw [hx] at hx0
  have e := boxIn_inj (GF := GF) x x0 hx0
  subst e
  rw [hk, hkey]
  exact cacheG_key hg hc

include sem package_sem hG in
/-- **An attempted Put is a tried one** (its call's: a reader's input is a range, not a Put). -/
theorem attempted_tried (w : Nat) (W : w64) (hW : sint.Z W = (w : Int)) (hs : List Operation)
    (tried : List etcdstart.wkv) (hin : ∀ o ∈ hs, CacheIn w o.ClientId' o.Input')
    (hT : ∀ o ∈ hs, sint.Z o.ClientId' < sint.Z W → ∀ x : Input, o.Input' = boxIn x →
      (x.Key', x.Val') ∈ tried.map etcdstart.pairOf)
    (m : InM) (hm : cacheG m) (o : Operation) (ho : o ∈ hs) (x : Input) (hi : o.Input' = boxIn x)
    (hk : x.Kind' = m.kind) (hkey : x.Key' = m.key) (hv : x.Val' = m.val) :
    (m.key, m.val) ∈ tried.map etcdstart.pairOf := by
  by_cases hw : sint.Z o.ClientId' < sint.Z W
  · have := hT o ho hw x hi
    rw [hkey, hv] at this
    exact this
  · obtain ⟨x0, m0, hx0, -, hc, hk0, -, -⟩ := hin o ho
    rw [ite_cond_eq_false _ _ (eq_false (by rw [← hW]; exact hw))] at hc
    obtain ⟨k, rfl⟩ := hc
    rw [hi] at hx0
    have e := boxIn_inj (GF := GF) x x0 hx0
    subst e
    have h1 : m.kind = W64 1 := hm.1
    have h0 : (cacheRangeM k).kind = W64 0 := rfl
    rw [← hk, hk0, h0] at h1
    exact absurd h1 (by decide)

end facts

/-! ## Masks -/

section masks
variable [GooseExts]

/-- The readers' pool's namespace is outside lintest's. -/
theorem lintestN_EappH : (↑lintest.lintestN : CoPset) ⊆ ⊤ \ EappH := by
  intro p hp
  change p ∈ (↑(nroot.@"lintest") : CoPset) at hp
  simp only [EappH, kvEop, CoPset.in_diff, CoPset.in_union, not_or]
  refine ⟨CoPset.mem_full, ⟨?_, ?_⟩, ?_⟩
  · intro h
    exact ndot_ne_disjoint nroot (show "lintest" ≠ "raft_commit" by decide) p ⟨hp, h⟩
  · intro h
    exact ndot_ne_disjoint nroot (show "lintest" ≠ "server_kv" by decide) p ⟨hp, h⟩
  · intro h
    exact ndot_ne_disjoint nroot (show "lintest" ≠ "cachePend" by decide) p ⟨hp, h⟩

/-- The cache workload's clock's namespace. -/
def cacheClockN : Namespace := nroot.@"cacheClock"

theorem lintestN_cacheClock : (↑lintest.lintestN : CoPset) ⊆ ⊤ \ ↑cacheClockN :=
  mask_ndot_ne' nroot "lintest" "cacheClock" (by decide)

end masks

end etcd_dist_client
end EtcdGrove
end Perennial