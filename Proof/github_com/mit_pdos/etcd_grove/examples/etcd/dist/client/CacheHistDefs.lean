/- Lean-first (no Rocq counterpart).

# The cache workload's history: its vocabulary (cachelin step 5, `cacheHistory`, `RunCache`)

`cacheHistory` (`examples/etcd/dist/client/watch.go`) runs perclient's `History` at `2w` clients of `nops`
calls each: clients `id < w` the writers (a Put of txnwork's key space, `remote.Do` at the writer machine
`nodes[id]`), clients `w ≤ id < 2w` the readers (a get of a key of it through the cache, `cacheGet`).

* `CacheIn w id i`: what the generator (`cacheGen w`) returns for client `id`: a boxed txnwork input that
  `Gen` may return (`GenIn`), a Put for a writer, a get for a reader. `cacheInOk` is it as lintest's `inOk`.
* The per-call resource `cacheP` (perclient's `P`): a call slot `(c, j)` of the workload (`slotTok`, the
  pending-writes invariant's, and the readers' pool's ticket `rdTicket`, `CacheRdPool.lean`), and for a
  writer a call's worth of its machine's budget (`readTries` units). `cacheCalls` hands out `nops` of them
  per client from the share's slots and budgets (`cacheCalls_intro`).
* The per-call result `cacheQ` (perclient's `Q`): the slot used by the call's input (`slotUsed`) and the
  pool's receipt for it (`rdDone`).
* The count (`opsSlots`, `slotsUsed_nodup`, `slotsUsed_mem`, `slots_perm`): the history's `2w · nops` calls
  used distinct slots of the `2w · nops` slots, so every slot, so every attempted input is one of the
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

/-- A Put input's fields. -/
theorem decIn_put {x : Input} {k v : GoString} (h : decIn x = some (.put k v)) :
    x.Key' = k ∧ x.Val' = v := by
  unfold decIn at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  split at h
  · cases h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    cases h
  · cases h

/-- A get's key. -/
theorem decIn_get {x : Input} {k : GoString} (h : decIn x = some (.get k)) : x.Key' = k := by
  unfold decIn at h
  split at h
  · cases h; rfl
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    cases h
  · cases h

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

/-- **txnwork's keys are under its prefix** (`listFrom`, the cache workload's prefix since it reads txnwork's key
space), and in the prefix's range. Stated over `wks`: a larger key space reproves only this. -/
theorem lf_keys : ∀ k ∈ wks, listFrom <+: k ∧
    keyPredForRange listFrom (prefixRangeEnd listFrom) k = true := by
  intro k hk
  simp only [wks, List.mem_cons, List.not_mem_nil, _root_.or_false] at hk
  rcases hk with rfl | rfl | rfl <;> decide

end pure

/-! ## The inputs -/

section inputs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The cache workload's input of client `id`, of `w` writers** (see the file header). -/
def CacheIn (w : Nat) (id : w64) (i : GoInterface) : Prop :=
  if sint.Z id < (w : Int) then ∃ x : Input, i = boxIn x ∧ GenIn x ∧ isPut x
  else ∃ (x : Input) (k : GoString), i = boxIn x ∧ GenIn x ∧ decIn x = some (.get k)

/-- `CacheIn` as lintest's `inOk`. -/
def cacheInOk (w : Nat) (id : w64) (i : GoInterface) : IProp GF := iprop(⌜CacheIn w id i⌝)

end inputs

/-! ## The calls' resources -/

section calls
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- **A call's resource** for client `c` (see the file header). -/
def cacheP (γ : PendHNames) (γp : RdNames) (ns : List GoString) (m : Nat) (c : Nat) : IProp GF :=
  iprop(∃ j, ⌜j < m⌝ ∗ slotTok γ c j ∗ rdTicket γp (c, j) ∗
    (if c < ns.length then budUnits (Gg := hG.goose_globalGS) (ns.getD c default) readTries
      else iprop(True)))

/-- **A call's result** for client `id` and input `i` (see the file header). -/
def cacheQ (γ : PendHNames) (γp : RdNames) (id : w64) (i : GoInterface) : IProp GF :=
  iprop(∃ (j : Nat) (x : Input), ⌜i = boxIn x⌝ ∗ slotUsed γ (sint.nat id) j x ∗
    rdDone γp (sint.nat id, j))

theorem bigSepL_true {α : Type} : ∀ l : List α, ⊢ ([∗list] _x ∈ l, (iprop(True) : IProp GF))
  | [] => BigSepL.bigSepL_nil.2
  | _ :: l => by
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · itrivial
    · iapply bigSepL_true l

/-- `n * m` units are `n` calls' worth of `m` (remote's `budUnits_calls`, at a list). -/
theorem budUnits_rep (a : GoString) (r : Nat) : ∀ n,
    budUnits (Gg := hG.goose_globalGS) a (n * r) ⊢
      [∗list] _x ∈ List.replicate n (), budUnits (Gg := hG.goose_globalGS) a r
  | 0 => by
    iintro -
    simp only [List.replicate]
    iapply BigSepL.bigSepL_nil.2; iempintro
  | n + 1 => by
    rw [Nat.succ_mul]
    iintro H
    ihave ⟨Hn, Hm⟩ := budUnits_split (Gg := hG.goose_globalGS) a r (n * r) $$ H
    simp only [List.replicate]
    iapply BigSepL.bigSepL_cons.2
    iframe Hm
    iapply budUnits_rep a r n $$ Hn

/-- **`nops` calls of client `c`** from its slots `l` and its budget. -/
theorem cacheCalls_intro (γ : PendHNames) (γp : RdNames) (ns : List GoString) (m c : Nat) :
    ∀ l : List Nat, (∀ j ∈ l, j < m) →
      ([∗list] j ∈ l, slotTok γ c j ∗ rdTicket γp (c, j)) ∗
        ([∗list] _x ∈ List.replicate l.length (),
          if c < ns.length then budUnits (Gg := hG.goose_globalGS) (ns.getD c default) readTries
          else (iprop(True) : IProp GF)) ⊢
      perclient.calls (cacheP γ γp ns m c) l.length
  | [], _ => by
    iintro -
    simp only [List.length_nil, perclient.calls]
    itrivial
  | j :: l, hl => by
    iintro ⟨Hs, Hb⟩
    simp only [List.length_cons, List.replicate]
    rw [perclient.calls_succ]
    icases BigSepL.bigSepL_cons.1 $$ Hs with ⟨⟨Ht, Hk⟩, Hs⟩
    icases BigSepL.bigSepL_cons.1 $$ Hb with ⟨Hb1, Hb⟩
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
  by_cases hc : c < ns.length
  · simp only [hc, ↓reduceIte]
    iapply budUnits_rep $$ Hb
  · simp only [hc, ↓reduceIte]
    iapply bigSepL_true

end calls

/-! ## The count -/

section count
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The calls' results, as a list of their slots and inputs. -/
theorem opsSlots (γ : PendHNames) (γp : RdNames) : ∀ hs : List Operation,
    ([∗list] o ∈ hs, cacheQ (GF := GF) γ γp o.ClientId' o.Input') ⊢
      ∃ ks : List ((Nat × Nat) × Input),
        ⌜List.Forall₂ (fun (o : Operation) (p : (Nat × Nat) × Input) =>
          p.1.1 = sint.nat o.ClientId' ∧ o.Input' = boxIn p.2) hs ks⌝ ∗
        [∗list] p ∈ ks, slotUsed γ p.1.1 p.1.2 p.2 ∗ rdDone γp p.1
  | [] => by
    iintro -
    iexists []
    isplitr
    · ipureintro; exact List.Forall₂.nil
    · iapply BigSepL.bigSepL_nil.2; iempintro
  | o :: hs => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Ho, H⟩
    iunfold cacheQ at Ho
    icases Ho with ⟨%j, %x, %Hx, Hu, Hd⟩
    icases opsSlots γ γp hs $$ H with ⟨%ks, %Hks, H⟩
    iexists ((sint.nat o.ClientId', j), x) :: ks
    isplitr
    · ipureintro; exact List.Forall₂.cons ⟨rfl, Hx⟩ Hks
    iapply BigSepL.bigSepL_cons.2
    iframe Hu Hd H

/-- **The used slots are distinct**, and their attempts persistent. -/
theorem slotsUsed_nodup (γ : PendHNames) : ∀ ks : List ((Nat × Nat) × Input),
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
    ∀ ks : List ((Nat × Nat) × Input),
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
    (ks : List ((Nat × Nat) × Input))
    (hF : List.Forall₂ (fun (o : Operation) (p : (Nat × Nat) × Input) =>
      p.1.1 = sint.nat o.ClientId' ∧ o.Input' = boxIn p.2) hs ks)
    (hperm : (ks.map Prod.fst).Perm L) :
    ⊢ slotsCtx (GF := GF) γ L -∗ (□ [∗list] p ∈ ks, attemptedAt γ p.1.1 p.1.2 p.2) -∗
      □ ∀ (c j : Nat) (x : Input), attemptedAt γ c j x ={⊤}=∗
        ⌜∃ o ∈ hs, sint.nat o.ClientId' = c ∧ o.Input' = boxIn x⌝ := by
  iintro #Hs #Ht
  imodintro
  iintro %c %j %x #Hx
  imod attemptedAt_mem γ L c j x ⊤ (fun _ _ => CoPset.mem_full) $$ Hs Hx with %hL
  obtain ⟨p, hp, hpe⟩ := List.mem_map.1 (hperm.mem_iff.2 hL)
  ihave #Hp := BigSepL.bigSepL_mem (Φ := fun p => attemptedAt (GF := GF) γ p.1.1 p.1.2 p.2) hp $$ Ht
  rw [hpe]
  ihave %Hxy := attemptedAt_agree γ c j x p.2 $$ Hx Hp
  imodintro
  ipureintro
  subst Hxy
  obtain ⟨o, ho, h1, h2⟩ := forall₂_mem_right hF p hp
  exact ⟨o, ho, by rw [← h1, hpe], h2⟩

/-- The receipts of the used slots, as receipts of every slot. -/
theorem rdDone_perm (γp : RdNames) (L : List (Nat × Nat)) (ks : List ((Nat × Nat) × Input))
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

/-- A Put is a write. -/
theorem put_isWrite {G : InPred} {x : VIn G} {k v : GoString} (hx : decIn x.1 = some (.put k v)) :
    TSo.isWrite (kvMi x) = true := by
  have h := kvMi_dec x
  rw [hx] at h
  rw [← Option.some.inj h]
  rfl

/-- **A Put's `ioOk`** from its fact. -/
theorem ioOk_put (γkm : client.KMNames) (x : VIn isPut) (y : Output) :
    putFact (GF := GF) γkm x.1 y ⊢ (cacheS (GF := GF) γkm).ioOk (boxIn x.1) (boxOut y) := by
  iintro H
  unfold cacheS
  simp only
  iexists x.1, y
  iframe H
  ipureintro
  exact ⟨rfl, rfl, x.gen.1⟩

/-- A failed call's fact is nothing. -/
theorem putFact_err (γkm : client.KMNames) (x : Input) : ⊢ putFact (GF := GF) γkm x errOut := by
  unfold putFact
  split
  · rw [if_neg (by simp [errOut])]
    itrivial
  · itrivial

/-- **lintest's update for the input `x`** (perclient's `applySpecId`, at the cache's model and `libState`) is
the pending-writes invariant's `linAUH` (the same model, `linkvtxnSG`'s). -/
theorem linAUH_of_au (γkm : client.KMNames) (γ : PendHNames) (x : Input) (K : GoInterface → IProp GF) :
    iprop(|={⊤ \ EappH, ∅}=> ∃ s, pendLibH γkm γ s ∗ ∀ s' o,
      (pendLibH γkm γ s' ∗ ⌜(cacheS (GF := GF) γkm).M.step s (boxIn x, o) = some s'⌝) -∗
        |={∅, ⊤ \ EappH}=> K o) ⊢ linAUH γkm γ x K := .rfl


/-- A successful Put's fact, as the watch workload's writers' (`okFactKM`). -/
theorem putFact_ok (γkm : client.KMNames) {x : Input} {y : Output} {k v : GoString}
    (h : decIn x = some (.put k v)) (he : y.Err' = false) :
    putFact (GF := GF) γkm x y ⊢ etcdstart.okFactKM γkm { Rev' := y.Rev', Key' := x.Key', Val' := x.Val' } := by
  obtain ⟨hk, hv⟩ := decIn_put h
  unfold putFact
  rw [h]
  simp only [he, ↓reduceIte]
  rw [hk, hv]
  exact .rfl

/-- The cache's model's `ioOk`, unfolded. -/
theorem cacheS_ioOk (γkm : client.KMNames) (i o : GoInterface) :
    (cacheS (GF := GF) γkm).ioOk i o ⊣⊢
      iprop(∃ (x : Input) (y : Output), ⌜i = boxIn x ∧ o = boxOut y ∧ ValidIn x⌝ ∗ putFact γkm x y) := .rfl

/-- The history's `ioOk` at the cache's model gives txnlin's (porcupine's check). -/
theorem opsIoOk_lin (γkm : client.KMNames) : ∀ hs : List Operation,
    opsIoOk (cacheS (GF := GF) γkm) hs ⊢ opsIoOk (linkvtxnS (GF := GF)) hs
  | [] => by
    unfold opsIoOk
    iintro -
    iapply BigSepL.bigSepL_nil.2; iempintro
  | o :: hs => by
    have ih := opsIoOk_lin γkm hs
    unfold opsIoOk at ih ⊢
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Ho, H⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ho]
    · icases (cacheS_ioOk γkm _ _).1 $$ Ho with ⟨%x, %y, %Hxy, -⟩
      unfold linkvtxnS
      simp only
      ipureintro
      exact ⟨x, y, Hxy⟩
    · iapply ih
      iexact H

/-- The history's operations' inputs and outputs are boxed. -/
theorem opsIoOk_box (γkm : client.KMNames) : ∀ hs : List Operation,
    opsIoOk (cacheS (GF := GF) γkm) hs ⊢
      ⌜∀ o ∈ hs, ∃ (x : Input) (y : Output), o.Input' = boxIn x ∧ o.Output' = boxOut y ∧ ValidIn x⌝
  | [] => by
    iintro -
    ipureintro
    intro o ho
    simp at ho
  | o :: hs => by
    have ih := opsIoOk_box γkm hs
    unfold opsIoOk at ih ⊢
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Ho, H⟩
    icases (cacheS_ioOk γkm _ _).1 $$ Ho with ⟨%x, %y, %Hxy, -⟩
    ihave %Hs := ih $$ H
    ipureintro
    intro o' ho'
    rcases List.mem_cons.1 ho' with rfl | h
    · exact ⟨x, y, Hxy⟩
    · exact Hs o' h

/-- **A successful writer's Put's fact** (`cachePuts`'s `Ok`), from the history's `ioOk` and inputs. -/
theorem opsIoOk_okFacts (γkm : client.KMNames) (w : Nat) (W : w64) (hW : sint.Z W = (w : Int)) :
    ∀ hs : List Operation, (∀ o ∈ hs, CacheIn w o.ClientId' o.Input') →
    opsIoOk (cacheS (GF := GF) γkm) hs ⊢
      □ [∗list] o ∈ hs, ∀ (x : Input) (y : Output), ⌜sint.Z o.ClientId' < sint.Z W ∧
        o.Input' = boxIn x ∧ o.Output' = boxOut y ∧ y.Err' = false⌝ -∗
        etcdstart.okFactKM γkm { Rev' := y.Rev', Key' := x.Key', Val' := x.Val' }
  | [], _ => by
    iintro -
    imodintro
    iapply BigSepL.bigSepL_nil.2; iempintro
  | o :: hs, hin => by
    have ih := opsIoOk_okFacts γkm w W hW hs (fun o' h => hin o' (List.mem_cons_of_mem _ h))
    unfold opsIoOk at ih ⊢
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨#Ho, H⟩
    ihave #Hs := ih $$ H
    imodintro
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iintro %x %y %Hc
      obtain ⟨hw, hx, hy, he⟩ := Hc
      icases (cacheS_ioOk γkm _ _).1 $$ Ho with ⟨%x', %y', %Hxy', #Hf⟩
      obtain ⟨hx', hy', -⟩ := Hxy'
      rw [hx] at hx'
      rw [hy] at hy'
      have e1 := boxIn_inj (sem := sem) (package_sem := package_sem) hx'
      have e2 := boxOut_inj (sem := sem) (package_sem := package_sem) hy'
      subst e1 e2
      have hc := hin o List.mem_cons_self
      unfold CacheIn at hc
      rw [ite_cond_eq_true _ _ (eq_true (by rw [← hW]; exact hw))] at hc
      obtain ⟨x0, hx0, -, ⟨k, v, hkv⟩⟩ := hc
      rw [hx] at hx0
      have e3 := boxIn_inj (sem := sem) (package_sem := package_sem) hx0
      subst e3
      iapply putFact_ok γkm hkv he
      iexact Hf
    · iexact Hs


include sem package_sem hG in
/-- **The tried Puts' keys are txnwork's** (a writer's input is a Put `Gen` may return). -/
theorem tried_keys (w : Nat) (W : w64) (hW : sint.Z W = (w : Int)) (hs : List Operation)
    (tried : List etcdstart.wkv) (hin : ∀ o ∈ hs, CacheIn w o.ClientId' o.Input')
    (hT : ∀ p ∈ tried, ∃ o ∈ hs, sint.Z o.ClientId' < sint.Z W ∧ ∃ x : Input, o.Input' = boxIn x ∧
      p.Key' = x.Key' ∧ p.Val' = x.Val') :
    ∀ p ∈ tried, p.Key' ∈ wks := by
  intro p hp
  obtain ⟨o, ho, hw, x, hx, hk, -⟩ := hT p hp
  have hc := hin o ho
  unfold CacheIn at hc
  rw [ite_cond_eq_true _ _ (eq_true (by rw [← hW]; exact hw))] at hc
  obtain ⟨x0, hx0, hgen, ⟨k, v, hkv⟩⟩ := hc
  rw [hx] at hx0
  have e := boxIn_inj (GF := GF) (sem := sem) (package_sem := package_sem) hx0
  subst e
  obtain ⟨i, hi, hik⟩ := hgen.1
  rw [hkv] at hi
  cases hi
  rw [hk, (decIn_put hkv).1]
  exact hik

include sem package_sem hG in
/-- **An attempted Put is a tried one** (its call's: a reader's input is a get). -/
theorem attempted_tried (w : Nat) (W : w64) (hW : sint.Z W = (w : Int)) (hs : List Operation)
    (tried : List etcdstart.wkv) (hin : ∀ o ∈ hs, CacheIn w o.ClientId' o.Input')
    (hT : ∀ o ∈ hs, sint.Z o.ClientId' < sint.Z W → ∀ x : Input, o.Input' = boxIn x →
      (x.Key', x.Val') ∈ tried.map etcdstart.pairOf)
    (x : Input) {k v : GoString} (hx : decIn x = some (.put k v)) (o : Operation) (ho : o ∈ hs)
    (hi : o.Input' = boxIn x) : (k, v) ∈ tried.map etcdstart.pairOf := by
  obtain ⟨hk, hv⟩ := decIn_put hx
  by_cases hw : sint.Z o.ClientId' < sint.Z W
  · have := hT o ho hw x hi
    rw [hk, hv] at this
    exact this
  · have hc := hin o ho
    unfold CacheIn at hc
    rw [ite_cond_eq_false _ _ (eq_false (by rw [← hW]; exact hw))] at hc
    obtain ⟨y, k', hy, -, hget⟩ := hc
    rw [hi] at hy
    have e := boxIn_inj (GF := GF) (sem := sem) (package_sem := package_sem) hy
    subst e
    rw [hx] at hget
    cases hget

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
    iunfold cacheInOk at Ho
    icases Ho with %Ho
    icases bigSepL_inOk w hs $$ H with %Hs
    ipureintro
    intro o' ho'
    rcases List.mem_cons.1 ho' with rfl | h
    · exact Ho
    · exact Hs o' h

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
