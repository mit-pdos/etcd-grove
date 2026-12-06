/- Lean-first (no Rocq counterpart).

# The cache workload's readers' pool (cachelin step 5, `cacheHistory`)

`cacheHistory`'s readers (`w` clients of `nops` cache Gets each, all at once) each need a reader of the
cache's store (`cacheReader`, an `RWMutex` reader token) for every `Get`, and give it back after. `New`
hands out `maxReaders - 1 = 2^30 - 2` of them, and perclient's `History` passes a call nothing from the
calls before it (each call's resource `P` is handed over up front), so a reader per call would bound the
workload's size. As Perennial's thread pool (`Perennial/Proof/ThreadPool.lean`, at a level), the readers
are lent for level-`1` thread tokens instead: a borrower holds a level-`1` token, so the readers lent at
one time are fewer than the live threads. Two differences:

* **The orchestrator's deposit.** The pool holds the orchestrator's own level-`1` token (`levelTok 1`)
  while it is open, so the pool's `2^30 - 2` readers suffice for `threadBound GF ≤ 2^30` (the logic's
  bound, `RunCache.spec`'s): with the deposit and a borrower's token, `lent + 2 < threadBound GF`.
* **Tickets, and the close.** Each call slot `k` (`cacheSlots`, the workload's) has a ticket
  (`rdTicket γ k`, exclusive, its state `0`); a borrow turns it into a loan (`rdLoan γ k`, state `1`),
  the give-back into a receipt (`rdDone γ k`, state `2`), and a call that borrows nothing turns its
  ticket into a receipt (`rd_skip`, the writers'). With the receipts of every slot (the workload's run
  returns them), the orchestrator knows no reader is lent and closes the pool (`rd_close`): it takes back
  its deposit and a reader, for its own last `Get`.

The pool's invariant `rdBody γ R N L`: the slots' states `Mp` (keys among `L`); open, the lent slots
`lent` (exactly the slots at state `1`), their borrowers' level-`1` tokens, the `m` readers left
(`lent + m = N`), the deposit, and `threadBound GF ≤ N + 2`; or closed, with the closer token
(`token γ.c`) and every slot at state `2`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.PendH
public import Perennial.Proof.ProofPrelude
public import Perennial.Ghost.GhostMap
public import Perennial.Ghost.Token

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- The pool's namespace. -/
def rdPoolN : Namespace := nroot.@"cacheRdPool"

/-- The pool's ghost names: the slots' states, and the closer token. -/
structure RdNames where
  m : GName
  c : GName

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The pool open**: the lent slots and their borrowers' level-`1` tokens, the readers left, the
orchestrator's deposit. -/
def rdOpen (Mp : GMap (Nat × Nat) Nat) (R : IProp GF) (N : Nat) : IProp GF :=
  iprop(∃ (lent : List (Nat × Nat)) (m : Nat), levelToks 1 lent.length ∗
    ([∗list] _x ∈ List.replicate m (), R) ∗ levelTok 1 ∗
    ⌜lent.Nodup ∧ (∀ k, k ∈ lent ↔ Mp.lookup k = some 1) ∧ lent.length + m = N ∧
      threadBound GF ≤ N + 2⌝)

/-- **The pool's contents** (see the file header). -/
def rdBody (γ : RdNames) (R : IProp GF) (N : Nat) (L : List (Nat × Nat)) : IProp GF :=
  iprop(∃ Mp : GMap (Nat × Nat) Nat, ghostMapAuth γ.m 1 Mp ∗
    ⌜∀ k, Mp.lookup k ≠ none → k ∈ L⌝ ∗
    (rdOpen Mp R N ∨ (token γ.c ∗ ⌜∀ k v, Mp.lookup k = some v → v = 2⌝)))

/-- **The pool** (persistent). -/
def rdCtx (γ : RdNames) (R : IProp GF) (N : Nat) (L : List (Nat × Nat)) : IProp GF :=
  inv rdPoolN (rdBody γ R N L)

instance rdCtx_persistent γ R N L : Persistent (rdCtx (GF := GF) γ R N L) := by
  unfold rdCtx; infer_instance

/-- **The slot `k`'s ticket** (exclusive): no reader borrowed yet. -/
def rdTicket (γ : RdNames) (k : Nat × Nat) : IProp GF := ghostMapElem γ.m k (DFrac.own 1) (0 : Nat)

/-- **The slot `k`'s loan** (exclusive): a reader lent. -/
def rdLoan (γ : RdNames) (k : Nat × Nat) : IProp GF := ghostMapElem γ.m k (DFrac.own 1) (1 : Nat)

/-- **The slot `k`'s receipt** (exclusive): done, nothing lent. -/
def rdDone (γ : RdNames) (k : Nat × Nat) : IProp GF := ghostMapElem γ.m k (DFrac.own 1) (2 : Nat)

/-- The pool's closer (exclusive). -/
def rdCloser (γ : RdNames) : IProp GF := token γ.c

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- Fresh tickets for the slots `L`, inserted in a map without them. -/
theorem rd_insert (γm : GName) : ∀ (L : List (Nat × Nat)) (T : GMap (Nat × Nat) Nat),
    L.Nodup → (∀ k ∈ L, T.lookup k = none) → (∀ k v, T.lookup k = some v → v = 0) →
    ⊢ ghostMapAuth (GF := GF) γm 1 T ==∗ ∃ T' : GMap (Nat × Nat) Nat, ghostMapAuth γm 1 T' ∗
      ⌜(∀ k v, T'.lookup k = some v → v = 0) ∧ (∀ k, T'.lookup k ≠ none → T.lookup k ≠ none ∨ k ∈ L)⌝ ∗
      [∗list] k ∈ L, ghostMapElem γm k (DFrac.own 1) (0 : Nat)
  | [], T, _, _, hT => by
    iintro H
    imodintro
    iexists T
    iframe H
    isplitr
    · ipureintro; exact ⟨hT, fun k h => Or.inl h⟩
    · iapply BigSepL.bigSepL_nil.2; iempintro
  | k :: L, T, hnd, hfr, hT => by
    iintro H
    imod ghost_map_insert k (0 : Nat) (hfr k List.mem_cons_self) $$ H with ⟨H, Hk⟩
    have hnd' := (List.nodup_cons.1 hnd)
    imod rd_insert γm L (T.insert k 0) hnd'.2
      (fun k' hk' => by
        have hne : k ≠ k' := fun h => hnd'.1 (h ▸ hk')
        rw [GMap.lookup_insert_ne _ _ hne]
        exact hfr k' (List.mem_cons_of_mem _ hk'))
      (fun k' v hv => by
        by_cases hne : k = k'
        · subst hne; rw [GMap.lookup_insert] at hv; cases hv; rfl
        · rw [GMap.lookup_insert_ne _ _ hne] at hv; exact hT k' v hv) $$ H
      with ⟨%T', H, %HT', Hl⟩
    imodintro
    iexists T'
    iframe H
    isplitr
    · ipureintro
      refine ⟨HT'.1, fun k' hk' => ?_⟩
      rcases HT'.2 k' hk' with h | h
      · by_cases hne : k = k'
        · exact Or.inr (hne ▸ List.mem_cons_self)
        · rw [GMap.lookup_insert_ne _ _ hne] at h; exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · iapply BigSepL.bigSepL_cons.2
      iframe Hk Hl

/-- **The pool from `N` readers and the orchestrator's level-`1` token**, for the slots `L`, at a thread
bound `threadBound GF ≤ N + 2`: the pool, its closer, and every slot's ticket. -/
theorem rd_alloc (R : IProp GF) (N : Nat) (L : List (Nat × Nat)) (hL : L.Nodup)
    (hN : threadBound GF ≤ N + 2) (E : CoPset) :
    ⊢ ([∗list] _x ∈ List.replicate N (), R) -∗ levelTok 1 ={E}=∗
      ∃ γ : RdNames, rdCtx γ R N L ∗ rdCloser γ ∗ [∗list] k ∈ L, rdTicket γ k := by
  iintro HR Ht
  imod ghost_map_alloc_empty (GF := GF) (K := Nat × Nat) (V := Nat) with ⟨%γm, HM⟩
  imod rd_insert γm L ∅ hL (fun _ _ => rfl) (fun k v h => by cases h) $$ HM
    with ⟨%T, HM, %HT, Htk⟩
  imod token_alloc (GF := GF) with ⟨%γc, Hc⟩
  imod inv_alloc rdPoolN E (rdBody (GF := GF) ⟨γm, γc⟩ R N L) $$ [HM HR Ht] with #Hinv
  · inext
    iunfold rdBody
    iexists T
    iframe HM
    isplitr
    · ipureintro
      intro k hk
      rcases HT.2 k hk with h | h
      · exact absurd rfl h
      · exact h
    ileft
    iunfold rdOpen
    iexists [], N
    iframe HR Ht
    isplitr
    · iapply levelToks_zero 1
    ipureintro
    refine ⟨List.nodup_nil, fun k => ?_, by simp, hN⟩
    simp only [List.not_mem_nil, false_iff]
    intro h
    have := HT.1 k 1 h
    omega
  imodintro
  iexists ⟨γm, γc⟩
  isplitl []
  · iunfold rdCtx; iexact Hinv
  iunfold rdCloser
  iframe Hc
  unfold rdTicket
  iexact Htk

/-- **Borrow a reader** with the slot's ticket and a level-`1` token: the reader (under a later) and the
slot's loan. -/
theorem rd_borrow (γ : RdNames) (R : IProp GF) (N : Nat) (L : List (Nat × Nat)) (k : Nat × Nat)
    (E : CoPset) (hE : ↑rdPoolN ⊆ E) :
    ⊢ rdCtx γ R N L -∗ rdTicket γ k -∗ levelTok 1 ={E}=∗ ▷ R ∗ rdLoan γ k := by
  iintro #Hinv Htk Ht
  iunfold rdCtx at Hinv
  iinv Hinv with Hi Hclose
  try (exact hE)
  iunfold rdBody at Hi
  icases Hi with ⟨%Mp, >HM, >%Hdom, Hst⟩
  iunfold rdTicket at Htk
  icases ghost_map_lookup $$ HM Htk with %hk
  icases Hst with (Hop | ⟨>Hc, >%Hall⟩)
  · iunfold rdOpen at Hop
    icases Hop with ⟨%lent, %m, >Hl, HR, >Hd, >%Hf⟩
    obtain ⟨hnd, hlent, hcnt, hb⟩ := Hf
    icases levelToks_add_one_lt 1 lent.length $$ [Ht Hl] with ⟨%Hlt1, Hl⟩
    · iframe
    icases levelToks_add_one_lt 1 (lent.length + 1) $$ [Hd Hl] with ⟨%Hlt2, Hl⟩
    · iframe
    icases (levelToks_add 1 (lent.length + 1) 1).1 $$ Hl with ⟨Hl, Hd⟩
    have hkn : k ∉ lent := fun h => by
      have := (hlent k).1 h
      rw [hk] at this
      cases this
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [List.replicate]
    icases HR with ⟨HR, HRs⟩
    imod ghost_map_update (1 : Nat) $$ HM Htk with ⟨HM, Htk⟩
    imod Hclose $$ [HM Hl HRs Hd] with -
    · inext
      iunfold rdBody
      iexists Mp.insert k 1
      iframe HM
      isplitr
      · ipureintro
        intro k' hk'
        by_cases hne : k = k'
        · subst hne; exact Hdom k (by rw [hk]; simp)
        · rw [GMap.lookup_insert_ne _ _ hne] at hk'; exact Hdom k' hk'
      ileft
      iunfold rdOpen
      iexists k :: lent, m'
      iframe HRs Hd
      isplitl [Hl]
      · simp only [List.length_cons]
        iexact Hl
      ipureintro
      refine ⟨List.nodup_cons.2 ⟨hkn, hnd⟩, fun k' => ?_, by simp only [List.length_cons]; omega, hb⟩
      by_cases hne : k = k'
      · subst hne; simp [GMap.lookup_insert]
      · rw [GMap.lookup_insert_ne _ _ hne, List.mem_cons, ← hlent k']
        constructor
        · rintro (h | h)
          · exact absurd h.symm hne
          · exact h
        · exact Or.inr
    imodintro
    iframe HR
    iunfold rdLoan
    iexact Htk
  · have := Hall k 0 hk
    omega

/-- **Give a reader back** with the slot's loan: the level-`1` token and the slot's receipt. -/
theorem rd_giveBack (γ : RdNames) (R : IProp GF) (N : Nat) (L : List (Nat × Nat)) (k : Nat × Nat)
    (E : CoPset) (hE : ↑rdPoolN ⊆ E) :
    ⊢ rdCtx γ R N L -∗ rdLoan γ k -∗ R ={E}=∗ levelTok 1 ∗ rdDone γ k := by
  iintro #Hinv Hln HR
  iunfold rdCtx at Hinv
  iinv Hinv with Hi Hclose
  try (exact hE)
  iunfold rdBody at Hi
  icases Hi with ⟨%Mp, >HM, >%Hdom, Hst⟩
  iunfold rdLoan at Hln
  icases ghost_map_lookup $$ HM Hln with %hk
  icases Hst with (Hop | ⟨>Hc, >%Hall⟩)
  · iunfold rdOpen at Hop
    icases Hop with ⟨%lent, %m, >Hl, HRs, >Hd, >%Hf⟩
    obtain ⟨hnd, hlent, hcnt, hb⟩ := Hf
    have hkm : k ∈ lent := (hlent k).2 hk
    have hlen : lent.length = (lent.erase k).length + 1 := by
      rw [List.length_erase_of_mem hkm]
      have := List.length_pos_of_mem hkm
      omega
    rw [hlen]
    icases (levelToks_add 1 (lent.erase k).length 1).1 $$ Hl with ⟨Hl, Ht⟩
    imod ghost_map_update (2 : Nat) $$ HM Hln with ⟨HM, Hln⟩
    imod Hclose $$ [HM Hl HR HRs Hd] with -
    · inext
      iunfold rdBody
      iexists Mp.insert k 2
      iframe HM
      isplitr
      · ipureintro
        intro k' hk'
        by_cases hne : k = k'
        · subst hne; exact Hdom k (by rw [hk]; simp)
        · rw [GMap.lookup_insert_ne _ _ hne] at hk'; exact Hdom k' hk'
      ileft
      iunfold rdOpen
      iexists lent.erase k, m + 1
      iframe Hl Hd
      isplitl [HR HRs]
      · simp only [List.replicate]
        iframe HR HRs
      ipureintro
      refine ⟨hnd.erase k, fun k' => ?_, by omega, hb⟩
      by_cases hne : k = k'
      · subst hne
        simp only [GMap.lookup_insert, Option.some.injEq]
        constructor
        · intro h; exact absurd h (hnd.not_mem_erase)
        · intro h; omega
      · rw [GMap.lookup_insert_ne _ _ hne, ← hlent k', List.mem_erase_of_ne (Ne.symm hne)]
    imodintro
    iframe Ht
    iunfold rdDone
    iexact Hln
  · have := Hall k 1 hk
    omega

/-- **A call that borrows nothing** turns its ticket into a receipt. -/
theorem rd_skip (γ : RdNames) (R : IProp GF) (N : Nat) (L : List (Nat × Nat)) (k : Nat × Nat)
    (E : CoPset) (hE : ↑rdPoolN ⊆ E) :
    ⊢ rdCtx γ R N L -∗ rdTicket γ k ={E}=∗ rdDone γ k := by
  iintro #Hinv Htk
  iunfold rdCtx at Hinv
  iinv Hinv with Hi Hclose
  try (exact hE)
  iunfold rdBody at Hi
  icases Hi with ⟨%Mp, >HM, >%Hdom, Hst⟩
  iunfold rdTicket at Htk
  icases ghost_map_lookup $$ HM Htk with %hk
  icases Hst with (Hop | ⟨>Hc, >%Hall⟩)
  · iunfold rdOpen at Hop
    icases Hop with ⟨%lent, %m, >Hl, HRs, >Hd, >%Hf⟩
    obtain ⟨hnd, hlent, hcnt, hb⟩ := Hf
    imod ghost_map_update (2 : Nat) $$ HM Htk with ⟨HM, Htk⟩
    imod Hclose $$ [HM Hl HRs Hd] with -
    · inext
      iunfold rdBody
      iexists Mp.insert k 2
      iframe HM
      isplitr
      · ipureintro
        intro k' hk'
        by_cases hne : k = k'
        · subst hne; exact Hdom k (by rw [hk]; simp)
        · rw [GMap.lookup_insert_ne _ _ hne] at hk'; exact Hdom k' hk'
      ileft
      iunfold rdOpen
      iexists lent, m
      iframe Hl HRs Hd
      ipureintro
      refine ⟨hnd, fun k' => ?_, hcnt, hb⟩
      by_cases hne : k = k'
      · subst hne
        simp only [GMap.lookup_insert, Option.some.injEq]
        constructor
        · intro h
          have := (hlent k).1 h
          rw [hk] at this
          cases this
        · intro h; omega
      · rw [GMap.lookup_insert_ne _ _ hne, ← hlent k']
    imodintro
    iunfold rdDone
    iexact Htk
  · have := Hall k 0 hk
    omega

/-- The receipts of the slots `l` show their states. -/
theorem rd_done_lookup (γ : RdNames) (Mp : GMap (Nat × Nat) Nat) : ∀ l : List (Nat × Nat),
    ⊢ ghostMapAuth (GF := GF) γ.m 1 Mp -∗ ([∗list] k ∈ l, rdDone γ k) -∗
      ⌜∀ k ∈ l, Mp.lookup k = some 2⌝ ∗ ghostMapAuth γ.m 1 Mp ∗ [∗list] k ∈ l, rdDone γ k
  | [] => by
    iintro HM Hl
    iframe HM Hl
    ipureintro
    intro k hk
    simp at hk
  | k :: l => by
    iintro HM Hl
    icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨Hk, Hl⟩
    iunfold rdDone at Hk
    icases ghost_map_lookup $$ HM Hk with %hk
    icases rd_done_lookup γ Mp l $$ HM Hl with ⟨%Hl', HM, Hl⟩
    iframe HM
    isplitr
    · ipureintro
      intro k' hk'
      rcases List.mem_cons.1 hk' with rfl | h
      · exact hk
      · exact Hl' k' h
    iapply BigSepL.bigSepL_cons.2
    iframe Hl
    iunfold rdDone
    iexact Hk

/-- **The pool closed** with the closer and the receipts of every slot (`0 < N`): the orchestrator's
deposit back, and a reader (under a later). -/
theorem rd_close (γ : RdNames) (R : IProp GF) (N : Nat) (L : List (Nat × Nat)) (hN : 0 < N)
    (E : CoPset) (hE : ↑rdPoolN ⊆ E) :
    ⊢ rdCtx γ R N L -∗ rdCloser γ -∗ ([∗list] k ∈ L, rdDone γ k) ={E}=∗ ▷ R ∗ levelTok 1 := by
  iintro #Hinv Hc Hdone
  iunfold rdCtx at Hinv
  iinv Hinv with Hi Hclose
  try (exact hE)
  iunfold rdBody at Hi
  icases Hi with ⟨%Mp, >HM, >%Hdom, Hst⟩
  icases rd_done_lookup γ Mp L $$ HM Hdone with ⟨%HL, HM, -⟩
  have hall : ∀ k v, Mp.lookup k = some v → v = 2 := by
    intro k v hv
    have := HL k (Hdom k (by rw [hv]; simp))
    rw [hv] at this
    exact Option.some.inj this
  icases Hst with (Hop | ⟨>Hc', -⟩)
  · iunfold rdOpen at Hop
    icases Hop with ⟨%lent, %m, -, HR, >Hd, >%Hf⟩
    obtain ⟨hnd, hlent, hcnt, hb⟩ := Hf
    have hnil : lent = [] := by
      cases lent with
      | nil => rfl
      | cons k l =>
        have h1 := (hlent k).1 List.mem_cons_self
        have := hall k 1 h1
        omega
    subst hnil
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hcnt; omega⟩
    simp only [List.replicate]
    icases HR with ⟨HR, -⟩
    imod Hclose $$ [HM Hc] with -
    · inext
      iunfold rdBody
      iexists Mp
      iframe HM
      isplitr
      · ipureintro; exact Hdom
      iright
      iunfold rdCloser at Hc
      iframe Hc
      ipureintro; exact hall
    imodintro
    iframe HR Hd
  · iunfold rdCloser at Hc
    iexfalso
    iapply token_exclusive γ.c $$ Hc Hc'

end lemmas

end etcd_dist_client
end EtcdGrove
end Perennial
