/-
**A rest writer's one-shot update of the batch lock's view-indexed client resource `Pr`** (D11 (b) step (ii)
slice 4, ledger R-bk, as-built note `d797074fd69`/`c883434186e`). A writer that holds the part `rbPart γ S bk`
of the tracked buckets and gives it back idle at `bk'` (`rbOwnIn γ S bk'`) takes from its caller
`rbUpdS Pr S bk bk'`: from `Pr` at the view its `Lock` gave (`v0`, which agrees with `bk` on `S`, the agreement
law `batchLocked_rbPart`), `Pr` at the view its `Unlock` takes (`v1`: `bk'` on `S`, `v0` elsewhere). The writer
spends it under the batch lock, immediately before its `Unlock`; no reader holds `Pr` (only the lock's holders
and `batchFree` do), so `Pr` never sits at a view with a pending write a reader could not yet read.

The pure part: `rbAgree` (a session's data agrees with a part on its buckets) and `rbOff` (two data agree off a
bucket set), and how a write to one tracked bucket of the set moves them (`rbAgree_modify`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

/-! ## Pure -/

/-- bbolt's data `D` agrees with the part `bk` on the tracked buckets of `S` (`rbData`). -/
def rbAgree (P : BParams) (S : GoString → Prop) (D : Data) (bk : GMap GoString BktData) : Prop :=
  ∀ n, S n → (rbData P D).lookup n = bk.lookup n

/-- `D1`'s tracked buckets off `S` are `D0`'s. -/
def rbOff (P : BParams) (S : GoString → Prop) (D0 D1 : Data) : Prop :=
  ∀ n, ¬ S n → (rbData P D1).lookup n = (rbData P D0).lookup n

theorem rbOff_refl (P : BParams) (S : GoString → Prop) (D : Data) : rbOff P S D D :=
  fun _ _ => rfl

theorem rbOff_trans {P : BParams} {S : GoString → Prop} {D0 D1 D2 : Data}
    (h1 : rbOff P S D0 D1) (h2 : rbOff P S D1 D2) : rbOff P S D0 D2 :=
  fun n hn => (h2 n hn).trans (h1 n hn)

/-- On a tracked bucket of `S`, the agreement gives the bucket's contents. -/
theorem rbAgree_bktOf {P : BParams} {S : GoString → Prop} {D : Data} {bk : GMap GoString BktData}
    {n : GoString} (h : rbAgree P S D bk) (hRB : P.RB n = true) (hn : S n) :
    bktOf D n = (bk.lookup n).getD ∅ := by
  have := h n hn
  rw [rbData_lookup, if_pos hRB] at this
  unfold bktOf; rw [this]

/-- **A write to one tracked bucket `n` of `S`** (its contents `g` of what they were: a put, a delete),
on the data and on the part alike, keeps the agreement and changes nothing off `S`. -/
theorem rbAgree_modify {P : BParams} {S : GoString → Prop} {D : Data} {bk : GMap GoString BktData}
    {n : GoString} (g : BktData → BktData) (h : rbAgree P S D bk) (hRB : P.RB n = true) (hn : S n) :
    rbAgree P S (D.insert n (g (bktOf D n))) (bk.insert n (g ((bk.lookup n).getD ∅))) ∧
      rbOff P S D (D.insert n (g (bktOf D n))) := by
  rw [rbAgree_bktOf h hRB hn]
  constructor
  · intro m hm
    rw [rbData_lookup]
    by_cases hnm : n = m
    · subst hnm
      rw [if_pos hRB, GMap.lookup_insert, GMap.lookup_insert]
    · rw [GMap.lookup_insert_ne _ _ hnm, GMap.lookup_insert_ne _ _ hnm, ← rbData_lookup]
      exact h m hm
  · intro m hm
    have hnm : n ≠ m := fun e => hm (e ▸ hn)
    rw [rbData_lookup, rbData_lookup, GMap.lookup_insert_ne _ _ hnm]

/-- The agreement, at a part with the same contents on `S`. -/
theorem rbAgree_congr {P : BParams} {S : GoString → Prop} {D : Data} {bk bk2 : GMap GoString BktData}
    (h : rbAgree P S D bk) (hc : ∀ n, S n → bk.lookup n = bk2.lookup n) : rbAgree P S D bk2 :=
  fun n hn => (h n hn).trans (hc n hn)

/-- `UnsafeCreateBucket` as a write: the bucket's contents kept, created empty if absent. -/
theorem create_eq_insert (D : Data) (n : GoString) :
    (if D.lookup n = none then D.insert n ∅ else D) = D.insert n (bktOf D n) := by
  split
  · rename_i hc; unfold bktOf; rw [hc]; rfl
  · rename_i hc
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hc
    apply GMap.ext
    intro m
    by_cases hnm : n = m
    · subst hnm; rw [GMap.lookup_insert, hb]; unfold bktOf; rw [hb]; rfl
    · rw [GMap.lookup_insert_ne _ _ hnm]

/-- **A creation of a tracked bucket `n` of `S`** (`BSess.create`), on the data and on the part: the bucket
kept, empty if absent. -/
theorem rbAgree_create {P : BParams} {S : GoString → Prop} {D : Data} {bk : GMap GoString BktData}
    {n : GoString} (h : rbAgree P S D bk) (hRB : P.RB n = true) (hn : S n) :
    rbAgree P S (if D.lookup n = none then D.insert n ∅ else D) (bk.insert n (bktOf bk n)) ∧
      rbOff P S D (if D.lookup n = none then D.insert n ∅ else D) := by
  rw [create_eq_insert]
  exact rbAgree_modify id h hRB hn

/-! ## The update -/

section upd
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- **The caller's one-shot update of `Pr` for a writer of the part `S`, from `bk` to `bk'`**: at any view
`v0` agreeing with `bk` on `S`, to any view `v1` agreeing with `bk'` on `S` and with `v0` elsewhere. Not
persistent; spent before the writer's `Unlock`. At `Pr := True`, `rbUpdS_true`. -/
def rbUpdS (Pr : GMap GoString BktData → IProp GF) (S : GoString → Prop)
    (bk bk' : GMap GoString BktData) : IProp GF :=
  iprop(∀ v0, ∀ v1, ⌜∀ n, S n → (v0 : GMap GoString BktData).lookup n = bk.lookup n⌝ -∗
    ⌜∀ n, S n → (v1 : GMap GoString BktData).lookup n = bk'.lookup n⌝ -∗ ⌜∀ n, ¬ S n → v1.lookup n = v0.lookup n⌝ -∗
    Pr v0 ={⊤}=∗ Pr v1)

/-- The update at the default `Pr`. -/
theorem rbUpdS_true (S : GoString → Prop) (bk bk' : GMap GoString BktData) :
    ⊢ rbUpdS (GF := GF) (fun _ => iprop(True)) S bk bk' := by
  iunfold rbUpdS
  iintro %v0 %v1 %_ %_ %_ -
  imodintro; itrivial

/-- **Spending the update** on a session that went from `D0` (agreeing with `bk` on `S`) to `D1`
(agreeing with `bk'` on `S`, `D0`'s off it). -/
theorem rbUpdS_spend {P : BParams} {Pr : GMap GoString BktData → IProp GF} {S : GoString → Prop}
    {bk bk' : GMap GoString BktData} {D0 D1 : Data}
    (h0 : rbAgree P S D0 bk) (h1 : rbAgree P S D1 bk') (hoff : rbOff P S D0 D1) :
    rbUpdS Pr S bk bk' ∗ Pr (rbData P D0) ⊢ |={⊤}=> Pr (rbData P D1) := by
  iintro ⟨HU, HPr⟩
  iunfold rbUpdS at HU
  iapply HU $$ %(rbData P D0) %(rbData P D1) %h0 %h1 %hoff HPr

end upd

section close
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- I-L. Close the entry and restore the raw-bucket invariant while holding the batch lock.
The hook's result Q, the old invariant and the actual new raw map meet after UnsafePut.
(D67 lead 24: moved here unchanged from the member saver's spec file, so that `apply.isCluster` can name it.) -/
def rbCloseS (γ : BNames) (P Q Post : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (S : GoString → Prop) (bk bk' : GMap GoString BktData) : IProp GF :=
  iprop(∀ v0, ∀ v1, ⌜∀ n, S n → (v0 : GMap GoString BktData).lookup n = bk.lookup n⌝ -∗
    ⌜∀ n, S n → (v1 : GMap GoString BktData).lookup n = bk'.lookup n⌝ -∗
    ⌜∀ n, ¬ S n → v1.lookup n = v0.lookup n⌝ -∗
    Q -∗ Pr v0 -∗ rbOwn γ v1 ={⊤}=∗ P ∗ Post ∗ Pr v1 ∗ rbOwn γ v1)

/-- I-L. The ordinary close (the hook's `Q` gives the lock's invariant and `Post` back) is a close at `Pr := True`
(the `Q` path of the callers outside the installed writer). -/
theorem rbCloseS_of_close (γ : BNames) (P Q Post : IProp GF) (S : GoString → Prop) (bk bk' : GMap GoString BktData) :
    (Q ={⊤}=∗ P ∗ Post) ⊢ rbCloseS γ P Q Post (fun _ => iprop(True)) S bk bk' := by
  iintro Hcl
  iunfold rbCloseS
  iintro %v0 %v1 %_ %_ %_ HQ - Hrb
  imod Hcl $$ HQ with ⟨HP, HPost⟩
  imodintro
  iframe HP HPost Hrb

end close

end backend
end EtcdGrove
end Perennial
