/-
**The store's `Rev` pool** (M6b-1, 2026-12-10; `notes/specs-only/ledger.md`, "`KV.Rev`/`KV.FirstRev`
over `revRd γ rt`"; the owner of its counts, `notes/bounds-plan.md`). Lean-first (no Rocq
counterpart). `Api.lean` imports it non-publicly: `mvccRevTok`, `mvccRevLent` are sealed over it.

`Rev()` and `FirstRev()` (`kvstore.go`'s `readView`, through `store.Read` in `SharedBufReadTxMode`)
read-lock `s.mu`, `s.revMu` and the shared read transaction, and read only the store's revision
fields: no storage. A holder of the `Rev` right calls them with its thread token alone: at level `1`
it borrows a reader slot of each of the store's two locks (`storeSlots`) from the store's `Rev` pool
(`revTokI`, `revPoolN` slots), and at level `0` a reader slot of the backend's shared read
transaction from the backend's own pool (`backend.rdPool`, through the store's contract,
`bareRdC`).

* `revSlot s γ`: a slot, `storeSlots`'s body (`Api/RdSupply.lean`; this module is below it).
* `revSlotsAll s γ`: the pool's slots, `revPoolN` readers of the store's locks, which `NewStore`
  sets aside from the locks' readers (`NewStoreR.lean`).
* `revLentI γ l`: whether the pool was lent (a ghost variable of the API's names, `revl`); unlent,
  it holds the slots.
* `revTokI γ`: the pool, a level-`1` thread pool of `storeSlots` (persistent).
* `revLentI_excl`, `revTokI_of` (the pool built: `threadPool.initL`, the thread bound at most its
  size).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore
public import Perennial.Proof.ThreadPool

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

/-- The `Rev` pool's size (`mvcc.api.mvccRevN`): a slot for every thread but one at
`2 ^ 28` threads. -/
def revPoolN : Nat := 2 ^ 28

/-- The `Rev` pool's invariant namespace. -/
def revPoolNs : Namespace := (nroot .@ "mvcc") .@ "revPool"

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **A `Rev` slot**: a reader slot of each of the store's two locks (`Api/RdSupply.lean`'s
`storeSlots`, the same body: `storeSlots_revSlot`). -/
def revSlot (s : Loc) (γ : StoreNames) : IProp GF :=
  iprop(sync.ownRWMutex (muAddr s) (muInv s γ) ∗ sync.ownRWMutex (revMuAddr s) (revMuInv s γ))

/-- **The `Rev` pool's slots**: `revPoolN` readers of the store's two locks. -/
def revSlotsAll (s : Loc) (γ : StoreNames) : IProp GF :=
  iprop([∗list] _x ∈ List.replicate revPoolN (), revSlot s γ)

/-- `n` copies of `P` give `a` and `b` of them, `a + b ≤ n` (stated over variables: the unifier
does not see the large counts). -/
theorem rep_split_le (P : IProp GF) (a b n : Nat) (h : a + b ≤ n) :
    ([∗list] _x ∈ List.replicate n (), P) ⊢
      ([∗list] _x ∈ List.replicate a (), P) ∗ [∗list] _x ∈ List.replicate b (), P := by
  refine (rep_le P (a + b) n h).trans ?_
  refine (rep_sub P b (a + b) (by omega)).trans ?_
  rw [show a + b - b = a by omega]

/-- **The `Rev` pool's slots beside the readers'** (`NewStore`'s split of its locks' reader slots,
in place of `rep_nReaders`'s drop): `nReaders` (the stock less the opener's two) and `revPoolN` (the
backend's pool's size) fit in a lock's `actualMaxReaders`. -/
theorem rep_nReadersRev (P : IProp GF) :
    ([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders) (), P) ⊢
      ([∗list] _x ∈ List.replicate nReaders (), P) ∗ [∗list] _x ∈ List.replicate revPoolN (), P := by
  have h1 := backend.rdPoolN_add_rdStockN
  have h2 := backend.rdSlotsN_add_one
  have h3 : backend.rdPoolN = revPoolN := rfl
  have h : nReaders + revPoolN ≤ Int.toNat sync.rwmutex.actualMaxReaders := by
    unfold nReaders; omega
  exact rep_split_le P _ _ _ h

/-- `n` slots of each lock are `n` readers' slots. -/
theorem rep_revSlot (s : Loc) (γ : StoreNames) : ∀ (n : Nat),
    ([∗list] _x ∈ List.replicate n (), sync.ownRWMutex (muAddr s) (muInv (GF := GF) s γ)) ∗
      ([∗list] _x ∈ List.replicate n (), sync.ownRWMutex (revMuAddr s) (revMuInv s γ)) ⊢
      [∗list] _x ∈ List.replicate n (), revSlot s γ
  | 0 => by rw [List.replicate_zero]; iintro _; iapply BigSepL.bigSepL_nil_intro; iempintro
  | n + 1 => by
    rw [List.replicate_succ]
    iintro ⟨Hm, Hr⟩
    icases BigSepL.bigSepL_cons.1 $$ Hm with ⟨Hm1, Hm⟩
    icases BigSepL.bigSepL_cons.1 $$ Hr with ⟨Hr1, Hr⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hm1 Hr1]
    · iunfold revSlot
      iframe Hm1 Hr1
    · iapply rep_revSlot s γ n
      iframe Hm Hr

/-- **Whether the `Rev` pool was lent** (exclusive): the store's location, the API's ghost variable
`revl` (whole), and, unlent, the pool's slots. -/
def revLentI (γ : StoreNames) (l : Bool) : IProp GF :=
  iprop(∃ s : Loc, api.locIs γ.api s ∗ ghostVar γ.api.revl 1 l ∗
    if l then iprop(True) else revSlotsAll s γ)

/-- **The `Rev` pool** (persistent): a level-`1` thread pool of the store's locks' slots. -/
def revTokI (γ : StoreNames) : IProp GF :=
  iprop(∃ (s : Loc) (γp : GName), api.locIs γ.api s ∗
    threadPool.isThreadPoolL revPoolNs 1 γp (revSlot s γ))

instance revTokI_persistent (γ : StoreNames) : Persistent (revTokI (GF := GF) γ) := by
  unfold revTokI; infer_instance

/-- The lent flag is exclusive. -/
theorem revLentI_excl (γ : StoreNames) (l l' : Bool) :
    revLentI (GF := GF) γ l ∗ revLentI γ l' ⊢ False := by
  iintro ⟨H1, H2⟩
  iunfold revLentI at H1 H2
  icases H1 with ⟨%s, -, H1, -⟩
  icases H2 with ⟨%s', -, H2, -⟩
  ihave %h := ghostVar_valid_2 (GF := GF) γ.api.revl l 1 l' 1 $$ H1 H2
  exfalso
  have h1 := h.1
  rw [Qp.le_iff, Qp.val_add, Qp.val_one] at h1
  grind

/-- **The pool built** (the `Rev` right made, for good): with the thread bound at most the pool's
size, its slots make a level-`1` thread pool. -/
theorem revTokI_of (hT : threadBound GF ≤ revPoolN) (γ : StoreNames) :
    revLentI (GF := GF) γ false ={⊤}=∗ revTokI γ ∗ revLentI γ true := by
  unfold revLentI
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro H
  icases H with ⟨%s, #Hl, Hv, Hs⟩
  iunfold revSlotsAll at Hs
  imod threadPool.initL revPoolNs 1 (revSlot (GF := GF) s γ) ⊤ revPoolN (by omega) $$ Hs
    with ⟨%γp, #Hp⟩
  imod ghostVar_update (GF := GF) true γ.api.revl false $$ Hv with Hv
  imodintro
  isplitr [Hv]
  · iunfold revTokI
    iexists s, γp
    iframe Hl Hp
  iexists s
  iframe Hl Hv

end defs

end mvcc
end EtcdGrove
end Perennial
