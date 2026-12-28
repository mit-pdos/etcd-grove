/-
**The store's `Rev` slots** (M6b-1, 2026-12-10; `notes/specs-only/ledger.md`, "`KV.Rev`/`KV.FirstRev`
over `revRd γ rt`"; the owner of its counts, `notes/bounds-plan.md`). Lean-first (no Rocq
counterpart). `Api.lean` imports it non-publicly: `mvccRevSlots` is sealed over it.

`Rev()`, `FirstRev()` and a stream's `Watch`, `Rev`, `RequestProgress`, `RequestProgressAll` read-lock the
store's locks and the shared read transaction, and read only the store's in-memory fields: no storage. A
holder of a `Rev` slot calls them with its thread's level `0`: the slot is a reader slot of each of the
store's locks, and at level `0` it borrows a reader slot of the backend's shared read transaction from the
backend's own pool (`backend.rdPool`, through the store's contract, `bareRdC`).

(#102 item 6, 2026-12-22) The slots are counted tokens (`mvccRevSlots`). Until then a persistent level-`1`
thread pool, lent once (`mvccRevTok`, `mvccRevLent`), for the compactor's goroutine: etcd's request
handlers, whose level `1` is lent to `raftPool` for the whole run, could not borrow from it.

* `revSlot s γ`: a slot, `storeSlots`'s body (`Api/RdSupply.lean`; this module is below it).
* `revSlotsAll s γ`: the slots, `revPoolN` readers of the store's locks, which `NewStore`
  sets aside from the locks' readers (`NewStoreR.lean`).
* `revStockI`, `revStockW`: what `NewStore` and `New` leave, before the tokens are made (`revkPool_init`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvWatchStore
public import Perennial.Proof.ThreadPool

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

/-- The `Rev` pool's size (`mvcc.api.mvccRevN`): one for each of the backend's pool's readers. -/
def revPoolN : Nat := 2 ^ 28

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

/-- **A plain store's `Rev` slots, unallotted** (`NewStore`'s; #102 item 6, 2026-12-22): the slots and the
tokens' authority, at none, at the store's location. -/
def revStockI (γ : StoreNames) : IProp GF :=
  iprop(∃ s : Loc, api.locIs γ.api s ∗ ownTokAuth γ.api.revl 0 ∗ revSlotsAll s γ)

/-- **A watchable store's `Rev` slots, unallotted** (`New`'s): with each, a reader slot of the watchable
store's own lock, which its streams' calls read-lock. -/
def revStockW (s st : Loc) (γ : WsNames) : IProp GF :=
  iprop(ownTokAuth γ.st.api.revl 0 ∗ revSlotsAll st γ.st ∗
    [∗list] _x ∈ List.replicate revPoolN (), sync.ownRWMutex (wsMuAddr s) (watchStoreInv s γ))

end defs

end mvcc
end EtcdGrove
end Perennial
