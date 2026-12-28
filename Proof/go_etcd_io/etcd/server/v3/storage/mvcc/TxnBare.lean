/-
**The lock-only read transaction** (M6b-1, 2026-12-10; `notes/specs-only/ledger.md`, "`KV.Rev`/`KV.FirstRev`
over `revRd γ rt`"). Lean-first (no Rocq counterpart).

`Rev()`/`FirstRev()` with the `Rev` right (`mvcc.api.mvccRevTok`, `RevPool.lean`) run `store.Read` in
`SharedBufReadTxMode` without a reader of the store's readers' pool: the caller brings a slot of each of
the store's two locks (`revSlot`) and its thread's level-`0` token, which the backend's lock-only read
(`bareRdC`) takes for the shared read transaction's lock. Nothing is read under it. `isTxnBare` is such a
transaction (`store.Read.specBare`'s), at the log read and the compaction revision observed: as
`isTxnReadT`, but with no index reader, no snapshot of the bucket and no ticket of the readers' pool;
`s.mu`'s part is held whole (its two halves of the writer's deposit ghost, `wDep`, none in the pool),
and the read transaction's lock is held as `bareRdC`'s `H`, which its `RUnlock` turns back into the
level-`0` token. `metricsTxnWrite.End.specBare` gives back the slots (`revSlot`) and the token.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.RevPool

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- A `Rev` slot reads only the store's logical names. -/
theorem revSlot_withPhys (s : Loc) (γ : StoreNames) (p : PhysNames) :
    revSlot (GF := GF) s (γ.withPhys p) = revSlot s γ := rfl

/-- **The read transaction's lock held as `H`, unlocked back to the level-`0` token** (`bareRdC`'s
`RUnlock`; persistent, named so that `wp_start` leaves the triple alone). -/
def bareUnlock (rt : GoInterfaceOk) (H : IProp GF) : IProp GF :=
  iprop(□ ({{ H }} (App (Val #(methods rt.ty go!"RUnlock" rt.v)) (Val #())) {{ RET #(); levelTok 0 }}))

instance bareUnlock_persistent (rt : GoInterfaceOk) (H : IProp GF) :
    Persistent (bareUnlock (GF := GF) rt H) := by
  unfold bareUnlock; infer_instance

/-- **A lock-only read transaction** (see the header): the `metricsTxnWrite` and `txnReadWrite` of a
read transaction (`isTxnReadT`'s), the `storeTxnRead`'s fields (`storeTxnReadIs`, at the log `log` read,
its last revision `rev` and the compaction revision `crev`), the read transaction's lock held (`H`, with
its `RUnlock` back to the level-`0` token), `s.mu` held (`muHeld`) with the writer's deposit ghost's part
whole, and the `s.revMu` slot. -/
def isTxnBare (mw s : Loc) (γ : StoreNames) (trace : Loc) (log : Log) (rev : w64) (crev : Int) :
    IProp GF :=
  iprop(∃ (p : PhysNames) (trw tr ti : Loc) (rt : GoInterfaceOk) (ranges : w64) (H : IProp GF),
    "Hmw" ∷ mw ↦ ({
        TxnWrite' := interface.mkOk (go.GoType.PointerType txnReadWrite.ty) #trw,
        ranges' := ranges, puts' := W64 0, deletes' := W64 0, putSize' := W64 0 } : metricsTxnWrite) ∗
    "Htrw" ∷ trw.[txnReadWrite, go!"TxnRead"] ↦
      (interface.mkOk (go.GoType.PointerType storeTxnRead.ty) #tr : GoInterface) ∗
    "#Htr" ∷ storeTxnReadIs tr s rt trace (γ.withPhys p) log rev crev iprop(True) ∗
    "HH" ∷ H ∗
    "#HRU" ∷ bareUnlock rt H ∗
    "Hwr" ∷ ghostVar (γ.withPhys p).wr sync.rfrac () ∗
    "Hmu" ∷ muHeld s (γ.withPhys p) crev ti ∗
    "HrevMu" ∷ sync.ownRWMutex (revMuAddr s) (revMuInv s γ))

/-- A lock-only transaction's revision is its log's last. -/
theorem isTxnBare_rev (mw s : Loc) (γ : StoreNames) (trace : Loc) (log : Log) (rev : w64)
    (crev : Int) :
    isTxnBare (GF := GF) mw s γ trace log rev crev ⊢
      isTxnBare mw s γ trace log rev crev ∗ ⌜rev = W64 ((log.length : Int) - 1)⌝ := by
  iintro Htx
  iunfold isTxnBare at Htx
  iNamed Htx
  ihave #HtrT := Htr
  iunfold storeTxnReadIs at HtrT
  iNamedSuffix HtrT "T"
  isplitl
  · iunfold isTxnBare
    iexists p, trw, tr, ti, rt, ranges, H
    iframe
    iframe #
  ipureintro; exact HrevT

/-- A lock-only transaction's log is certified. -/
theorem isTxnBare_cert (mw s : Loc) (γ : StoreNames) (trace : Loc) (log : Log) (rev : w64)
    (crev : Int) :
    isTxnBare (GF := GF) mw s γ trace log rev crev ⊢
      isTxnBare mw s γ trace log rev crev ∗ idxCert γ.idx log ∗ ⌜log ≠ []⌝ := by
  iintro Htx
  iunfold isTxnBare at Htx
  iNamed Htx
  ihave #HtrT := Htr
  iunfold storeTxnReadIs at HtrT
  iNamedSuffix HtrT "T"
  withPhys_simp
  isplitl
  · iunfold isTxnBare
    iexists p, trw, tr, ti, rt, ranges, H
    iframe
    iframe #
  iframe #
  ipureintro; exact HneT

end defs

end mvcc
end EtcdGrove
end Perennial
