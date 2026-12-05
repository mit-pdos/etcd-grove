/-
`hashStorage.HashByRev`'s store-side facts (#85, 2026-12-04): `s.revMu`'s resource holds a part of
`currentRev`'s points-to, in both of its states (the current names' body, or a restore's counters);
and (2026-12-05) `readerLoan`, a store reader lent with a later credit.
Lean-first (no Rocq counterpart). No trusted text.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A store reader on loan for `T`** (persistent; #85 hashkv3, 2026-12-05): with a later credit,
`T` lends a reader of the store (`storeReaderC`) and takes it back. What `hashStorage.HashByRev`
takes in place of the reader itself, so that its caller (mvcc's API, `hashStoreOk`, with a reader
token: `T` the token, the loan the handle's readers' supply) need not take a step to pay the credit
(the borrow is not timeless: the store's locks' slots). -/
def mvcc.readerLoan (s : Loc) (γ : mvcc.StoreNames) (T : IProp GF) : IProp GF :=
  iprop(□ (£ 1 ∗ T ={⊤}=∗ mvcc.storeReaderC s γ ∗ (mvcc.storeReaderC s γ ={⊤}=∗ T)))

instance mvcc.readerLoan_persistent (s : Loc) (γ : mvcc.StoreNames) (T : IProp GF) :
    Persistent (mvcc.readerLoan (GF := GF) s γ T) := by
  unfold mvcc.readerLoan; infer_instance

/-- **`s.revMu`'s resource reads `currentRev`**: a part of its points-to, and the resource back
from it. -/
theorem mvcc.revMuInv_currentRev_acc (s : Loc) (γ : mvcc.StoreNames) (q : Qp) :
    mvcc.revMuInv (GF := GF) s γ q ⊢
      ∃ v : w64, (s.[store, go!"currentRev"] ↦{DFrac.own q.half} v : IProp GF) ∗
        ((s.[store, go!"currentRev"] ↦{DFrac.own q.half} v : IProp GF) -∗ mvcc.revMuInv s γ q) := by
  unfold mvcc.revMuInv
  iintro ⟨%m, Hf, H⟩
  cases m
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold mvcc.revMuCur
    icases H with ⟨%p, %o, Hc, H⟩
    unfold mvcc.revMuBodyL
    icases H with ⟨%log, %ntok, %c, %cp, Hrev, H⟩
    iexists _
    iframe Hrev
    iintro Hrev
    iexists false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hf
    iexists p, o
    iframe Hc
    iexists log, ntok, c, cp
    iframe Hrev H
  · simp only [↓reduceIte]
    unfold mvcc.revMuRest
    icases H with ⟨%v, %c, Hrev, Hcmp⟩
    iexists v
    iframe Hrev
    iintro Hrev
    iexists true
    simp only [↓reduceIte]
    iframe Hf
    iexists v, c
    iframe Hrev Hcmp

end lemmas

end EtcdGrove
end Perennial
