/-
`hashStorage.HashByRev`'s store-side facts (#85, 2026-12-04): `s.revMu`'s resource holds a part of
`currentRev`'s points-to, in both of its states (the current names' body, or a restore's counters);
and (2026-12-05) `readerLoan`, a store reader lent with a later credit.
Lean-first (no Rocq counterpart). No trusted text.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.ReadCbC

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

/-- At a cache hit, the header can be sampled while Restore has temporarily
reset currentRev. Both modes expose the log slot and an upper bound. -/
theorem mvcc.revMuInv_currentRev_cb (s : Loc) (γ : mvcc.StoreNames) (q : Qp)
    (F : mvcc.Log → Int → IProp GF) :
    mvcc.revMuInv (GF := GF) s γ q ∗ mvcc.readCbC γ F ={⊤}=∗
      ∃ (v : w64) (L : mvcc.Log) (c : Int), F L c ∗ ⌜sint.Z v < L.length⌝ ∗
        (s.[store, go!"currentRev"] ↦{DFrac.own q.half} v : IProp GF) ∗
        ((s.[store, go!"currentRev"] ↦{DFrac.own q.half} v : IProp GF) -∗ mvcc.revMuInv s γ q) := by
  unfold mvcc.revMuInv mvcc.readCbC
  iintro ⟨⟨%m, Hf, H⟩, Hcb⟩
  cases m
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold mvcc.revMuCur
    icases H with ⟨%p, %o, Hcur, H⟩
    iunfold mvcc.revMuBodyL at H
    icases H with ⟨%log, %ntok, %c, %cp, H⟩
    iNamed H
    imod Hcb $$ %q %log %c HX with ⟨HX, HF⟩
    imodintro
    iexists _, log, c
    iframe HF Hrev
    isplitr
    · ipureintro; word
    iintro Hrev
    iexists false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hf
    iexists p, o
    iframe Hcur
    iunfold mvcc.revMuBodyL
    iexists log, ntok, c, cp
    simp only [named]
    iframe Hrev Hclog Hbucket Htoks Hlog Hcmp Hcrev Hlag HX
    iframe #
    ipureintro; exact ⟨Hne, Hbudget, Hc⟩
  · simp only [↓reduceIte]
    unfold mvcc.revMuRest
    icases H with ⟨%v, %c, Hrev, Hcmp, %L, %cr, HX, %hv⟩
    imod Hcb $$ %q.half %L %cr HX with ⟨HX, HF⟩
    imodintro
    iexists v, L, cr
    iframe HF Hrev
    isplitr
    · ipureintro; exact hv
    iintro Hrev
    iexists true
    simp only [↓reduceIte]
    iframe Hf
    iexists v, c
    iframe Hrev Hcmp
    iexists L, cr
    iframe HX
    ipureintro; exact hv

end lemmas

end EtcdGrove
end Perennial
