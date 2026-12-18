/-
**The rollback-only writer** (2026-12-18, #92; `Spec/go_etcd_io/bbolt/Api.lean`'s `boltTxRb`,
`boltTx_rb`, `putLoan_rb`; ledger "bbolt's loan law"): a live writer whose loan ledger is held in its
given-back form (`loansBack`: every loan's bytes or the caller's half token) instead of the writer's
(`loanL`: every lent slice's bytes, which its reads, `Put`s and spill use). Each `putLoan` takes its
bytes from it; the only operation left is `Rollback`, whose writer path (`Tx.close_w`) drops the
records without reading the borrowed values and moves the ledger, given back, into the
transaction's done entry (`txs_close`).

- `wtxCoreRb`, `wtxWRb`, `wtxLostRb`, `wtxEndRb`: `wtxCore`, `wtxW`, `wtxLost`, `wtxEnd` with the
  ledger given back; `wtxEnd_rb` (and its parts) the conversion. `Tx.close_w.spec` takes `wtxEndRb`.
- `boltTxRbDef`: `boltTxDef_wtxW`'s working state with `wtxWRb`; `boltTxDef_rb`, `putLoanDef_rb`.
-/
module

public import Proof.go_etcd_io.bbolt.Inv.Ctx
public import Proof.go_etcd_io.bbolt.Inv.Loan

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section rb
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `wtxCore` with the loan ledger given back (`loansBack` in place of `loanL`). -/
def wtxCoreRb (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (X : WX) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ K.core ∗
    ⌜r.db = K.db ∧ r.rw = true ∧ tx ≠ null ∧ X.t.t.managed' = false ∧
      txRoot (GF := GF) tx ≠ null ∧ 0 < X.t.t.meta'.addr⌝ ∗ reg tx K.B r ∗
    wtxHeap tx (DFrac.own 1) X ∗ fills X.handles (DFrac.own 1) ∗
    hdlAuth r 1 X.handles ∗ nlAuth r 1 X.nloc ∗
    tx.[Tx, go!"db"] ↦{DFrac.own (txDbQ 1)} r.db ∗ viewBase r X.v ∗ statsTok r m 1 ∗
    loansBack r.n.loan)

/-- `wtxW` with the loan ledger given back. -/
def wtxWRb (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (X : WX) : IProp GF :=
  iprop(wtxCoreRb K tx r m X ∗ viewCells wq X.v ∗
    ∃ l : Nat, mapFields r.db (DFrac.own (1 : Qp).half.half) (some (X.v.base, l) : MapSt) ∗
      ⌜∀ id pg, X.v.pages !! id = some pg → (id + 1) * 4096 ≤ l⌝)

/-- `wtxLost` with the loan ledger given back. -/
def wtxLostRb (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (X : WX) : IProp GF :=
  iprop(wtxCoreRb K tx r m X ∗ mapFields r.db (DFrac.own (1 : Qp).half.half) (none : MapSt))

/-- **A write transaction ready to close, its loans given back** (`Tx.close_w.spec`'s pre):
`wtxEnd` with `wtxWRb`/`wtxLostRb`. -/
def wtxEndRb (K : BC) (tx : Loc) (r : TxReg) (X : WX) (ws : WSt) (w : WDb) : IProp GF :=
  iprop(K.full ∗ (wtxWRb K tx r false X ∨ wtxLostRb K tx r false X) ∗
    wdbLive K.B K.db K.p K.sp K.t0 tx ws w ∗ sync.ownMutex K.B.rwl K.db.[DB, go!"rwlock"] ∗
    ghostVar K.B.cls (1 : Qp).half false ∗
    (∃ c : TxViewC, ghostVar r.n.v 1 (c, TxX.wr X)) ∗
    ghostVar K.B.st (1 : Qp).half.half (treeData w.C, w.C.txid) ∗
    ⌜wdbOK w ∧ X.t.t.writable' = true ∧ (X.t.bs !! X.rl).isSome⌝)

/-- The writer's ledger given back (`loanAuth_back`). -/
theorem wtxCore_rb (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (X : WX) :
    wtxCore (GF := GF) K tx r m X ⊢ wtxCoreRb K tx r m X := by
  unfold wtxCore wtxCoreRb
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, Hln⟩
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  iapply loanAuth_back
  iunfold loanL at Hln
  icases Hln with ⟨-, H⟩
  iexact H

theorem wtxW_rb (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (X : WX) :
    wtxW (GF := GF) K tx r m X ⊢ wtxWRb K tx r m X := by
  unfold wtxW wtxWRb
  iintro ⟨Hc, Hv, Hm⟩
  iframe Hv Hm
  iapply wtxCore_rb
  iexact Hc

theorem wtxLost_rb (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (X : WX) :
    wtxLost (GF := GF) K tx r m X ⊢ wtxLostRb K tx r m X := by
  unfold wtxLost wtxLostRb
  iintro ⟨Hc, Hm⟩
  iframe Hm
  iapply wtxCore_rb
  iexact Hc

/-- **A writer ready to close gives its ledger back** (the callers of `Tx.close_w` but `Rollback`). -/
theorem wtxEnd_rb (K : BC) (tx : Loc) (r : TxReg) (X : WX) (ws : WSt) (w : WDb) :
    wtxEnd (GF := GF) K tx r X ws w ⊢ wtxEndRb K tx r X ws w := by
  unfold wtxEnd wtxEndRb
  iintro ⟨H1, Hw, H3, H4, H5, H6, H7, H8⟩
  iframe H1 H3 H4 H5 H6 H7 H8
  icases Hw with (Hw | Hw)
  · ileft
    iapply wtxW_rb
    iexact Hw
  · iright
    iapply wtxLost_rb
    iexact Hw

private instance reg_persistent_rb (tx : Loc) (B : BNs) (r : TxReg) :
    Persistent (reg (GF := GF) tx B r) := by
  unfold reg; infer_instance

/-- Two registrations of one transaction agree. -/
private theorem reg_agree_rb (tx : Loc) (B1 B2 : BNs) (r1 r2 : TxReg) (h : B1 = B2) :
    reg (GF := GF) tx B1 r1 ∗ reg tx B2 r2 ⊢ ⌜r1 = r2⌝ := by
  subst h
  unfold reg
  iintro ⟨⟨#H1, -⟩, ⟨#H2, -⟩⟩
  icombine H1 H2 gives %h
  ipureintro; exact h.2

/-- The registration and the given-back ledger of a rollback-only writer's core. -/
theorem wtxCoreRb_loan (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (X : WX) :
    wtxCoreRb (GF := GF) K tx r m X ⊢
      reg tx K.B r ∗ loansBack r.n.loan ∗ (loansBack r.n.loan -∗ wtxCoreRb K tx r m X) := by
  unfold wtxCoreRb
  iintro ⟨H1, H2, H3, #H4, H5, H6, H7, H8, H9, H10, H11, Hln⟩
  isplitr
  · iexact H4
  iframe Hln
  iintro Hln
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 Hln

theorem wtxWRb_loan (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (X : WX) :
    wtxWRb (GF := GF) K tx r m X ⊢
      reg tx K.B r ∗ loansBack r.n.loan ∗ (loansBack r.n.loan -∗ wtxWRb K tx r m X) := by
  unfold wtxWRb
  iintro ⟨Hc, Hv, Hm⟩
  icases wtxCoreRb_loan K tx r m X $$ Hc with ⟨#Hr, Hl, Hw⟩
  isplitr
  · iexact Hr
  iframe Hl
  iintro Hl
  iframe Hv Hm
  iapply Hw
  iexact Hl

/-- **A rollback-only write transaction** (what `boltTxRb` is sealed to): `boltTxDef_wtxW`'s
working state of a whole writer, with its ledger given back (`wtxWRb`). -/
def boltTxRbDef (B : BNs) (N : Namespace) (tx : Loc) (T : TxView) : IProp GF :=
  iprop(⌜T.rw = true⌝ ∗ ∃ (K : BC) (r : TxReg) (c : TxViewC) (X : WX),
    ⌜K.B = B ∧ K.N = N ∧ T = TxView.ofC c⌝ ∗ K.full ∗ viewOf r X.v ∗
    ghostVar r.n.v (1 : Qp).half (c, TxX.wr X) ∗ wtxWRb K tx r true X ∗
    ghostVar B.st (1 : Qp).half.half (T.base, X.v.txid) ∗
    ⌜wOK X ∧ T.cur = wtxData X ∧ T.base = X.v.data ∧ gensOK T X ∧ wrFacts X ∧
      wrCurFacts T X⌝)

/-- **A whole writer becomes rollback-only** (its ledger given back, `loanAuth_back`). -/
theorem boltTxDef_rb (B : BNs) (N : Namespace) (tx : Loc) (T : TxView) (hrw : T.rw = true) :
    boltTxDef (GF := GF) B N tx 1 T ⊢ boltTxRbDef B N tx T := by
  unfold boltTxRbDef
  iintro Ht
  icases (boltTxDef_wtxW B N tx T hrw).1 $$ Ht with
    ⟨%K, %r, %c, %X, %HK, Hfull, Hvo, Hv, Hw, Hst, %Hf⟩
  isplitr
  · ipureintro; exact hrw
  iexists K, r, c, X
  isplitr
  · ipureintro; exact HK
  iframe Hfull Hvo Hv Hst
  isplitl [Hw]
  · iapply wtxW_rb
    iexact Hw
  ipureintro; exact Hf

/-- A rollback-only transaction is a writer. -/
theorem boltTxRbDef_rw (B : BNs) (N : Namespace) (tx : Loc) (T : TxView) :
    boltTxRbDef (GF := GF) B N tx T ⊢ ⌜T.rw = true⌝ := by
  unfold boltTxRbDef
  iintro ⟨%h, -⟩
  ipureintro; exact h

/-- **A loan of a rollback-only writer comes back** (`putLoan_rb`'s proof): the loan's half token
swapped for its bytes in the given-back ledger. -/
theorem putLoanDef_rb (B : BNs) (N : Namespace) (tx : Loc) (T : TxView) (v : GoSlice)
    (dv : DFrac) (vb : GoString) :
    boltTxRbDef (GF := GF) B N tx T ∗ putLoanDef B N tx v dv vb ⊢
      v ↦*{dv} vb ∗ boltTxRbDef B N tx T := by
  unfold boltTxRbDef putLoanDef
  iintro ⟨⟨%hrw, %K, %r, %c, %X, %HK, Hfull, Hvo, Hv, Hw, Hst, %Hf⟩,
    ⟨%r', %i, %db, %p, %sp, %t0, #Hreg', %hrw', -, Htok, #Hfr⟩⟩
  icases wtxWRb_loan K tx r true X $$ Hw with ⟨#Hreg, Hln, Hback⟩
  ihave %he := reg_agree_rb tx K.B B r r' HK.1 $$ [Hreg Hreg']
  · iframe Hreg Hreg'
  subst he
  ihave Hx := loansBack_take r.n.loan i ((v, dv, vb) : LoanX) $$ [Hln Htok Hfr]
  · iframe Hln Htok Hfr
  icases Hx with ⟨Hb, Hln⟩
  iframe Hb
  isplitr
  · ipureintro; exact hrw
  iexists K, r, c, X
  isplitr
  · ipureintro; exact HK
  iframe Hfull Hvo Hv Hst
  isplitl [Hback Hln]
  · iapply Hback
    iexact Hln
  ipureintro; exact Hf

end rb

end bbolt
end EtcdGrove
end Perennial
