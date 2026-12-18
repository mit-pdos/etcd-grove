/-
**`Put`'s lent value, from the caller's side** (R6; `Spec/go_etcd_io/bbolt/Api.lean`'s `putLoan`
and `putLoan_done`): the caller's half token of a loan of the writer's ledger (`Inv/LoanDefs.lean`),
and its return once the transaction is done: `txDone` excludes the live entry of the transaction
in `txsInv`, whose done entry holds the whole ledger (`loansBack`), where the caller swaps its
half for the bytes.
-/
module

public import Proof.go_etcd_io.bbolt.Txn.Txs
public import Proof.go_etcd_io.bbolt.Inv.Tx

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section loan
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The value `v` lent to the writer `tx`'s `Put`** (what `putLoan` is sealed to): the
writer's registration, the database's core (its `txsInv`), and the loan's half token with its
persistent fragment (the records' source holds another: the half is never whole again). -/
def putLoanDef (B : BNs) (N : Namespace) (tx : Loc) (v : GoSlice) (dv : DFrac) (vb : GoString) :
    IProp GF :=
  iprop(∃ (r : TxReg) (i : Nat) (db : Loc) (p : BFile) (sp : Loc) (t0 : Nat),
    reg tx B r ∗ ⌜r.rw = true⌝ ∗ isBoltCoreP B N db p sp t0 ∗
    i ↪[r.n.loan]{#(1 : Qp).half} ((v, dv, vb) : LoanX) ∗ i ↪[r.n.loan]□ ((v, dv, vb) : LoanX))

private instance reg_persistent_loan (tx : Loc) (B : BNs) (r : TxReg) :
    Persistent (reg (GF := GF) tx B r) := by
  unfold reg; infer_instance


/-- Two half tokens of a loan and a persistent fragment are never together. -/
private theorem loan_halves_discard (g : GName) (i : Nat) (x y : LoanX) :
    i ↪[g]{#(1 : Qp).half} x ∗ i ↪[g]{#(1 : Qp).half} y ∗ i ↪[g]□ x ⊢ (False : IProp GF) := by
  iintro ⟨H1, H2, #H3⟩
  icombine H1 H3 as H13
  icombine H13 H2 gives %h
  exfalso
  have hv := h.1
  revert hv
  rw [show ((DFrac.own (1 : Qp).half • DFrac.discard) • DFrac.own (1 : Qp).half : DFrac) =
    DFrac.ownDiscard ((1 : Qp).half + (1 : Qp).half) from rfl, Qp.half_add_half]
  show ¬ ((1 : Qp).val < 1)
  simp [Qp.val_one]

/-- **A loan's bytes out of a ledger given back** (`putLoanDef_rb`'s step, 2026-12-18): the caller's
half token swapped for the bytes. -/
theorem loansBack_take (g : GName) (i : Nat) (x : LoanX) :
    loansBack (GF := GF) g ∗ i ↪[g]{#(1 : Qp).half} x ∗ i ↪[g]□ x ⊢
      x.1 ↦*{x.2.1} x.2.2 ∗ loansBack g := by
  iintro ⟨Hln, Htok, #Hw⟩
  iunfold loansBack at Hln
  icases Hln with ⟨%L, Ha, Hm⟩
  icombine Ha Hw gives %hl
  icases (BigSepM.bigSepM_delete
    (Φ := (fun i x => iprop(x.1 ↦*{x.2.1} x.2.2 ∨ i ↪[g]{#(1 : Qp).half} x) :
      Nat → LoanX → IProp GF))
    hl).1 $$ Hm with ⟨(Hb | Ht), Hm⟩
  · iframe Hb
    iunfold loansBack
    iexists L
    iframe Ha
    iapply (BigSepM.bigSepM_delete
      (Φ := (fun i x => iprop(x.1 ↦*{x.2.1} x.2.2 ∨ i ↪[g]{#(1 : Qp).half} x) :
        Nat → LoanX → IProp GF)) hl).2
    iframe Hm
    iright
    iexact Htok
  · iexfalso
    iapply loan_halves_discard g i _ _ $$ [Htok Ht]
    iframe Htok Ht Hw

/-- **A `Put`'s value comes back once the transaction is done** (`putLoan_done`'s proof). -/
theorem putLoanDef_done (B : BNs) (N : Namespace) (E : CoPset) (tx : Loc) (v : GoSlice)
    (dv : DFrac) (vb : GoString) (hE : ↑N ⊆ E) :
    txDoneDef (GF := GF) tx ∗ putLoanDef B N tx v dv vb ⊢ |={E}=> v ↦*{dv} vb := by
  have hE' : (↑(txsN N) : CoPset) ⊆ E := nclose_subseteq' "txs" hE
  unfold txDoneDef putLoanDef
  iintro ⟨⟨%s, #Hs⟩, ⟨%r, %i, %db, %p, %sp, %t0, #Hreg, %hrw, #Hcore, Htok, #Hw⟩⟩
  ihave #Hinv : inv (txsN N) (txsInv (GF := GF) B p sp t0) $$ []
  · unfold isBoltCoreP
    icases Hcore with ⟨-, -, -, -, -, -, -, -, -, -, #Hti, -⟩
    iexact Hti
  imod txs_open B N p sp t0 E hE' tx r $$ [] with ⟨He, Hcl⟩
  · iframe Hinv Hreg
  unfold txEntry
  icases He with (⟨-, -, >Hst, -⟩ | ⟨>Hdone, >Hex, >Hst, Hln⟩)
  · icases Hst with ⟨%s', Hst⟩
    iexfalso
    iapply txStats_own_discard_false $$ [Hst Hs]
    iframe Hst Hs
  · simp only [hrw, ↓reduceIte]
    icases Hln with >Hln
    iunfold loansBack at Hln
    icases Hln with ⟨%L, Ha, Hm⟩
    icombine Ha Hw gives %hl
    icases (BigSepM.bigSepM_delete
      (Φ := (fun i x => iprop(x.1 ↦*{x.2.1} x.2.2 ∨ i ↪[r.n.loan]{#(1 : Qp).half} x) :
        Nat → LoanX → IProp GF))
      hl).1 $$ Hm with ⟨(Hb | Ht), Hm⟩
    · imod Hcl $$ [Hdone Hex Hst Ha Hm Htok] with -
      · inext
        iright
        iframe Hdone Hex Hst
        try simp only [hrw, ↓reduceIte]
        iunfold loansBack
        iexists L
        iframe Ha
        iapply (BigSepM.bigSepM_delete
          (Φ := (fun i x => iprop(x.1 ↦*{x.2.1} x.2.2 ∨ i ↪[r.n.loan]{#(1 : Qp).half} x) :
            Nat → LoanX → IProp GF)) hl).2
        iframe Hm
        iright
        iexact Htok
      imodintro
      iexact Hb
    · iexfalso
      iapply loan_halves_discard r.n.loan i _ _ $$ [Htok Ht]
      iframe Htok Ht Hw

end loan

end bbolt
end EtcdGrove
end Perennial
