/-
**A bound of a read transaction's txid** (#88, the fix of `SaveDBFrom`'s receipt): the `…Def` of
`Api.lean`'s `boltTxLe`, and its law. A reader's registration (`reg tx B r`) and view (`viewOf r v`)
are persistent; its committed state's receipt `⧖ C.txid` (`rdxC`, copied at `Begin`) is the receipt
of its view's txid (`v = View.ofC v.base C`). So a reader names a bound `T` of its txid, with `⧖ T`,
before anything is written: what `Tx.WriteTo` turns into a bound of the bytes it writes
(`boltImageLe`), for a stream whose contract is fixed before the write.
-/
module

public import Proof.go_etcd_io.bbolt.Inv.Tx

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section txle
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A registration is persistent. -/
instance reg_persistent_le (tx : Loc) (B : BNs) (r : TxReg) : Persistent (reg (GF := GF) tx B r) := by
  unfold reg; infer_instance

/-- A transaction's view is persistent. -/
instance viewOf_persistent_le (r : TxReg) (v : View) : Persistent (viewOf (GF := GF) r v) := by
  unfold viewOf; infer_instance

/-- **`tx`'s view's txid is at most `T`** (persistent): `tx`'s registration in `B` and its view. -/
def boltTxLeDef (B : BNs) (tx : Loc) (T : Nat) : IProp GF :=
  iprop(∃ (r : TxReg) (v : View), reg tx B r ∗ viewOf r v ∗ ⌜v.txid ≤ T⌝)

instance boltTxLeDef_persistent (B : BNs) (tx : Loc) (T : Nat) :
    Persistent (boltTxLeDef (GF := GF) B tx T) := by
  unfold boltTxLeDef reg viewOf; infer_instance

/-- A bound is a bound of any larger number. -/
theorem boltTxLeDef_mono (B : BNs) (tx : Loc) (T T' : Nat) (h : T ≤ T') :
    boltTxLeDef (GF := GF) B tx T ⊢ boltTxLeDef B tx T' := by
  unfold boltTxLeDef
  iintro ⟨%r, %v, #Hr, #Hv, %hle⟩
  iexists r, v
  iframe Hr Hv
  ipureintro; omega

/-- **A reader names its txid's bound, with its receipt**: the view's txid, whose receipt is its
committed state's (`rdxC`). -/
theorem rdTx_le (B : BNs) (N : Namespace) (tx : Loc) (src : PairSrc) (q : Qp) (T : TxView) :
    rdTx (GF := GF) B N tx src q T ⊢ ∃ T' : Nat, ⧖ T' ∗ boltTxLeDef B tx T' := by
  unfold rdTx rtxFrac rdx
  iintro ⟨%db, %p, %sp, %t0, %r, %c, %v, %mv, %k, -, #Hreg, -, -, -,
    ⟨%t, -, -, -, -, -, -, -, -, -, -, -, -, #Hvo, ⟨⟨%fx, #HC, -⟩, -⟩, -⟩, -⟩
  unfold rdxC
  icases HC with ⟨%C, #Hrc, %HCf⟩
  obtain ⟨-, -, -, -, -, hvC, -⟩ := HCf
  iexists C.txid
  iframe Hrc
  unfold boltTxLeDef
  iexists r, v
  iframe Hreg Hvo
  ipureintro
  rw [hvC]; exact Nat.le_refl _

/-- `rdTx_le` with the transaction kept. -/
theorem boltTxDef_le (B : BNs) (N : Namespace) (tx : Loc) (q : Qp) (D : Data) :
    boltTxDef (GF := GF) B N tx q (TxView.ro D) ⊢
      boltTxDef B N tx q (TxView.ro D) ∗ ∃ T : Nat, ⧖ T ∗ boltTxLeDef B tx T := by
  apply persistent_entails_left
  refine (boltTx_rdTx B N tx q _ rfl).1.trans ?_
  iintro ⟨%db, Hr, -⟩
  iapply (rdTx_le B N tx .loan q _)
  iexact Hr

/-- **Two views of one registered transaction agree**: a bound of `tx`'s txid bounds the txid of
the view its registration holds. -/
theorem boltTxLeDef_agree (B : BNs) (tx : Loc) (T : Nat) (r : TxReg) (v : View) :
    boltTxLeDef (GF := GF) B tx T ∗ reg tx B r ∗ viewOf r v ⊢ ⌜v.txid ≤ T⌝ := by
  unfold boltTxLeDef reg viewOf
  iintro ⟨⟨%r', %v', ⟨#Hreg', -⟩, #Hv', %hle⟩, ⟨#Hreg, -⟩, #Hv⟩
  icombine Hreg Hreg' gives %hr
  obtain ⟨-, rfl⟩ := hr
  icombine Hv Hv' gives %hv
  obtain ⟨-, rfl⟩ := hv
  ipureintro; exact hle

end txle

end bbolt
end EtcdGrove
end Perennial
