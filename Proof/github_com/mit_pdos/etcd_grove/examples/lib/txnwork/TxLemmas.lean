/-
Lean-first (no Rocq counterpart).

# txnwork: the transactions' pure lemmas the model helpers' proofs share

The recursive model functions (`ModelLemmas.lean`) iterate over `l.attach` for their termination
proofs; each `<f>_unfold` states one step of `f` over the plain list, as the Go loops run it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ModelLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section pure
variable [GooseExts]

theorem any_attach_val {α : Type} (l : List α) (f : α → Bool) :
    (l.attach.any fun x => f x.1) = l.any f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp

theorem all_attach_val {α : Type} (l : List α) (f : α → Bool) :
    (l.attach.all fun x => f x.1) = l.all f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp

theorem tooManyOpsL_unfold (x : InM) (t : TxM) (b : w64) :
    tooManyOpsL x t b =
      if sint.Z b < (max (max t.cmps.length t.thn.length) t.els.length : Nat) then true
      else (t.thn ++ t.els).any fun op => decide (op.Kind' = W64 3) &&
        tooManyOpsL x (nodeTxL x t.idx (sint.Z op.Sub'))
          (b - W64 (max (max t.cmps.length t.thn.length) t.els.length : Nat)) := by
  rw [tooManyOpsL]
  simp only
  split
  · rfl
  · exact any_attach_val (t.thn ++ t.els) (fun op : TOp => decide (op.Kind' = W64 3) &&
      tooManyOpsL x (nodeTxL x t.idx (sint.Z op.Sub'))
        (b - W64 (max (max t.cmps.length t.thn.length) t.els.length : Nat)))

theorem txWritesL_unfold (x : InM) (t : TxM) :
    txWritesL x t = (t.thn ++ t.els).any fun op =>
      Bool.or (Bool.or (decide (op.Kind' = W64 1)) (decide (op.Kind' = W64 2)))
        (decide (op.Kind' = W64 3) && txWritesL x (nodeTxL x t.idx (sint.Z op.Sub'))) := by
  rw [txWritesL]
  exact any_attach_val (t.thn ++ t.els) (fun op : TOp =>
    Bool.or (Bool.or (decide (op.Kind' = W64 1)) (decide (op.Kind' = W64 2)))
      (decide (op.Kind' = W64 3) && txWritesL x (nodeTxL x t.idx (sint.Z op.Sub'))))

theorem txHasRangeL_unfold (x : InM) (t : TxM) (f : ROpt → Bool) :
    txHasRangeL x t f = (t.thn ++ t.els).any fun op =>
      Bool.or (decide (op.Kind' = W64 0) && f op.Opt')
        (decide (op.Kind' = W64 3) && txHasRangeL x (nodeTxL x t.idx (sint.Z op.Sub')) f) := by
  rw [txHasRangeL]
  exact any_attach_val (t.thn ++ t.els) (fun op : TOp =>
    Bool.or (decide (op.Kind' = W64 0) && f op.Opt')
      (decide (op.Kind' = W64 3) && txHasRangeL x (nodeTxL x t.idx (sint.Z op.Sub')) f))

theorem ignOkL_unfold (x : InM) (pre : List entry) (t : TxM) :
    ignOkL x pre t = (if holdsAllL pre t.cmps then t.thn else t.els).all fun op =>
      Bool.and (Bool.or (!(decide (op.Kind' = W64 1) && decide (op.Ign' ≠ W64 0))) (lookupL pre op.Key').2)
        (Bool.or (!decide (op.Kind' = W64 3)) (ignOkL x pre (nodeTxL x t.idx (sint.Z op.Sub')))) := by
  rw [ignOkL]
  exact all_attach_val (if holdsAllL pre t.cmps then t.thn else t.els) (fun op : TOp =>
    Bool.and (Bool.or (!(decide (op.Kind' = W64 1) && decide (op.Ign' ≠ W64 0))) (lookupL pre op.Key').2)
      (Bool.or (!decide (op.Kind' = W64 3)) (ignOkL x pre (nodeTxL x t.idx (sint.Z op.Sub')))))

end pure

end etcd_txnlin
end EtcdGrove
end Perennial
