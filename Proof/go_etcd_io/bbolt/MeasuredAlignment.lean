/- File length arithmetic for users of a measured transaction. -/
module
public import Spec.go_etcd_io.bbolt.Tx__Size
import all Spec.go_etcd_io.bbolt.Tx__Size

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.bbolt

open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

/-- The measurement is page aligned. No page metadata escapes. -/
theorem Tx.Size.specExact.measured.aligned (tx : Loc) (size : Nat) (P : IProp GF) :
    Tx.Size.specExact.measured tx size P ⊢
      Tx.Size.specExact.measured tx size P ∗ ⌜size % 4096 = 0⌝ := by
  unfold Tx.Size.specExact.measured
  iintro ⟨%m, %mv, %dq, Hm, Hmv, %hs, Hcl⟩
  isplitl
  · iexists m, mv, dq; iframe Hm Hmv Hcl %hs
  ipureintro; rw [hs]; simp
