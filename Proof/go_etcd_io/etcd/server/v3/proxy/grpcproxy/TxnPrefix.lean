/- The three conversion loops in `TxnRequestToOp` fill their output slices in order.
The input model stays fixed while the prefix of converted values grows. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnModel

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode

variable {GF : BundledGFunctors} {V A : Type}

def filled (P : V → A → IProp GF) (vs : List V) (xs : List A) : IProp GF :=
  iprop(□ ∀ (i : Nat) (v : V) (x : A),
    ⌜vs[i]? = some v⌝ -∗ ⌜xs[i]? = some x⌝ -∗ P v x)

instance filled_persistent (P : V → A → IProp GF) (vs : List V) (xs : List A) :
    Persistent (filled P vs xs) := by
  unfold filled
  infer_instance

theorem filled_nil (P : V → A → IProp GF) (xs : List A) :
    ⊢ filled P [] xs := by
  unfold filled
  imodintro
  iintro %i %v %x %hv
  simp at hv

theorem filled_snoc (P : V → A → IProp GF) (vs : List V) (xs : List A) (v : V) (x : A)
    (h : xs[vs.length]? = some x) [∀ v x, Persistent (P v x)] :
    filled P vs xs ∗ P v x ⊢ filled P (vs ++ [v]) xs := by
  unfold filled
  iintro ⟨#H, #Hv⟩
  imodintro
  iintro %i %u %y %hu %hy
  rcases Nat.lt_or_ge i vs.length with hi | hi
  · rw [List.getElem?_append_left hi] at hu
    iapply H $$ %i %u %y %hu %hy
  · have hlt := (List.getElem?_eq_some_iff.1 hu).1
    simp only [List.length_append, List.length_singleton] at hlt
    have heq : i = vs.length := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hi
    subst i
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hu
    rw [h] at hy
    cases hu
    cases hy
    iexact Hv

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

def forwarded (v : go_etcd_io.etcd.client.v3.Op) (x : txn.TxnOpW) : IProp GF :=
  opTAtC false v (proxyOp x)

instance forwarded_persistent (v : go_etcd_io.etcd.client.v3.Op) (x : txn.TxnOpW) :
    Persistent (forwarded (GF := GF) v x) := by
  unfold forwarded
  infer_instance

/-- Once a branch is full, its operations represent the converted trees in order. -/
theorem filled_ops (vs : List go_etcd_io.etcd.client.v3.Op) (xs : List txn.TxnOpW)
    (h : vs.length = xs.length) :
    filled (forwarded (GF := GF)) vs xs ⊢ opListAtC false vs (proxyOps xs) := by
  induction vs generalizing xs with
  | nil =>
    cases xs with
    | nil =>
      iintro -
      simp only [proxyOps, opListAtC]
      itrivial
    | cons => simp at h
  | cons v vs ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      unfold filled
      iintro #H
      simp only [proxyOps, opListAtC]
      isplitl []
      · ihave #Hv := H $$ %0 %v %x %rfl %rfl
        iunfold forwarded at Hv
        iexact Hv
      · iapply ih xs (by simpa using h)
        unfold filled
        imodintro
        iintro %i %u %y %hu %hy
        iapply H $$ %(i + 1) %u %y %(by simpa using hu) %(by simpa using hy)

end Perennial.EtcdGrove.grpcproxy
end
