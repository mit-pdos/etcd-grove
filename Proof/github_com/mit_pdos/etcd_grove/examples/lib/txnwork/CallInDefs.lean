/-
Lean-first (no Rocq counterpart).

# txnwork: what `call` takes and gives, per kind (kvscw-tw18, #84, 2026-12-06)

`call(cli, in)` dispatches on the input's kind to `callRange`, `callPut`, `callDel` or `callTxn`; its spec
(`Spec/.../txnwork/call.lean`) takes the update the kind's function takes and gives what it gives, stated
against the Go model (`mrunL`):

- `callUpdM γ m Q`: a range's persistent read update (or none: `Q` trivial); a put's or a delete's atomic
  update by its step, fired at most once; a transaction's `txnUpd` (none if the handler's check refuses it).
- `callResM m Q σ`: what the update gives at the state `σ` it fired at (`□ Q σ` for a read, `Q σ` for a
  write; a transaction's `txnResAt`).
- `outOkAt m st ym`: the output `ym` is one the model allows `m` at the store `st` (`outEqualL` against
  `mrunL`'s, `TStep.ok`'s premise).
- `staticRef m`: the handler's check refuses the transaction `m` describes, at every state (the model's
  `Fail 2`, `mrunL_txn_dup`), so no update fires.

Defs tier (no proof of a function).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.OutEqual

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI client
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section pure
variable [GooseExts]

/-- **An output the model allows** `m` at the store `st` (`TStep.ok`'s premise). -/
abbrev outOkAt (m : InM) (st : GSt) (ym : OutM) : Prop :=
  outEqualL m (mrunL m st).2.2 ym (mrunL m st).2.1 = true

/-- **A transaction the handler's check refuses** (see the file header). -/
abbrev staticRef (m : InM) : Prop := m.kind = W64 3 ∧ txnRefusal (txW m) ≠ none

/-- An output passes `outEqual` against itself when it is not a failed call's and the input is a
put or a delete. -/
theorem outEqualL_self (x : InM) (ops : List TOp) (a : OutM) (ha : a.err = false)
    (hk : x.kind = W64 1 ∨ x.kind = W64 2) : outEqualL x ops a a = true := by
  unfold outEqualL
  rcases hk with hk | hk <;> simp [ha, hk]

/-- A refusal's output (`Fail f`, `f ≠ 0`) passes `outEqual` against itself. -/
theorem outEqualL_fail (x : InM) (ops : List TOp) (f : w64) (hf : f ≠ W64 0) :
    outEqualL x ops (failOutM f) (failOutM f) = true := by
  unfold outEqualL failOutM
  simp only [zOut]
  simp only [ne_eq, not_true_eq_false, or_false, Bool.false_eq_true, hf,
    not_false_eq_true, ite_true, if_true, if_false]

/-- A range's `outOkAt` is `callRange`'s comparison. -/
theorem outOkAt_range (m : InM) (hk : m.kind = W64 0) (st : GSt) (ym : OutM)
    (h : outEqualL (rangeInM m.key m.end_ m.opt) [] ym
      (mrunL (rangeInM m.key m.end_ m.opt) st).2.1 = true) : outOkAt m st ym := by
  unfold outOkAt
  rw [mrunL_rangeInM_kind m st hk]
  have h2 : (mrunL (rangeInM m.key m.end_ m.opt) st).2.2 = [] := by
    unfold mrunL rangeInM; simp
  rw [h2]
  have he : outEqualL m [] = outEqualL (rangeInM m.key m.end_ m.opt) [] := by
    funext a b; unfold outEqualL rangeInM; simp [hk]
  rw [he]; exact h

/-- A put's output is the model's. -/
theorem outOkAt_put (m : InM) (hk : m.kind = W64 1) (st : GSt) :
    outOkAt m st (mrunL (putIn m.key m.val m.ign) st).2.1 := by
  unfold outOkAt
  rw [mrunL_putIn_kind m st hk]
  apply outEqualL_self _ _ _ _ (Or.inl hk)
  unfold mrunL putIn
  simp only [zIn]
  simp
  split <;> rfl

/-- A delete's output is the model's. -/
theorem outOkAt_del (m : InM) (hk : m.kind = W64 2) (st : GSt) :
    outOkAt m st (mrunL (delIn m.key m.end_) st).2.1 := by
  unfold outOkAt
  rw [mrunL_delIn_kind m st hk]
  apply outEqualL_self _ _ _ _ (Or.inr hk)
  unfold mrunL delIn
  simp only [zIn]
  simp
  split <;> rfl

/-- A store of workload keys (`GoodSt (gstOf σ)`) has its keys in the workload's (`KeysIn`). -/
theorem keysIn_of_goodSt (σ : KVState) (h : GoodSt (gstOf σ)) : KeysIn σ.kvs := by
  intro v hv
  exact h.2 (entOf v) (List.mem_map.2 ⟨v, hv, rfl⟩)

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The update a call of `m` takes** (see the file header). -/
def callUpdM (γ : KVNames) (m : InM) (Q : KVState → IProp GF) : IProp GF :=
  if m.kind = W64 0 then
    iprop(□ (⌜Q = fun _ => iprop(True)⌝ ∨
      AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>))
  else if m.kind = W64 1 then
    iprop(AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
      <{ etcdKV γ (kvOpStep (.put (putWireOf (opPutModel m.key m.val (putOptsM m.ign)))) σ) ∗
        ⌜kvRoom σ⌝, COMM Q σ }>)
  else if m.kind = W64 2 then
    iprop(AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
      <{ etcdKV γ (kvOpStep (.deleteRange (delW m.key m.end_)) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>)
  else txnUpd γ (txW m) Q

/-- **The result a call of `m` gives** at the state `σ` its update fired at (see the file header). -/
def callResM (m : InM) (Q : KVState → IProp GF) (σ : KVState) : IProp GF :=
  if m.kind = W64 0 then iprop(□ Q σ)
  else if m.kind = W64 1 ∨ m.kind = W64 2 then Q σ
  else txnResAt (txW m) Q σ

end defs

end etcd_txnlin
end EtcdGrove
end Perennial
