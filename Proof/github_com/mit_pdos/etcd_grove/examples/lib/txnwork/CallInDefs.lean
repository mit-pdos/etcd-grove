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
  rcases hk with hk | hk <;> simp [ha, hk, kvsEqualL]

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
    outOkAt m st (mrunL (putIn m.key m.val m.ign m.prev) st).2.1 := by
  unfold outOkAt
  rw [mrunL_putIn_kind m st hk]
  apply outEqualL_self _ _ _ _ (Or.inl hk)
  unfold mrunL putIn
  simp only [zIn]
  simp
  split <;> rfl

/-- A delete's output is the model's. -/
theorem outOkAt_del (m : InM) (hk : m.kind = W64 2) (st : GSt) :
    outOkAt m st (mrunL (delIn m.key m.end_ m.prev) st).2.1 := by
  unfold outOkAt
  rw [mrunL_delIn_kind m st hk]
  apply outEqualL_self _ _ _ _ (Or.inr hk)
  unfold mrunL delIn
  simp only [zIn]
  simp
  split <;> rfl

/-- **An output as `call`'s literals build it** for `m` (see the file header): a refusal's holds only its
code (`Output{Fail: f}`), only a range's has key-values, only a transaction's has results, and only a range
result has key-values (`txnRes`'s `TRes{Kind: TPut}`, `TRes{Kind: TDel, N}`, `TRes{Kind: TTxn, Ok}`), and
only a put's or a delete's has previous key-values (`Prev`). -/
def outShape (m : InM) (ym : OutM) : Prop :=
  (ym.fail ≠ W64 0 → ym = failOutM ym.fail) ∧ (m.kind ≠ W64 0 → ym.kvs = []) ∧
    ((m.kind = W64 0 ∨ m.kind = W64 1 ∨ m.kind = W64 2) → ym.res = []) ∧
    (∀ r ∈ ym.res, r.kind ≠ W64 0 → r.kvs = []) ∧ (m.kind ≠ W64 1 → m.kind ≠ W64 2 → ym.prev = [])

/-- An output with no key-values or results, a refusal's holding only its code. -/
theorem outShape_plain (m : InM) (ym : OutM) (hk : ym.kvs = []) (hr : ym.res = [])
    (hp : m.kind ≠ W64 1 → m.kind ≠ W64 2 → ym.prev = [])
    (hf : ym.fail ≠ W64 0 → ym = failOutM ym.fail) : outShape m ym :=
  ⟨hf, fun _ => hk, fun _ => hr, fun r h => (by rw [hr] at h; cases h), hp⟩

/-- A refusal's output. -/
theorem outShape_fail (m : InM) (f : w64) : outShape m (failOutM f) :=
  outShape_plain m _ rfl rfl (fun _ _ => rfl) (fun _ => rfl)

/-- A range's output: no results, no refusal. -/
theorem outShape_range (m : InM) (hk : m.kind = W64 0) (ym : OutM) (hf : ym.fail = W64 0)
    (hr : ym.res = []) (hp : ym.prev = []) : outShape m ym :=
  ⟨fun h => absurd hf h, fun h => absurd hk h, fun _ => hr, fun r h => (by rw [hr] at h; cases h), fun _ _ => hp⟩

/-- An answer the model allows, when the model's is not a refusal, is not one. -/
theorem outOkAt_fail (m : InM) (st : GSt) (ym : OutM) (h : outOkAt m st ym)
    (hf : (mrunL m st).2.1.fail = W64 0) : ym.fail = W64 0 := by
  unfold outOkAt outEqualL at h
  by_cases h1 : ym.err = true ∨ (mrunL m st).2.1.err = true ∨ ym.fail ≠ (mrunL m st).2.1.fail
  · rw [if_pos h1] at h; cases h
  · rw [← hf]
    exact Classical.byContradiction fun hne => h1 (Or.inr (Or.inr hne))

/-- A range's model output is no refusal. -/
theorem mrunL_range_fail (m : InM) (hk : m.kind = W64 0) (st : GSt) :
    (mrunL m st).2.1.fail = W64 0 := by
  unfold mrunL; rw [if_pos hk]; rfl

/-- A put's model output. -/
theorem outShape_putIn (m : InM) (hm : m.kind = W64 1) (k v : GoString) (ign : w64) (p : Bool) (st : GSt) :
    outShape m (mrunL (putIn k v ign p) st).2.1 := by
  have hk : (putIn k v ign p).kind = W64 1 := rfl
  unfold mrunL
  rw [if_neg (by rw [hk]; decide), if_pos hk]
  split
  · exact outShape_fail m (W64 1)
  · exact outShape_plain m _ rfl rfl (fun h => absurd hm h) (fun h => absurd rfl h)

/-- A delete's model output. -/
theorem outShape_delIn (m : InM) (hm : m.kind = W64 2) (k e : GoString) (p : Bool) (st : GSt) :
    outShape m (mrunL (delIn k e p) st).2.1 := by
  have hk : (delIn k e p).kind = W64 2 := rfl
  unfold mrunL
  rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk]
  dsimp only
  split
  · exact outShape_plain m _ rfl rfl (fun _ h => absurd hm h) (fun h => absurd rfl h)
  · exact outShape_plain m _ rfl rfl (fun _ h => absurd hm h) (fun h => absurd rfl h)

mutual
/-- One response's results have key-values only if they are a range's. -/
theorem resOneL_kvs (x : InM) : ∀ (idx : Int) (op : TOp) (mr : OpRespM),
    ∀ r ∈ resOneL x idx op mr, r.kind ≠ W64 0 → r.kvs = []
  | idx, op, .range _ kvs more count => by
    intro r hr hk
    unfold resOneL at hr
    split at hr
    · simp only [List.mem_singleton] at hr; subst hr; rfl
    split at hr
    · simp only [List.mem_singleton] at hr; subst hr; rfl
    split at hr
    · simp only [List.mem_singleton] at hr; subst hr; exact absurd rfl hk
    · simp only [List.mem_singleton] at hr; subst hr; rfl
  | idx, op, .put _ _ => by
    intro r hr _
    unfold resOneL at hr
    split at hr
    · simp only [List.mem_singleton] at hr; subst hr; rfl
    split at hr
    · simp only [List.mem_singleton] at hr; subst hr; rfl
    split at hr
    · simp only [List.mem_singleton] at hr; subst hr; rfl
    · simp only [List.mem_singleton] at hr; subst hr; rfl
  | idx, op, .delete _ n _ => by
    intro r hr _
    unfold resOneL at hr
    split at hr
    · simp only [List.mem_singleton] at hr; subst hr; rfl
    split at hr
    · simp only [List.mem_singleton] at hr; subst hr; rfl
    split at hr
    · simp only [List.mem_singleton] at hr; subst hr; rfl
    · simp only [List.mem_singleton] at hr; subst hr; rfl
  | idx, op, .txn _ ok rs => by
    intro r hr hk
    unfold resOneL at hr
    split at hr
    · simp only [List.mem_singleton] at hr; subst hr; rfl
    split at hr
    · simp only [List.mem_singleton] at hr; subst hr; rfl
    split at hr
    · simp only [List.mem_singleton] at hr; subst hr; rfl
    · rcases List.mem_cons.1 hr with hr | hr
      · subst hr; rfl
      · exact resL_kvs x _ _ 0 rs r hr hk
/-- The results of responses have key-values only if they are a range's. -/
theorem resL_kvs (x : InM) : ∀ (idx : Int) (ops : List TOp) (k : Nat) (ms : List OpRespM),
    ∀ r ∈ resL x idx ops k ms, r.kind ≠ W64 0 → r.kvs = []
  | _, _, _, [] => by intro r hr; unfold resL at hr; cases hr
  | idx, ops, k, m :: ms => by
    intro r hr hk
    unfold resL at hr
    rcases List.mem_append.1 hr with hr | hr
    · exact resOneL_kvs x idx (ops.getD k zTOp) m r hr hk
    · exact resL_kvs x idx ops (k + 1) ms r hr hk
end

/-- A transaction's reply. -/
theorem outShape_txn (m : InM) (hk : m.kind = W64 3) (rv : w64) (ok : Bool) (ms : List OpRespM) :
    outShape m { zOut with rev := rv, ok := ok, res := txnResL m (topTxL m) ok ms } := by
  refine ⟨fun h => absurd rfl h, fun _ => rfl, ?_, ?_, fun _ _ => rfl⟩
  · rintro (h | h | h) <;> (rw [hk] at h; cases h)
  · exact resL_kvs m _ _ 0 ms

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
