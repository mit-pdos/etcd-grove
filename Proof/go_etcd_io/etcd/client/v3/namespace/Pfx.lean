/-
Lean-first (no Rocq counterpart).

# `kvPrefix.prefixOp`'s operation trees under a prefix (#100, 2026-12-19)

`OpT.pfx q t`: the tree `kvPrefix.prefixOp` returns for the tree `t` (`opTAtC`). A plain operation's key and
range end are prefixed (`OpFull.pfx`); a nested transaction is rebuilt by `OpTxn` (its own `Op`'s model
`OpFull.txnInit`) of its comparisons and branches prefixed. The size facts the wrapper's `prefixInterval`
needs follow from `OpT.pfxSizeOk` (`KVView.lean`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.namespace.KVViewLaws

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI client

mutual
/-- **An operation tree under the prefix `p`** (`kvPrefix.prefixOp`'s result). -/
def OpT.pfx (p : GoString) : OpT → OpT
  | .leaf o => .leaf (o.pfx p)
  | .txn _ cs ts es => .txn OpFull.txnInit (cs.map (CmpModel.pfx p)) (OpT.pfxL p ts) (OpT.pfxL p es)
/-- `OpT.pfx` of each tree (`kvPrefix.prefixOps`'s result). -/
def OpT.pfxL (p : GoString) : List OpT → List OpT
  | [] => []
  | t :: ts => OpT.pfx p t :: OpT.pfxL p ts
end

theorem OpT.pfxL_eq_map (p : GoString) : ∀ ts : List OpT, OpT.pfxL p ts = ts.map (OpT.pfx p)
  | [] => rfl
  | t :: ts => by simp [OpT.pfxL, OpT.pfxL_eq_map p ts]

theorem OpT.pfxSizeOkL_iff (p : GoString) : ∀ ts : List OpT,
    OpT.pfxSizeOkL p ts ↔ ∀ t ∈ ts, OpT.pfxSizeOk p t
  | [] => by simp [OpT.pfxSizeOkL]
  | t :: ts => by simp [OpT.pfxSizeOkL, OpT.pfxSizeOkL_iff p ts]

mutual
/-- The size of an operation tree (the measure of `prefixOp`'s and `prefixOps`' mutual recursion). -/
def OpT.psize : OpT → Nat
  | .leaf _ => 1
  | .txn _ _ ts es => 1 + OpT.psizeL ts + OpT.psizeL es
/-- The size of a list of operation trees. -/
def OpT.psizeL : List OpT → Nat
  | [] => 0
  | t :: ts => OpT.psize t + OpT.psizeL ts
end

theorem OpT.psize_le_psizeL : ∀ (ts : List OpT) (t : OpT), t ∈ ts → OpT.psize t ≤ OpT.psizeL ts
  | [], _, h => by simp at h
  | t' :: ts, t, h => by
    simp only [List.mem_cons] at h
    simp only [OpT.psizeL]
    rcases h with rfl | h
    · omega
    · have := OpT.psize_le_psizeL ts t h; omega

/-- `prefixInterval`'s premise for a plain operation's key and end, from `opSizeOk` of the prefixed one. -/
theorem opSizeOk_pfx_bounds (q : GoString) (o : OpFull) (h : opSizeOk (o.pfx q)) :
    q.length + o.key.length < 2 ^ 63 ∧ q.length + o.base.rangeEnd.length < 2 ^ 63 := by
  unfold opSizeOk OpFull.pfx at h
  simp only [List.length_append] at h
  refine ⟨by omega, ?_⟩
  unfold pfxEnd at h
  split at h
  · rename_i he; rw [he]; simp; omega
  · split at h
    · rename_i he; rw [he]; simp; omega
    · simp only [List.length_append] at h; omega

/-- `prefixInterval`'s premise for a comparison's key and end, from `cmpSizeOk` of the prefixed one. -/
theorem cmpSizeOk_pfx_bounds (q : GoString) (c : CmpModel) (h : cmpSizeOk (c.pfx q)) :
    q.length + c.key.length < 2 ^ 63 ∧ q.length + c.rangeEnd.length < 2 ^ 63 := by
  unfold cmpSizeOk CmpModel.pfx at h
  simp only [List.length_append] at h
  refine ⟨by omega, ?_⟩
  unfold pfxEnd at h
  split at h
  · rename_i he; rw [he]; simp; omega
  · split at h
    · rename_i he; rw [he]; simp; omega
    · simp only [List.length_append] at h; omega

mutual
/-- **The lengths `prefixInterval` needs of an operation tree's keys and ends**, under a prefix of length `n`:
`n` plus each leaf's and each nested comparison's key or end length below `2^63` (its `make`). `kvPrefix.prefixOp`'s
premise: weaker than `OpT.pfxSizeOk` at the prefix itself, and than it at any longer prefix (an outer wrapper's
`p ++ q`), `OpT.lenBnd_of_pfxSizeOk`. -/
def OpT.lenBnd (n : Nat) : OpT → Prop
  | .leaf o => n + o.key.length < 2 ^ 63 ∧ n + o.base.rangeEnd.length < 2 ^ 63
  | .txn _ cs ts es => (∀ c ∈ cs, n + c.key.length < 2 ^ 63 ∧ n + c.rangeEnd.length < 2 ^ 63) ∧
      OpT.lenBndL n ts ∧ OpT.lenBndL n es
/-- `OpT.lenBnd` of each tree. -/
def OpT.lenBndL (n : Nat) : List OpT → Prop
  | [] => True
  | t :: ts => OpT.lenBnd n t ∧ OpT.lenBndL n ts
end

theorem OpT.lenBndL_iff (n : Nat) : ∀ ts : List OpT, OpT.lenBndL n ts ↔ ∀ t ∈ ts, OpT.lenBnd n t
  | [] => by simp [OpT.lenBndL]
  | t :: ts => by simp [OpT.lenBndL, OpT.lenBndL_iff n ts]

mutual
/-- **`OpT.pfxSizeOk` at a prefix `P` gives the lengths `prefixInterval` needs under any shorter one.** -/
theorem OpT.lenBnd_of_pfxSizeOk (P : GoString) (n : Nat) (hn : n ≤ P.length) :
    ∀ t : OpT, OpT.pfxSizeOk P t → OpT.lenBnd n t
  | .leaf o, h => by
    have := opSizeOk_pfx_bounds P o h
    unfold OpT.lenBnd; omega
  | .txn _ cs ts es, h => by
    unfold OpT.pfxSizeOk at h
    unfold OpT.lenBnd
    refine ⟨fun c hc => ?_, OpT.lenBndL_of_pfxSizeOkL P n hn ts h.2.1,
      OpT.lenBndL_of_pfxSizeOkL P n hn es h.2.2⟩
    have := cmpSizeOk_pfx_bounds P c (h.1 c hc)
    omega
theorem OpT.lenBndL_of_pfxSizeOkL (P : GoString) (n : Nat) (hn : n ≤ P.length) :
    ∀ ts : List OpT, OpT.pfxSizeOkL P ts → OpT.lenBndL n ts
  | [], _ => by unfold OpT.lenBndL; trivial
  | t :: ts, h => by
    unfold OpT.pfxSizeOkL at h
    unfold OpT.lenBndL
    exact ⟨OpT.lenBnd_of_pfxSizeOk P n hn t h.1, OpT.lenBndL_of_pfxSizeOkL P n hn ts h.2⟩
end

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open Iris.ProofMode

/-- **A prefixed leaf's `Op`, whatever `rangeEndSet` `WithRangeBytes` left** (`e' ≠ nil`), when it is `false`
whenever the old one is: `opFullAt` only says that a `false` one has a nil `end`. -/
theorem opFullAt_pfx_rangeEndSet (op : go_etcd_io.etcd.client.v3.Op) (q : GoString) (o : OpFull) (r : Bool)
    (hr : o.rangeEndSet = false → r = false) :
    opFullAt (GF := GF) op { o.pfx q with rangeEndSet := r } ⊢ opFullAt op (o.pfx q) := by
  unfold opFullAt
  have hs : opSortAt (GF := GF) op.sort' { o.pfx q with rangeEndSet := r } = opSortAt op.sort' (o.pfx q) := by
    unfold opSortAt; rfl
  rw [hs]
  iintro ⟨H1, H2, %h, H3, H4⟩
  iframe H1 H2 H3
  isplitr
  · ipureintro
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, ?_⟩
    intro h0
    exact h.2.2.2.2.2.2.2 (hr h0)
  · iexact H4

end laws

end EtcdGrove
end Perennial
