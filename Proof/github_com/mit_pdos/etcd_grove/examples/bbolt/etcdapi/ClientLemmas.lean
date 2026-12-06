/-
Lean-first (no Rocq counterpart).

# etcdapi: what the clients' proofs share (`oneShot`, `session`)

`OneShotReq t r`: the request `oneShot` sends for the transaction `t` (a one-shot transaction, or a view
or shared view of a read-only one that does not commit); what it asks to commit (`oneShotReq_commit`),
the shape of its answer and what a success means (`ansFor_oneShot`); the results' encoding read back.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Proto

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProofMode Net
open bbolt (Data BktData BoltEnt bktEnts)

section pure
variable [GooseExts]

/-- The request `oneShot` sends for `t`. -/
def OneShotReq (t : TxnA) (r : Req) : Prop :=
  r = .txn t.writable t.commit t.ops ∨
    ((r = .view t.ops ∨ r = .shared t.ops) ∧ t.writable = false ∧ t.commit = false)

theorem oneShotReq_commit {t : TxnA} {r : Req} (h : OneShotReq t r) :
    commitTxn [r] = if t.writable && t.commit then some t else none := by
  obtain ⟨w, ops, c⟩ := t
  rcases h with rfl | ⟨rfl | rfl, hw, hc⟩
  · cases w <;> cases c <;> simp [commitTxn]
  · simp at hw hc; subst hw hc; simp [commitTxn]
  · simp at hw hc; subst hw hc; simp [commitTxn]

theorem oneShotReq_ok {t : TxnA} {r : Req} (h : OneShotReq t r) (hops : ∀ o ∈ t.ops, opOk t.writable o) :
    reqsOk [r] := by
  rcases h with rfl | ⟨rfl | rfl, hw, -⟩
  · exact hops
  · simp only [reqsOk]; intro o ho; have := hops o ho; rwa [hw] at this
  · simp only [reqsOk]; intro o ho; have := hops o ho; rwa [hw] at this

theorem encResult_length_pos (r : ResA) : 1 ≤ (encResult r).length := by
  simp [encResult, encByte]

theorem encResults_flat_length (res : List ResA) : res.length ≤ ((res.map encResult).flatten).length := by
  induction res with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
                   have := encResult_length_pos a; omega

theorem flat_drop_succ (res : List ResA) (i : Nat) (hi : i < res.length) :
    ((res.drop i).map encResult).flatten =
      encResult res[i] ++ ((res.drop (i + 1)).map encResult).flatten := by
  rw [List.drop_eq_getElem_cons hi, List.map_cons, List.flatten_cons]

end pure

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- **A one-shot request's answer**: a transaction's answer, its success with the token's event. -/
theorem ansFor_oneShot {t : TxnA} {r : Req} (h : OneShotReq t r) (k : ConvNames) (rs : List Req)
    (i : Nat) (a : Ans) :
    ansFor (GF := GF) k rs i r a ⊢ ∃ code res, ⌜a = .txn code res⌝ ∗
      (⌜txnGood code t.ops res⌝ → knownEv k.tok t res) := by
  obtain ⟨w, ops, c⟩ := t
  rcases h with rfl | ⟨rfl | rfl, hw, hc⟩ <;> cases a <;> simp only [ansFor] <;>
    (try simp only at hw hc) <;> (try subst hw hc)
  all_goals first
    | (iintro H; iexists _, _; isplitr; · ipureintro; rfl
       iexact H)
    | (iintro H; iexfalso; iexact H)

end laws

end bbolt_etcdapi
end EtcdGrove
end Perennial
