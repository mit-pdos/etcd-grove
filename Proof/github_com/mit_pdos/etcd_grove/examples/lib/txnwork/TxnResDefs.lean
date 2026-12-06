/-
Lean-first (no Rocq counterpart).

# txnwork: `txnRes`'s results, on the reply's model (kvscw, #84, 2026-12-06)

`txnRes(in, t, ok, resps)` turns a transaction's responses into the output's results: the `i`-th
response answers the `i`-th operation of the branch `ok` chose (a range past its end), and is read by
that operation's kind: a put's nothing, a delete's count, a range's key-values, count and `More`, a
nested transaction's verdict followed by its own responses' results (`txnRes` of its node and verdict).
On the reply's model (`OpRespM`): `resOneL`/`resL` (by structural recursion on the responses),
`txnResL`. `RespOk`/`RespsOk`: each response is of its operation's kind (what the getters `txnRes`
calls need; a reply answering the request has it), nested ones too.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ClientOps
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork client

section pure
variable [GooseExts]

/-- The branch `ok` chooses. -/
def branchL (t : TxM) (ok : Bool) : List TOp := if ok then t.thn else t.els

mutual
/-- **One response's results**, for the operation `op` of the transaction at place `idx`. -/
def resOneL (x : InM) (idx : Int) (op : TOp) : OpRespM → List TResM
  | .range _ kvs more count =>
    if op.Kind' = W64 1 then [zRes (W64 1)]
    else if op.Kind' = W64 2 then [zRes (W64 2)]
    else if op.Kind' = W64 0 then [{ zRes (W64 0) with kvs := kvs.map kvOfE, count := count, more := more }]
    else [zRes (W64 3)]
  | .put _ _ =>
    if op.Kind' = W64 1 then [zRes (W64 1)]
    else if op.Kind' = W64 2 then [zRes (W64 2)]
    else if op.Kind' = W64 0 then [zRes (W64 0)]
    else [zRes (W64 3)]
  | .delete _ n _ =>
    if op.Kind' = W64 1 then [zRes (W64 1)]
    else if op.Kind' = W64 2 then [{ zRes (W64 2) with n := n }]
    else if op.Kind' = W64 0 then [zRes (W64 0)]
    else [zRes (W64 3)]
  | .txn _ ok rs =>
    if op.Kind' = W64 1 then [zRes (W64 1)]
    else if op.Kind' = W64 2 then [zRes (W64 2)]
    else if op.Kind' = W64 0 then [zRes (W64 0)]
    else { zRes (W64 3) with ok := ok } ::
      resL x (nodeTxL x idx (sint.Z op.Sub')).idx (branchL (nodeTxL x idx (sint.Z op.Sub')) ok) 0 rs
/-- **The results of the responses from the `k`-th on**, for the operations `ops`. -/
def resL (x : InM) (idx : Int) (ops : List TOp) (k : Nat) : List OpRespM → List TResM
  | [] => []
  | m :: ms => resOneL x idx (ops.getD k zTOp) m ++ resL x idx ops (k + 1) ms
end

/-- **`txnRes(in, t, ok, resps)`'s results.** -/
def txnResL (x : InM) (t : TxM) (ok : Bool) (ms : List OpRespM) : List TResM :=
  resL x t.idx (branchL t ok) 0 ms

mutual
/-- **A response of its operation's kind** (a delete's a delete, a range's a range, a nested
transaction's a transaction whose own responses are, for its node's branch). -/
def RespOk (x : InM) (idx : Int) (op : TOp) : OpRespM → Prop
  | .range .. => op.Kind' = W64 0 ∨ op.Kind' = W64 1
  | .put .. => op.Kind' = W64 1
  | .delete .. => op.Kind' = W64 2 ∨ op.Kind' = W64 1
  | .txn _ ok rs => op.Kind' = W64 1 ∨ (op.Kind' ≠ W64 0 ∧ op.Kind' ≠ W64 2 ∧
      RespsOk x (nodeTxL x idx (sint.Z op.Sub')).idx (branchL (nodeTxL x idx (sint.Z op.Sub')) ok) 0 rs)
/-- `RespOk` of the responses from the `k`-th on. -/
def RespsOk (x : InM) (idx : Int) (ops : List TOp) (k : Nat) : List OpRespM → Prop
  | [] => True
  | m :: ms => RespOk x idx (ops.getD k zTOp) m ∧ RespsOk x idx ops (k + 1) ms
end

theorem resL_append (x : InM) (idx : Int) (ops : List TOp) :
    ∀ (k : Nat) (l : List OpRespM) (m : OpRespM),
      resL x idx ops k (l ++ [m]) = resL x idx ops k l ++ resOneL x idx (ops.getD (k + l.length) zTOp) m
  | k, [], m => by simp [resL]
  | k, a :: l, m => by
    have ih := resL_append x idx ops (k + 1) l m
    simp only [List.cons_append, resL, ih, List.length_cons, List.append_assoc]
    rw [show k + 1 + l.length = k + (l.length + 1) by omega]

theorem resL_take_succ (x : InM) (idx : Int) (ops : List TOp) (ms : List OpRespM) (i : Nat)
    (m : OpRespM) (h : ms[i]? = some m) :
    resL x idx ops 0 (ms.take (i + 1)) = resL x idx ops 0 (ms.take i) ++ resOneL x idx (ops.getD i zTOp) m := by
  rw [List.take_add_one, h, Option.toList_some, resL_append]
  have : (ms.take i).length = i := by
    rw [List.length_take]; have := (List.getElem?_eq_some_iff.1 h).1; omega
  rw [this, Nat.zero_add]

theorem respsOk_at (x : InM) (idx : Int) (ops : List TOp) :
    ∀ (k : Nat) (ms : List OpRespM), RespsOk x idx ops k ms →
      ∀ i m, ms[i]? = some m → RespOk x idx (ops.getD (k + i) zTOp) m
  | k, [], _, i, m, h => by simp at h
  | k, a :: ms, ⟨h1, h2⟩, 0, m, h => by simp at h; subst h; simpa using h1
  | k, a :: ms, ⟨h1, h2⟩, i + 1, m, h => by
    have := respsOk_at x idx ops (k + 1) ms h2 i m (by simpa using h)
    rw [show k + (i + 1) = k + 1 + i by omega]; exact this

theorem sizeOf_txn_lt (ms : List OpRespM) (i : Nat) (rev : w64) (ok : Bool) (rs : List OpRespM)
    (h : ms[i]? = some (.txn rev ok rs)) : sizeOf rs < sizeOf ms := by
  have hm : OpRespM.txn rev ok rs ∈ ms := List.mem_of_getElem? h
  have h1 := List.sizeOf_lt_of_mem hm
  simp only [OpRespM.txn.sizeOf_spec] at h1
  omega

theorem resOneL_put (x : InM) (idx : Int) (op : TOp) (mr : OpRespM) (h : op.Kind' = W64 1) :
    resOneL x idx op mr = [zRes (W64 1)] := by
  cases mr <;> simp only [resOneL, if_pos h]

theorem resOneL_del (x : InM) (idx : Int) (op : TOp) (rev n : w64) (prevs : List EtcdKv)
    (h : op.Kind' = W64 2) : resOneL x idx op (.delete rev n prevs) = [{ zRes (W64 2) with n := n }] := by
  have a : (W64 2 : w64) ≠ W64 1 := by decide
  simp only [resOneL, h, a, ↓reduceIte]

theorem resOneL_range (x : InM) (idx : Int) (op : TOp) (rev : w64) (kvs : List EtcdKv) (more : Bool)
    (count : w64) (h : op.Kind' = W64 0) : resOneL x idx op (.range rev kvs more count) =
      [{ zRes (W64 0) with kvs := kvs.map kvOfE, count := count, more := more }] := by
  have a : (W64 0 : w64) ≠ W64 1 := by decide
  have b : (W64 0 : w64) ≠ W64 2 := by decide
  simp only [resOneL, h, a, b, ↓reduceIte]

theorem resOneL_txn (x : InM) (idx : Int) (op : TOp) (rev : w64) (ok : Bool) (rs : List OpRespM)
    (h1 : op.Kind' ≠ W64 1) (h2 : op.Kind' ≠ W64 2) (h0 : op.Kind' ≠ W64 0) :
    resOneL x idx op (.txn rev ok rs) = { zRes (W64 3) with ok := ok } ::
      txnResL x (nodeTxL x idx (sint.Z op.Sub')) ok rs := by
  simp only [resOneL, if_neg h1, if_neg h2, if_neg h0, txnResL]

theorem respOk_del (x : InM) (idx : Int) (op : TOp) (mr : OpRespM) (h : op.Kind' = W64 2)
    (hr : RespOk x idx op mr) : ∃ rev n prevs, mr = .delete rev n prevs := by
  cases mr with
  | delete a b c => exact ⟨a, b, c, rfl⟩
  | range => simp only [RespOk, h] at hr; exact absurd hr (by decide)
  | put => simp only [RespOk, h] at hr; exact absurd hr (by decide)
  | txn _ _ _ => simp only [RespOk, h] at hr; rcases hr with hr | ⟨-, hr, -⟩
                 · exact absurd hr (by decide)
                 · exact absurd rfl hr

theorem respOk_range (x : InM) (idx : Int) (op : TOp) (mr : OpRespM) (h : op.Kind' = W64 0)
    (hr : RespOk x idx op mr) : ∃ rev kvs more count, mr = .range rev kvs more count := by
  cases mr with
  | range a b c d => exact ⟨a, b, c, d, rfl⟩
  | delete => simp only [RespOk, h] at hr; exact absurd hr (by decide)
  | put => simp only [RespOk, h] at hr; exact absurd hr (by decide)
  | txn _ _ _ => simp only [RespOk, h] at hr; rcases hr with hr | ⟨hr, -, -⟩
                 · exact absurd hr (by decide)
                 · exact absurd rfl hr

theorem respOk_txn (x : InM) (idx : Int) (op : TOp) (mr : OpRespM)
    (h1 : op.Kind' ≠ W64 1) (h2 : op.Kind' ≠ W64 2) (h0 : op.Kind' ≠ W64 0)
    (hr : RespOk x idx op mr) : ∃ rev ok rs, mr = .txn rev ok rs ∧
      RespsOk x (nodeTxL x idx (sint.Z op.Sub')).idx (branchL (nodeTxL x idx (sint.Z op.Sub')) ok) 0 rs := by
  cases mr with
  | txn a b c =>
    simp only [RespOk] at hr
    rcases hr with hr | ⟨-, -, hr⟩
    · exact absurd hr h1
    · exact ⟨a, b, c, rfl, hr⟩
  | range => simp only [RespOk] at hr; rcases hr with hr | hr
             · exact absurd hr h0
             · exact absurd hr h1
  | delete => simp only [RespOk] at hr; rcases hr with hr | hr
              · exact absurd hr h2
              · exact absurd hr h1
  | put => simp only [RespOk] at hr; exact absurd hr h1

end pure

section lits
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- A result literal of kind `k` with only `N` set holds `{ zRes k with n }` (its key-values the nil slice). -/
theorem tresLit_n (k n : w64) :
    ⊢ tresOwn (GF := GF) { Kind' := k, N' := n, Ok' := false, KVs' := slice.nil, Count' := 0, More' := false }
      { zRes k with n := n } := by
  iunfold tresOwn
  isplit
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [zRes]; iapply ownSlice_nil

theorem tresLit_zero (k : w64) :
    ⊢ tresOwn (GF := GF) { Kind' := k, N' := 0, Ok' := false, KVs' := slice.nil, Count' := 0, More' := false }
      (zRes k) := tresLit_n k (W64 0)

theorem tresLit_range (out : GoSlice) (cnt : w64) (mr : Bool) (kvs : List KV) :
    out ↦*□ kvs ⊢ tresOwn (GF := GF)
      { Kind' := W64 0, N' := 0, Ok' := false, KVs' := out, Count' := cnt, More' := mr }
      { zRes (W64 0) with kvs := kvs, count := cnt, more := mr } := by
  iintro #H
  iunfold tresOwn
  isplit
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · iexact H

theorem tresLit_txn (ok : Bool) :
    ⊢ tresOwn (GF := GF) { Kind' := W64 3, N' := 0, Ok' := ok, KVs' := slice.nil, Count' := 0, More' := false }
      { zRes (W64 3) with ok := ok } := by
  iunfold tresOwn
  isplit
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [zRes]; iapply ownSlice_nil

end lits

section iprop
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The responses' messages, by index. -/
theorem opRespsMsg_getElem (ps : List Loc) (ms : List OpRespM) :
    opRespsMsg (GF := GF) ps ms ⊢
      ⌜ps.length = ms.length⌝ ∗ □ ∀ (k : Nat) (p : Loc) (m : OpRespM), ⌜ps[k]? = some p⌝ -∗
        ⌜ms[k]? = some m⌝ -∗ opRespMsg p m := by
  induction ps generalizing ms with
  | nil =>
    cases ms with
    | nil =>
      iintro -
      isplitr
      · ipureintro; rfl
      imodintro
      iintro %k %p %m %Hp
      simp at Hp
    | cons m ms =>
      unfold opRespsMsg
      iintro %H
      exact H.elim
  | cons p ps ih =>
    cases ms with
    | nil =>
      unfold opRespsMsg
      iintro %H
      exact H.elim
    | cons m ms =>
      show opRespMsg p m ∗ opRespsMsg ps ms ⊢ _
      iintro ⟨#Hp, Hr⟩
      ihave ⟨%Hl, #Hall⟩ := ih ms $$ Hr
      isplitr
      · ipureintro; simp [Hl]
      imodintro
      iintro %k %p' %m' %Hp' %Hm'
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at Hp' Hm'
        subst Hp' Hm'
        iexact Hp
      | succ k =>
        simp only [List.getElem?_cons_succ] at Hp' Hm'
        iapply Hall $$ %k %p' %m' %Hp' %Hm'

end iprop

end etcd_txnlin
end EtcdGrove
end Perennial
