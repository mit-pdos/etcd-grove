/-
Lean-first (no Rocq counterpart).

# What the `unprefix…Response` specs are written in (#100, 2026-12-19)

- `OpRespM.keysGe n r`: every key of the transaction operation response `r` (nested transactions' included) is
  at least `n` bytes long, so that `Key[len(kv.pfx):]` does not panic (`unprefixTxnResponse`'s premise).
- `OpRespM.size`: the number of responses in `r`, nested ones included (the measure of
  `unprefixTxnResponse`'s recursion).
- `prevKvK pk prev`: a put response's `PrevKv` pointer `pk` holds `prev`, its `Key` owned (the `match` of
  `putRespMsgK` and `opRespMsgK`'s `.put`).
- `opRespsMsgK` is the big separating conjunction of `opRespMsgK` (`opRespsMsgK_bigSep`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.namespace.KVView

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 client

mutual
/-- **Every key of the response `r` is at least `n` bytes long** (nested transactions' too). -/
def OpRespM.keysGe (n : Nat) : OpRespM → Prop
  | .range _ kvs _ _ => ∀ v ∈ kvs, n ≤ v.key.length
  | .put _ prev => ∀ v ∈ prev, n ≤ v.key.length
  | .delete _ _ prevs => ∀ v ∈ prevs, n ≤ v.key.length
  | .txn _ _ rs => OpRespM.keysGeL n rs
/-- `OpRespM.keysGe` of each response. -/
def OpRespM.keysGeL (n : Nat) : List OpRespM → Prop
  | [] => True
  | r :: rs => OpRespM.keysGe n r ∧ OpRespM.keysGeL n rs
end

mutual
/-- The number of responses in `r`, nested ones included. -/
def OpRespM.size : OpRespM → Nat
  | .range _ _ _ _ => 1
  | .put _ _ => 1
  | .delete _ _ _ => 1
  | .txn _ _ rs => OpRespM.sizeL rs + 1
/-- `OpRespM.size` summed. -/
def OpRespM.sizeL : List OpRespM → Nat
  | [] => 0
  | r :: rs => OpRespM.size r + OpRespM.sizeL rs
end

theorem OpRespM.unpfxL_eq_map (n : Nat) : ∀ rs : List OpRespM,
    OpRespM.unpfxL n rs = rs.map (OpRespM.unpfx n)
  | [] => by simp [OpRespM.unpfxL]
  | r :: rs => by simp [OpRespM.unpfxL, OpRespM.unpfxL_eq_map n rs]

theorem OpRespM.keysGeL_iff (n : Nat) : ∀ rs : List OpRespM,
    OpRespM.keysGeL n rs ↔ ∀ r ∈ rs, OpRespM.keysGe n r
  | [] => by simp [OpRespM.keysGeL]
  | r :: rs => by simp [OpRespM.keysGeL, OpRespM.keysGeL_iff n rs]

theorem OpRespM.size_le_sizeL : ∀ (rs : List OpRespM) (r : OpRespM), r ∈ rs →
    OpRespM.size r ≤ OpRespM.sizeL rs
  | [], _, h => by simp at h
  | x :: rs, r, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp [OpRespM.sizeL]
    · have := OpRespM.size_le_sizeL rs r h
      simp [OpRespM.sizeL]; omega

section tys
variable [GooseExts] [go_gctx : GoGlobalContext]

theorem respOp_ty_ne :
    go.GoType.PointerType etcdserverpb.ResponseOp_ResponsePut.ty ≠
      go.GoType.PointerType etcdserverpb.ResponseOp_ResponseRange.ty ∧
    go.GoType.PointerType etcdserverpb.ResponseOp_ResponseDeleteRange.ty ≠
      go.GoType.PointerType etcdserverpb.ResponseOp_ResponseRange.ty ∧
    go.GoType.PointerType etcdserverpb.ResponseOp_ResponseDeleteRange.ty ≠
      go.GoType.PointerType etcdserverpb.ResponseOp_ResponsePut.ty ∧
    go.GoType.PointerType etcdserverpb.ResponseOp_ResponseTxn.ty ≠
      go.GoType.PointerType etcdserverpb.ResponseOp_ResponseRange.ty ∧
    go.GoType.PointerType etcdserverpb.ResponseOp_ResponseTxn.ty ≠
      go.GoType.PointerType etcdserverpb.ResponseOp_ResponsePut.ty ∧
    go.GoType.PointerType etcdserverpb.ResponseOp_ResponseTxn.ty ≠
      go.GoType.PointerType etcdserverpb.ResponseOp_ResponseDeleteRange.ty := by
  unfold etcdserverpb.ResponseOp_ResponsePut.ty etcdserverpb.ResponseOp_ResponseRange.ty
    etcdserverpb.ResponseOp_ResponseDeleteRange.ty etcdserverpb.ResponseOp_ResponseTxn.ty
  simp

end tys

/-- The loop's list after `j` iterations: the first `j` key-values unprefixed. -/
abbrev unpfxUpTo (n j : Nat) (vs : List EtcdKv) : List EtcdKv :=
  (vs.take j).map (EtcdKv.unpfx n) ++ vs.drop j

theorem unpfxUpTo_get (n j : Nat) (vs : List EtcdKv) (hj : j < vs.length) :
    (unpfxUpTo n j vs)[j]? = vs[j]? := by
  unfold unpfxUpTo
  rw [List.getElem?_append_right (by simp; omega)]
  simp [Nat.min_eq_left (Nat.le_of_lt hj)]

theorem unpfxUpTo_set (n j : Nat) (vs : List EtcdKv) (v : EtcdKv) (hv : vs[j]? = some v) :
    (unpfxUpTo n j vs).set j (v.unpfx n) = unpfxUpTo n (j + 1) vs := by
  obtain ⟨hj, hjv⟩ := List.getElem?_eq_some_iff.1 hv
  unfold unpfxUpTo
  rw [List.take_add_one, List.getElem?_eq_getElem hj, hjv, Option.toList_some, List.map_append,
    List.map_singleton, List.drop_eq_getElem_cons hj, hjv, List.set_append_right _ _ (by simp; omega)]
  simp [Nat.min_eq_left (Nat.le_of_lt hj)]

theorem unpfxUpTo_all (n : Nat) (vs : List EtcdKv) : unpfxUpTo n vs.length vs = vs.map (EtcdKv.unpfx n) := by
  simp [unpfxUpTo]

/-- The list after `j` steps of a loop that maps `f` over it in place. -/
abbrev mapUpTo {α : Type} (f : α → α) (j : Nat) (vs : List α) : List α :=
  (vs.take j).map f ++ vs.drop j

theorem mapUpTo_get {α : Type} (f : α → α) (j : Nat) (vs : List α) (hj : j < vs.length) :
    (mapUpTo f j vs)[j]? = vs[j]? := by
  unfold mapUpTo
  rw [List.getElem?_append_right (by simp; omega)]
  simp [Nat.min_eq_left (Nat.le_of_lt hj)]

theorem mapUpTo_set {α : Type} (f : α → α) (j : Nat) (vs : List α) (v : α) (hv : vs[j]? = some v) :
    (mapUpTo f j vs).set j (f v) = mapUpTo f (j + 1) vs := by
  obtain ⟨hj, hjv⟩ := List.getElem?_eq_some_iff.1 hv
  unfold mapUpTo
  rw [List.take_add_one, List.getElem?_eq_getElem hj, hjv, Option.toList_some, List.map_append,
    List.map_singleton, List.drop_eq_getElem_cons hj, hjv, List.set_append_right _ _ (by simp; omega)]
  simp [Nat.min_eq_left (Nat.le_of_lt hj)]

theorem mapUpTo_all {α : Type} (f : α → α) (vs : List α) : mapUpTo f vs.length vs = vs.map f := by
  simp [mapUpTo]

namespace client

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A put response's `PrevKv` pointer `pk` holds `prev`**, its `Key` field owned (`nil` for none). -/
def prevKvK (pk : Loc) : Option EtcdKv → IProp GF
  | none => iprop(⌜pk = null⌝)
  | some v => iprop(⌜pk ≠ null⌝ ∗ kvIsK pk v)

open Iris.ProofMode in
theorem opRespsMsgK_bigSep : ∀ (ps : List Loc) (ms : List OpRespM),
    opRespsMsgK (GF := GF) ps ms ⊣⊢ [∗list] p;m ∈ ps;ms, opRespMsgK p m
  | [], [] => by
    unfold opRespsMsgK
    exact true_emp.trans BigSepL2.bigSepL2_nil.symm
  | p :: ps, m :: ms => by
    unfold opRespsMsgK
    exact (sep_congr .rfl (opRespsMsgK_bigSep ps ms)).trans (BigSepL2.bigSepL2_cons (Φ := fun _ p m => opRespMsgK (GF := GF) p m)).symm
  | [], _ :: _ => by
    unfold opRespsMsgK
    constructor
    · iintro H; iexfalso; iexact H
    · iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
  | _ :: _, [] => by
    unfold opRespsMsgK
    constructor
    · iintro H; iexfalso; iexact H
    · iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl

end defs

end client

end EtcdGrove
end Perennial
