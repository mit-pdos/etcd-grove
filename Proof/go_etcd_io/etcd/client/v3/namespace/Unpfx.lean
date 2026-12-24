/-
Lean-first (no Rocq counterpart).

# What the `unprefix…Response` specs are written in (#100, 2026-12-19)

- `OpRespM.keysGe n r`: every key of the transaction operation response `r` (nested transactions' included) is
  at least `n` bytes long, so that `Key[len(kv.pfx):]` does not panic (`unprefixTxnResponse`'s premise).
- `OpRespM.size`: the number of responses in `r`, nested ones included (the measure of
  `unprefixTxnResponse`'s recursion).
- `prevKvK pk prev`: a put response's `PrevKv` pointer `pk` holds `prev`, its `Key` owned (the `match` of
  `putRespMsgK` and `opRespMsgK`'s `.put`).
- `kvKeyOwn p key`: the `Key` field of the key-value `p`, owned, with its bytes and spare capacity: all that
  `unprefixGetResponse` needs of a key-value. `kvsIsK_keys` and `kvsIsO_keys` lend the keys of a reply's
  key-values and take them back unprefixed.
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

/-- **The `Key` field of the `*mvccpb.KeyValue` `p`, owned, holds `key`**: the bytes read-only, the slice's spare
capacity owned. -/
def kvKeyOwn (p : Loc) (key : GoString) : IProp GF :=
  iprop(∃ keySl : GoSlice, structFieldRef mvccpb.KeyValue go!"Key" p ↦ keySl ∗ keySl ↦*□ key ∗
    ownSliceCap w8 keySl (DFrac.own 1))

/-- The `Key` fields of the key-values `ps` hold, in order, `keys`. -/
def kvsKeyOwn (ps : List Loc) (keys : List GoString) : IProp GF :=
  iprop([∗list] p;k ∈ ps;keys, kvKeyOwn p k)

section keys
open Iris.ProofMode

theorem kvIsK_key (n : Nat) (p : Loc) (v : EtcdKv) :
    kvIsK (GF := GF) p v ⊢ kvKeyOwn p v.key ∗ (kvKeyOwn p (v.key.drop n) -∗ kvIsK p (v.unpfx n)) := by
  unfold kvIsK kvKeyOwn
  iintro ⟨%ks, %vs, Hk, #Hks, Hcap, #Hc, #Hm, #Hv, #Hva, #Hvs, #Hl, %Hn⟩
  isplitl [Hk Hcap]
  · iexists ks; iframe Hk Hks Hcap
  iintro ⟨%ks', Hk, #Hks', Hcap⟩
  iexists ks', vs
  simp only [EtcdKv.unpfx]
  iframe Hk Hks' Hcap Hc Hm Hv Hva Hvs Hl
  ipureintro; exact Hn

theorem kvIsO_key (n : Nat) (p : Loc) (v : EtcdKv) :
    kvIsO (GF := GF) p v ⊢ kvKeyOwn p v.key ∗ (kvKeyOwn p (v.key.drop n) -∗ kvIsO p (v.unpfx n)) := by
  unfold kvIsO kvKeyOwn
  iintro ⟨%ks, %vs, Hk, #Hks, Hcap, Hc, Hm, Hv, Hva, #Hvs, Hl, %Hn⟩
  isplitl [Hk Hcap]
  · iexists ks; iframe Hk Hks Hcap
  iintro ⟨%ks', Hk, #Hks', Hcap⟩
  iexists ks', vs
  simp only [EtcdKv.unpfx]
  iframe Hk Hks' Hcap Hc Hm Hv Hva Hvs Hl
  ipureintro; exact Hn

/-- Key-values that each lend their key lend all their keys. -/
theorem kvs_keys (K : Loc → EtcdKv → IProp GF) (n : Nat)
    (hK : ∀ p v, K p v ⊢ kvKeyOwn p v.key ∗ (kvKeyOwn p (v.key.drop n) -∗ K p (v.unpfx n))) :
    ∀ (ps : List Loc) (kvs : List EtcdKv),
    ([∗list] p;v ∈ ps;kvs, K p v) ⊢ kvsKeyOwn ps (kvs.map EtcdKv.key) ∗
      (kvsKeyOwn ps ((kvs.map EtcdKv.key).map (List.drop n)) -∗
        [∗list] p;v ∈ ps;kvs.map (EtcdKv.unpfx n), K p v)
  | [], [] => by
    unfold kvsKeyOwn
    simp only [List.map_nil]
    iintro H
    isplitl [H]
    · iapply BigSepL2.bigSepL2_nil.2; itrivial
    iintro -
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  | p :: ps, v :: vs => by
    iintro ⟨H, Hs⟩
    ihave ⟨Hk, Hb⟩ := hK p v $$ H
    ihave ⟨Hks, Hbs⟩ := kvs_keys K n hK ps vs $$ Hs
    iunfold kvsKeyOwn at Hks
    iunfold kvsKeyOwn at Hbs
    unfold kvsKeyOwn
    simp only [List.map_cons]
    isplitl [Hk Hks]
    · iapply BigSepL2.bigSepL2_cons.2
      iframe Hk Hks
    iintro ⟨Hk, Hks⟩
    iapply BigSepL2.bigSepL2_cons.2
    isplitl [Hk Hb]
    · iapply Hb $$ Hk
    iapply Hbs $$ Hks
  | [], _ :: _ => by iintro H; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
  | _ :: _, [] => by iintro H; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl

theorem kvsIsK_keys (n : Nat) (ps : List Loc) (kvs : List EtcdKv) :
    kvsIsK (GF := GF) ps kvs ⊢ kvsKeyOwn ps (kvs.map EtcdKv.key) ∗
      (kvsKeyOwn ps ((kvs.map EtcdKv.key).map (List.drop n)) -∗ kvsIsK ps (kvs.map (EtcdKv.unpfx n))) :=
  kvs_keys kvIsK n (kvIsK_key n) ps kvs

theorem kvsIsO_keys (n : Nat) (ps : List Loc) (kvs : List EtcdKv) :
    kvsIsO (GF := GF) ps kvs ⊢ kvsKeyOwn ps (kvs.map EtcdKv.key) ∗
      (kvsKeyOwn ps ((kvs.map EtcdKv.key).map (List.drop n)) -∗ kvsIsO ps (kvs.map (EtcdKv.unpfx n))) :=
  kvs_keys kvIsO n (kvIsO_key n) ps kvs

end keys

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
