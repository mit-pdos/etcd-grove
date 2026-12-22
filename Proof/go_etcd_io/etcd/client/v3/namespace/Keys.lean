/-
Lean-first (no Rocq counterpart).

# The keys of a prefixed request's reply (#100, 2026-12-19)

The wrapper strips `len(pfx)` bytes off every key a reply holds (`unprefix…Response`); its specs take that every
such key is that long (`q.length ≤ v.key.length`). The reply of a request under the prefix `P` (`o.pfx P`) holds
keys of its range only, and these have the prefix `P` (`client/v3/RangeKeys.lean`'s `keyRangeUnder_pfx`): a
range's (`rangeStOk_keys`), a put's previous key-value (`putStOk_keys`), a delete's (`delStOk_keys`). An inner
view at `p` strips `p`, so the outer wrapper's `q` is left (`unpfx_keysGe`); and the two strips compose
(`…RespM.unpfx_unpfx`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.namespace.KVViewLaws
public import Proof.go_etcd_io.etcd.client.v3.RangeKeys
public import Proof.go_etcd_io.etcd.client.v3.namespace.Unpfx

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

/-! ## Pure -/

/-- **The keys of a prefixed operation's range have the prefix**. -/
theorem keyRangeUnder_opPfx (P : GoString) (o : OpFull) :
    KeyRangeUnder P (o.pfx P).key (o.pfx P).base.rangeEnd :=
  keyRangeUnder_pfx P o.key o.base.rangeEnd

/-- A key with the prefix `p ++ q`, stripped of `p`, is at least `q` long. -/
theorem unpfx_keysGe (p q : GoString) (v : EtcdKv) (h : (p ++ q) <+: v.key) :
    q.length ≤ (v.unpfx p.length).key.length := by
  obtain ⟨t, ht⟩ := h
  simp only [EtcdKv.unpfx, ← ht, List.length_drop, List.length_append]
  omega

theorem EtcdKv.unpfx_unpfx (a b : Nat) (v : EtcdKv) : (v.unpfx a).unpfx b = v.unpfx (a + b) := by
  simp [EtcdKv.unpfx, List.drop_drop]

theorem EtcdKv.map_unpfx_unpfx (a b : Nat) (vs : List EtcdKv) :
    (vs.map (EtcdKv.unpfx a)).map (EtcdKv.unpfx b) = vs.map (EtcdKv.unpfx (a + b)) := by
  simp [List.map_map, Function.comp_def, EtcdKv.unpfx_unpfx]

theorem RangeRespM.unpfx_unpfx (a b : Nat) (m : RangeRespM) :
    (m.unpfx a).unpfx b = m.unpfx (a + b) := by
  simp [RangeRespM.unpfx, EtcdKv.unpfx_unpfx]

theorem PutRespM.unpfx_unpfx (a b : Nat) (m : PutRespM) : (m.unpfx a).unpfx b = m.unpfx (a + b) := by
  cases m; simp [PutRespM.unpfx, Option.map_map, Function.comp_def, EtcdKv.unpfx_unpfx]

theorem DelRespM.unpfx_unpfx (a b : Nat) (m : DelRespM) : (m.unpfx a).unpfx b = m.unpfx (a + b) := by
  simp [DelRespM.unpfx, EtcdKv.unpfx_unpfx]

/-- The keys of `vs`, each with the prefix `p ++ q`, stripped of `p`, are at least `q` long. -/
theorem map_unpfx_keysGe (p q : GoString) (vs : List EtcdKv) (h : ∀ v ∈ vs, (p ++ q) <+: v.key) :
    ∀ v ∈ vs.map (EtcdKv.unpfx p.length), q.length ≤ v.key.length := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
  exact unpfx_keysGe p q w (h w hw)

/-! ## The replies' keys -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem RangeRespM.unpfx_kvs (n : Nat) (m : RangeRespM) : (m.unpfx n).kvs = m.kvs.map (EtcdKv.unpfx n) := rfl
theorem PutRespM.unpfx_prev (n : Nat) (m : PutRespM) : (m.unpfx n).prev = m.prev.map (EtcdKv.unpfx n) := rfl
theorem DelRespM.unpfx_prevs (n : Nat) (m : DelRespM) : (m.unpfx n).prevs = m.prevs.map (EtcdKv.unpfx n) := rfl
theorem PutRespM.unpfx_hdr (n : Nat) (m : PutRespM) : (m.unpfx n).hdr = m.hdr := rfl
theorem DelRespM.unpfx_hdr (n : Nat) (m : DelRespM) : (m.unpfx n).hdr = m.hdr := rfl
theorem DelRespM.unpfx_deleted (n : Nat) (m : DelRespM) : (m.unpfx n).deleted = m.deleted := rfl

/-- The stripped keys change nothing of a range reply's header and counts. -/
theorem rangeRespRecv_unpfx (l : Loc) (n : Nat) (m : RangeRespM) :
    rangeRespRecv (GF := GF) l (m.unpfx n) = rangeRespRecv l m := rfl

/-- A put reply's previous key-value as `unprefixPutResponse`'s spec takes it (`prevKvK`). -/
theorem putRespMsgK_eq (l : Loc) (m : PutRespM) :
    putRespMsgK (GF := GF) l m = iprop(⌜l ≠ null⌝ ∗ ∃ h pk : Loc,
      structFieldRef etcdserverpb.PutResponse go!"Header" l ↦□ h ∗ hdrFull h m.hdr ∗
      structFieldRef etcdserverpb.PutResponse go!"PrevKv" l ↦□ pk ∗ prevKvK pk m.prev) := by
  obtain ⟨hdr, prev⟩ := m
  cases prev <;> rfl

/-- **A prefixed range's reply holds keys with the prefix**. -/
theorem rangeStOk_keys (γ : KVNames) (P : GoString) (o : OpFull) (Q : KVState → IProp GF) (m : RangeRespM) :
    rangeStOk γ (rangeWireOf (o.pfx P)) Q m ⊢
      rangeStOk γ (rangeWireOf (o.pfx P)) Q m ∗ ⌜∀ v ∈ m.kvs, P <+: v.key⌝ := by
  iintro H
  iunfold rangeStOk at H
  icases H with ⟨%σ, HQ, %h⟩
  isplitl
  · iunfold rangeStOk
    iexists σ
    isplitl [HQ]
    · iexact HQ
    ipureintro; exact h
  ipureintro
  intro v hv
  have hk := srvRangeOk_keys _ _ _ _ h.2.1 v hv
  exact keyRangeUnder_opPfx P o v.key hk

/-- **A prefixed put's reply's previous key-value has the prefix**. -/
theorem putStOk_keys (γ : KVNames) (P : GoString) (o : OpFull) (Q : KVState → IProp GF) (m : PutRespM) :
    putStOk γ (putWireOf (o.pfx P)) Q m ⊢
      putStOk γ (putWireOf (o.pfx P)) Q m ∗ ⌜∀ v ∈ m.prev, P <+: v.key⌝ := by
  iintro H
  iunfold putStOk at H
  icases H with ⟨%σ, HQ, %h, Hlb⟩
  isplitl
  · iunfold putStOk
    iexists σ
    isplitl [HQ]
    · iexact HQ
    isplitr
    · ipureintro; exact h
    iexact Hlb
  ipureintro
  intro v hv
  rw [h.2.1] at hv
  split at hv
  · simp only [Option.mem_def, Option.map_eq_some_iff] at hv
    obtain ⟨r, -, rfl⟩ := hv
    exact List.prefix_append P o.key
  · simp at hv

/-- **A prefixed delete's reply's previous key-values have the prefix**. -/
theorem delStOk_keys (P : GoString) (o : OpFull) (Q : KVState → IProp GF) (m : DelRespM) :
    delStOk (deleteWireOf (o.pfx P)) Q m ⊢
      delStOk (deleteWireOf (o.pfx P)) Q m ∗ ⌜∀ v ∈ m.prevs, P <+: v.key⌝ := by
  iintro H
  iunfold delStOk at H
  icases H with ⟨%σ, HQ, %h⟩
  isplitl
  · iunfold delStOk
    iexists σ
    isplitl [HQ]
    · iexact HQ
    ipureintro; exact h
  ipureintro
  intro v hv
  rw [h.2.1] at hv
  split at hv
  · have hk := (List.mem_filter.1 hv).2
    exact keyRangeUnder_opPfx P o v.key hk
  · simp at hv

/-- **A `Do`'s operation is a range, a put or a delete** (`doRunOk`), the update kept. -/
theorem doRunOk_t (γ : KVNames) (wl : Option KVWl) (dup : Bool) (o : OpFull) (Q : KVState → IProp GF) :
    doRunOk γ wl dup o Q ⊢ ⌜o.t = W64 1 ∨ o.t = W64 2 ∨ o.t = W64 3⌝ ∗ doRunOk γ wl dup o Q := by
  unfold doRunOk
  iintro (⟨%h, H⟩ | ⟨%h, H⟩ | ⟨%h, H⟩)
  · isplitr
    · ipureintro; exact .inl h
    ileft; isplitr
    · ipureintro; exact h
    iexact H
  · isplitr
    · ipureintro; exact .inr (.inl h.1)
    iright; ileft; isplitr
    · ipureintro; exact h
    iexact H
  · isplitr
    · ipureintro; exact .inr (.inr h.1)
    iright; iright; isplitr
    · ipureintro; exact h
    iexact H

end defs

end EtcdGrove
end Perennial
