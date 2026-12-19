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

/-- **A prefixed range's reply holds keys with the prefix**. -/
theorem rangeStOk_keys (P : GoString) (o : OpFull) (Q : KVState → IProp GF) (m : RangeRespM) :
    rangeStOk (rangeWireOf (o.pfx P)) Q m ⊢ ⌜∀ v ∈ m.kvs, P <+: v.key⌝ := by
  iintro H
  iunfold rangeStOk at H
  icases H with ⟨%σ, -, %h⟩
  ipureintro
  intro v hv
  have hk := srvRangeOk_keys _ _ _ _ h.2.1 v hv
  exact keyRangeUnder_opPfx P o v.key hk

/-- **A prefixed put's reply's previous key-value has the prefix**. -/
theorem putStOk_keys (γ : KVNames) (P : GoString) (o : OpFull) (Q : KVState → IProp GF) (m : PutRespM) :
    putStOk γ (putWireOf (o.pfx P)) Q m ⊢ ⌜∀ v ∈ m.prev, P <+: v.key⌝ := by
  iintro H
  iunfold putStOk at H
  icases H with ⟨%σ, -, %h, -⟩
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
    delStOk (deleteWireOf (o.pfx P)) Q m ⊢ ⌜∀ v ∈ m.prevs, P <+: v.key⌝ := by
  iintro H
  iunfold delStOk at H
  icases H with ⟨%σ, -, %h⟩
  ipureintro
  intro v hv
  rw [h.2.1] at hv
  split at hv
  · have hk := (List.mem_filter.1 hv).2
    exact keyRangeUnder_opPfx P o v.key hk
  · simp at hv

end defs

end EtcdGrove
end Perennial
