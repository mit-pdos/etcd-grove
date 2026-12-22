/- Lean-first (no Rocq counterpart).

# The namespace wrapper's replies, read at the view (etcd-grove#100, 2026-12-19)

A request through the wrapper is the caller's prefixed (`OpFull.pfx`); its reply is the server's at the raw
state `σ`, the keys then stripped (`…RespM.unpfx`). When `σ` is a view `σv`'s store under the prefix
(`ViewOf`), the stripped reply is the one the caller's own request gets at `σv`: a range's selection
(`srvRangeOk_pfx`, `srvCount_pfx`), a put's refusal (`putRefusedAt_pfx`), a delete's count
(`rangeIn_pfx`). The wire models commute with the prefix (`rangeWireOf_pfx`, `putWireOf_pfx`,
`deleteWireOf_pfx`), and a small request stays within a gRPC message once prefixed by `nsPfx`
(`opSizeOk_ns_of_small`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsView
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NsKeys
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.RangeRefine

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open mvcc etcd_txnlin client github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section pure
variable [GooseExts]

/-! ## The wire models -/

theorem pfxEnd_eq_nil (p e : GoString) : pfxEnd p e = [] ↔ e = [] := by
  unfold pfxEnd
  by_cases h : e = []
  · simp [h]
  rw [if_neg h]
  by_cases h0 : e = [W8 0]
  · rw [if_pos h0]
    simp only [h, iff_false]
    exact concurrency.prefixRangeEnd_ne_nil p
  · rw [if_neg h0]
    simp [h]

theorem rangeWireOf_pfx (p : GoString) (o : OpFull) : rangeWireOf (o.pfx p) = (rangeWireOf o).pfx p := by
  simp only [rangeWireOf, txn.rangeOpOf, OpFull.pfx, sortOrderWire, sortTargetWire]
  congr 1
  simp [pfxEnd_eq_nil]

theorem deleteWireOf_pfx (p : GoString) (o : OpFull) :
    deleteWireOf (o.pfx p) = (deleteWireOf o).pfx p := by
  simp only [deleteWireOf, txn.deleteOpOf, OpFull.pfx]
  congr 1
  simp [pfxEnd_eq_nil]

theorem putWireOf_pfx (p : GoString) (o : OpFull) : putWireOf (o.pfx p) = (putWireOf o).pfx p := by
  simp only [putWireOf, txn.putOpOf, OpFull.pfx, OpFull.newOp, OpModel.zero]
  simp [pfxEnd]

/-! ## A range's reply -/

theorem takeLimit_map {α β : Type} (f : α → β) (lim : Option Nat) (l : List α) :
    takeLimit lim (l.map f) = (takeLimit lim l).map f := by
  cases lim <;> simp [takeLimit, List.map_take]

theorem kvRead_pk (p : GoString) (fast : Bool) (v : EtcdKv) :
    txn.kvRead fast (v.pk p) = (txn.kvRead fast v).pk p := by
  unfold txn.kvRead; cases fast <;> rfl

theorem srvPre_pfx (p : GoString) (hp : PfxGood p) (w : OpFull) (s : List EtcdKv) :
    txn.srvPre (w.pfx p) (s.map (EtcdKv.pk p)) = (txn.srvPre w s).map (EtcdKv.pk p) := by
  have hl : txn.rangeLimitOf (w.pfx p) = txn.rangeLimitOf w := rfl
  have hf : txn.fastKeysOnly (w.pfx p) = txn.fastKeysOnly w := rfl
  have hk : kvFilterOk (w.pfx p) = kvFilterOk w := rfl
  have hc : (w.pfx p).base.countOnly = w.base.countOnly := rfl
  unfold txn.srvPre
  rw [hl, hf, hk, hc, rangeIn_pfx p hp, takeLimit_map, List.map_map]
  split
  · rfl
  · have e : (txn.kvRead (txn.fastKeysOnly w) ∘ EtcdKv.pk p) =
        (EtcdKv.pk p ∘ txn.kvRead (txn.fastKeysOnly w)) := by
      funext v; exact kvRead_pk p _ v
    rw [e, ← List.map_map, List.filter_map]
    congr 1

theorem goStringLe_append_left_iff (p a b : GoString) :
    go.GoStringLe (p ++ a) (p ++ b) ↔ go.GoStringLe a b := by
  unfold go.GoStringLe
  rw [go.goStringLt_append_left_iff]
  simp

theorem kvLeBy_pk (p : GoString) (t : w64) (a b : EtcdKv) :
    kvLeBy t (a.pk p) (b.pk p) ↔ kvLeBy t a b := by
  unfold kvLeBy
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  exact goStringLe_append_left_iff p a.key b.key

theorem respKv_unpfx (w : OpFull) (n : Nat) (v : EtcdKv) :
    txn.respKv w (v.unpfx n) = (txn.respKv w v).unpfx n := by
  unfold txn.respKv; cases w.keysOnly <;> rfl

/-- **A prefixed range's reply, its keys stripped, is the range's at the view's store.** -/
theorem srvRangeOk_pfx (p : GoString) (hp : PfxGood p) (w : OpFull) (s kvs : List EtcdKv) (more : Bool)
    (h : txn.srvRangeOk (w.pfx p) (s.map (EtcdKv.pk p)) kvs more) :
    txn.srvRangeOk w s (kvs.map (EtcdKv.unpfx p.length)) more := by
  obtain ⟨l, ⟨hperm, hasc, hdesc, heq⟩, hmore, hkvs⟩ := h
  rw [srvPre_pfx p hp] at hperm heq
  have hmem : ∀ v ∈ l, p <+: v.key := by
    intro v hv
    exact keys_pk p _ v (hperm.mem_iff.1 hv)
  have hl : (l.map (EtcdKv.unpfx p.length)).map (EtcdKv.pk p) = l := map_pk_unpfx p l hmem
  have hpw : ∀ (R : EtcdKv → EtcdKv → Prop),
      (∀ a b, R (a.pk p) (b.pk p) ↔ R a b) → l.Pairwise R →
      (l.map (EtcdKv.unpfx p.length)).Pairwise R := by
    intro R hR hl'
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hl'
    intro a b ha hb hab
    rw [← hR, EtcdKv.pk_unpfx p a (hmem a ha), EtcdKv.pk_unpfx p b (hmem b hb)]
    exact hab
  refine ⟨l.map (EtcdKv.unpfx p.length), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have := hperm.map (EtcdKv.unpfx p.length)
    rwa [map_unpfx_pk] at this
  · intro he
    exact hpw _ (fun a b => kvLeBy_pk p _ a b) (hasc he)
  · intro he
    exact hpw (fun a b => kvLeBy w.sortTarget b a) (fun a b => kvLeBy_pk p _ b a) (hdesc he)
  · intro h1 h2
    rw [heq h1 h2, map_unpfx_pk]
  · rw [hmore]
    simp only [txn.srvMore, OpFull.pfx, List.length_map]
    exact decide_eq_decide.2 Iff.rfl
  · rw [hkvs]
    have hm : txn.srvMore (w.pfx p) l = txn.srvMore w (l.map (EtcdKv.unpfx p.length)) := by
      simp only [txn.srvMore, OpFull.pfx, List.length_map]
      exact decide_eq_decide.2 Iff.rfl
    have hr : txn.respKv (w.pfx p) = txn.respKv w := rfl
    unfold txn.srvTrunc
    rw [← hm, hr]
    have hc : ∀ l' : List EtcdKv, (l'.map (txn.respKv w)).map (EtcdKv.unpfx p.length) =
        (l'.map (EtcdKv.unpfx p.length)).map (txn.respKv w) := by
      intro l'
      simp only [List.map_map]
      congr 1
      funext v
      exact (respKv_unpfx w p.length v).symm
    split
    · rw [hc, List.map_take]
      rfl
    · exact hc l

theorem srvCount_pfx (p : GoString) (hp : PfxGood p) (w : OpFull) (s : List EtcdKv) (wt : Bool) :
    txn.srvCount (w.pfx p) (s.map (EtcdKv.pk p)) wt = txn.srvCount w s wt := by
  have hl : txn.rangeLimitOf (w.pfx p) = txn.rangeLimitOf w := rfl
  unfold txn.srvCount
  rw [hl, rangeIn_pfx p hp, List.length_map]
  rfl

/-! ## A put's refusal -/

theorem putRefusedAt_pfx {p : GoString} {σ σv : KVState} (h : ViewOf p σ σv) (w : OpFull) :
    putRefusedAt (w.pfx p) σ ↔ putRefusedAt w σv := by
  have hf : findKey (w.pfx p).key σ.kvs = (findKey w.key σv.kvs).map (EtcdKv.pk p) := by
    rw [h.1]; exact findKey_pk p w.key σv.kvs
  have hnp : txn.needsPrev (w.pfx p) = txn.needsPrev w := rfl
  unfold putRefusedAt
  rw [hf, hnp, Option.isNone_map]

/-! ## Sizes -/

theorem nsPfx_length : nsPfx.length = 3 := by decide

theorem pfxEnd_ns_length (e : GoString) : (pfxEnd nsPfx e).length ≤ 3 + e.length := by
  unfold pfxEnd
  split
  · simp
  split
  · rw [prefixRangeEnd_nsPfx]; simp [nsEnd]
  · simp [nsPfx_length]

/-- **A small request fits a gRPC message once prefixed by the namespace.** -/
theorem opSizeOk_ns_of_small (o : OpFull) (h : o.key.length + o.base.rangeEnd.length + o.val.length ≤ 1024) :
    opSizeOk (o.pfx nsPfx) := by
  have := pfxEnd_ns_length o.base.rangeEnd
  unfold opSizeOk
  simp only [OpFull.pfx, List.length_append, nsPfx_length]
  omega

/-! ## The calls' outputs at the view -/

theorem pfxGood_nsPfx : PfxGood nsPfx := pfxGood_ns

/-- The view of a store of lease-`0` key-values is one too (`lease-zero`, SCW 11: the view strips keys only). -/
theorem leaseZ_viewSt (σ : KVState) (hns : NsKeys σ) (hl : leaseZ σ.kvs) : leaseZ (viewSt nsPfx σ).kvs := by
  rw [viewSt_kvs nsPfx σ hns]
  intro v hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
  exact hl u hu

/-- The view's lookup of a key is the raw lookup of the prefixed key, stripped. -/
theorem findKey_ns_view (σ : KVState) (key : GoString) (hns : NsKeys σ) :
    (findKey (nsPfx ++ key) σ.kvs).map (EtcdKv.unpfx nsPfx.length) = findKey key (viewSt nsPfx σ).kvs := by
  have hv := viewOf_viewSt nsPfx σ hns
  rw [hv.1, findKey_pk, Option.map_map]
  rw [show (EtcdKv.unpfx nsPfx.length ∘ EtcdKv.pk nsPfx) = id from funext (EtcdKv.unpfx_pk nsPfx),
    Option.map_id]
  rfl

/-- The view's range of a delete is the raw range of the prefixed delete, stripped. -/
theorem rangeIn_ns_view (σ : KVState) (w : OpFull) (hns : NsKeys σ) :
    (rangeIn σ.kvs (w.pfx nsPfx)).map (EtcdKv.unpfx nsPfx.length) = rangeIn (viewSt nsPfx σ).kvs w := by
  have hv := viewOf_viewSt nsPfx σ hns
  rw [hv.1, rangeIn_pfx nsPfx pfxGood_nsPfx, List.map_map]
  rw [show (EtcdKv.unpfx nsPfx.length ∘ EtcdKv.pk nsPfx) = id from funext (EtcdKv.unpfx_pk nsPfx),
    List.map_id]

open Classical in
/-- **A put through the wrapper**: the model's output at the view is the raw state's put's, its previous
key-value (when `prev`) the raw one's, stripped. -/
theorem putIn_ns_out (σ : KVState) (key val : GoString) (ign : w64) (prev : Bool)
    (hign : 0 ≤ sint.Z ign ∧ sint.Z ign < 4) (hns : NsKeys σ) :
    (mrunL (putIn key val ign prev) (gstOf (viewSt nsPfx σ))).2.1 =
      if putRefusedAt (putWireOf ((opPutModel key val (putOptsM ign)).pfx nsPfx)) σ then failOutM (W64 1)
      else { zOut with rev := W64 ((σ.rev + 1 : Nat) : Int),
                       prev := (if prev then
                         (((findKey (nsPfx ++ key) σ.kvs).map (EtcdKv.unpfx nsPfx.length)).toList).map kvOfE
                         else []) } := by
  rw [mrunL_putIn _ _ _ _ _ hign, viewSt_rev, putWireOf_pfx,
    putRefusedAt_pfx (viewOf_viewSt nsPfx σ hns), prevOfL_putIn, findKey_ns_view σ key hns]

/-- **A delete through the wrapper**: the model's output at the view is the raw state's delete's, its
previous key-values (when `prev`) the raw ones', stripped. -/
theorem delIn_ns_out (σ : KVState) (key e : GoString) (prev : Bool) (hk : key ≠ []) (hns : NsKeys σ)
    (hlen : (viewSt nsPfx σ).kvs.length < 2 ^ 63) :
    (mrunL (delIn key e prev) (gstOf (viewSt nsPfx σ))).2.1 =
      { zOut with
        rev := W64 ((kvOpStep (.deleteRange (deleteWireOf ((opDeleteModel key (delOptsM e)).pfx nsPfx))) σ).rev
          : Int),
        n := W64 ((rangeIn σ.kvs (deleteWireOf ((opDeleteModel key (delOptsM e)).pfx nsPfx))).length : Int),
        prev := (if prev then ((rangeIn σ.kvs (deleteWireOf ((opDeleteModel key (delOptsM e)).pfx nsPfx))).map
          (EtcdKv.unpfx nsPfx.length)).map kvOfE else []) } := by
  have hv := viewOf_viewSt nsPfx σ hns
  rw [mrunL_delIn _ _ _ _ hk hlen, deleteWireOf_pfx]
  have hr := (viewOf_del pfxGood_nsPfx hv (delW key e)).2.1
  have hn : (rangeIn σ.kvs ((delW key e).pfx nsPfx)).length = (rangeIn (viewSt nsPfx σ).kvs (delW key e)).length := by
    rw [hv.1, rangeIn_pfx nsPfx pfxGood_nsPfx, List.length_map]
  have hp := rangeIn_ns_view σ (delW key e) hns
  simp only [delW] at hr hn hp ⊢
  rw [hr, hn, hp]

/-- `callRange`'s output for the reply `m` of the prefixed range, its keys stripped. -/
def rangeOutNs (m : RangeRespM) : OutM :=
  { zOut with rev := m.hdr.revision, kvs := (m.kvs.map (EtcdKv.unpfx nsPfx.length)).map kvOfE, count := m.count, more := m.more }

/-- **A range through the wrapper**: its reply, keys stripped, passes `outEqual` against the model's at the
view. -/
theorem range_ns_out (σ : KVState) (key e : GoString) (o : ROpt) (hk : key ≠ []) (ho : optOkG o)
    (hns : NsKeys σ) (hlen : (viewSt nsPfx σ).kvs.length < 2 ^ 63) (m : RangeRespM)
    (hok : txn.srvRangeOk (rangeWireOf ((opGetModel key (rangeOptsM e o)).pfx nsPfx)) σ.kvs m.kvs m.more)
    (hc : m.count = txn.srvCount (rangeWireOf ((opGetModel key (rangeOptsM e o)).pfx nsPfx)) σ.kvs true)
    (hrev : m.hdr.revision = W64 (σ.rev : Int)) :
    outEqualL (rangeInM key e o) []
      (rangeOutNs m)
      (mrunL (rangeInM key e o) (gstOf (viewSt nsPfx σ))).2.1 = true := by
  have hv := viewOf_viewSt nsPfx σ hns
  rw [hv.1, rangeWireOf_pfx] at hok hc
  have hok' := srvRangeOk_pfx nsPfx pfxGood_nsPfx _ _ _ _ hok
  rw [srvCount_pfx nsPfx pfxGood_nsPfx] at hc
  exact range_out (viewSt nsPfx σ) key e o hk ho hlen (m.unpfx nsPfx.length) hok' hc
    (by rw [viewSt_rev]; exact hrev)

end pure

end etcd_dist
end EtcdGrove
end Perennial
