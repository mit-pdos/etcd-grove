/-
Lemmas for the leasing KV's deletes (`deleteRangeRPC`, `deleteRange`, `delete`): the range delete's
transaction in the model, and owned key-values read-only. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingKV
public import Spec.go_etcd_io.etcd.client.v3.leasing.leasingKV__deleteRangeRPC

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

/-- The keys-only get and the delete of a range (`deleteRangeRPC`'s then-branch): the get changes
nothing, the delete removes the range's keys. -/
theorem runOps_getDelete (r : w64) (s : List EtcdKv) (og od : OpFull) :
    runOps r s [.get og, .delete od] =
      (s.filter (fun v => !inRange od.key od.base.rangeEnd v.key),
        [.range (rangeSel s og) (rangeIn s og).length, .delete (rangeIn s od).length]) := by
  simp [runOps, applyTxnOp]

theorem txnWrote_getDelete (sel : List EtcdKv) (c n : Nat) :
    txnWrote [.range sel c, .delete n] = (n != 0) := by
  simp [txnWrote, TxnOpResult.wrote]

/-- A delete alone (`delete`'s single-key transactions). -/
theorem applyTxnOp_delete (r : w64) (s : List EtcdKv) (o : OpFull) :
    applyTxnOp r s (.delete o) =
      (s.filter (fun v => !inRange o.key o.base.rangeEnd v.key), .delete (rangeIn s o).length) := by
  simp [applyTxnOp]

/-- `rangeIn` reads the range only. -/
theorem rangeIn_congr (s : List EtcdKv) (o o' : OpFull) (hk : o.key = o'.key)
    (he : o.base.rangeEnd = o'.base.rangeEnd) : rangeIn s o = rangeIn s o' := by
  unfold rangeIn; rw [hk, he]

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]

instance cachedKvOwn_discard_persistent (c : CachedKv) :
    Persistent (cachedKvOwn (GF := GF) c DFrac.discard) :=
  (cachedKvOwn_dfractional (GF := GF) c).dfractional_persistent

/-- `deleteCommitted` reads the delete's range only. -/
theorem deleteCommitted_congr (γ : LeasingNames) (pfx : GoString) (K : GoString → Bool)
    (F F' : GoString → Option LeaseVal) (lo : w64) (o o' : OpFull) (dr : Loc) (hk : o.key = o'.key)
    (he : o.base.rangeEnd = o'.base.rangeEnd) :
    deleteCommitted (GF := GF) γ pfx K F F' lo o dr ⊢ deleteCommitted γ pfx K F F' lo o' dr := by
  unfold deleteCommitted
  have h : ∀ s, rangeIn s o = rangeIn s o' := fun s => rangeIn_congr s o o' hk he
  simp only [hk, he, h]
  exact .rfl

theorem deleteCommitted_ne_null (γ : LeasingNames) (pfx : GoString) (K : GoString → Bool)
    (F F' : GoString → Option LeaseVal) (lo : w64) (o : OpFull) (dr : Loc) :
    deleteCommitted (GF := GF) γ pfx K F F' lo o dr ⊢ ⌜dr ≠ null⌝ ∗ deleteCommitted γ pfx K F F' lo o dr := by
  unfold deleteCommitted
  iintro ⟨%r, %s, %hdr, %hm, %n, %Hf, H⟩
  isplitr
  · ipureintro; exact Hf.1
  iexists r, s, hdr, hm, n
  iframe
  ipureintro; exact Hf

/-- **A delete of one key** (`ToksDeleted`): its value was `F`'s, or gone (`v`), when the guard held,
and followed the delete. -/
theorem toksDeleted_key {γ : LeasingNames} {pfx : GoString} {K : GoString → Bool}
    {F : GoString → Option LeaseVal} {key : GoString} {v v' : Option LeaseVal} {hm : HdrM}
    {s : List EtcdKv} (hv : v = F key ∨ v = none)
    (hg : ToksGuard γ pfx K (tokSet F key v) key s)
    (h : v' = none ∨ ∃ w, v = some w ∧ v' = some (w.del hm)) :
    ToksDeleted γ pfx K key [] hm s F (tokSet F key v') := by
  intro k hk hKk
  by_cases hkk : k = key
  · subst hkk
    have hg' := hg hk hKk
    rw [tokSet_same] at hg' ⊢
    refine ⟨fun h => by simp [inRange] at h, fun _ => ?_, fun _ _ => ?_⟩
    · rcases h with h | ⟨w, hw, h⟩
      · exact Or.inl h
      · rcases hv with rfl | rfl
        · exact Or.inr ⟨w, hw, Or.inl h⟩
        · cases hw
    · rcases hv with rfl | rfl
      · exact hg'
      · exact keyGuarded_none hg' _
  · refine ⟨fun _ => tokSet_ne F hkk v', fun h => ?_, fun _ h => absurd h hkk⟩
    simp [inRange, hkk] at h

/-- **The tokens while a range delete's keys `ks` are deleted from the cache** (`deleteRangeRPC`'s
loop, over the keys `done` so far): outside the range as they were, in it none, deleted, or not
among `done`. -/
def ToksDeleting (γ : LeasingNames) (K : GoString → Bool) (b e : GoString) (hm : HdrM)
    (done : List GoString) (F F' : GoString → Option LeaseVal) : Prop :=
  ∀ k ∈ γ.keys, K k = true →
    (inRange b e k = false → F' k = F k) ∧
    (inRange b e k = true → F' k = none ∨
      ∃ w, F k = some w ∧ (F' k = some (w.del hm) ∨ (F' k = some w ∧ k ∉ done)))

theorem toksDeleting_nil (γ : LeasingNames) (K : GoString → Bool) (b e : GoString) (hm : HdrM)
    (F : GoString → Option LeaseVal) : ToksDeleting γ K b e hm [] F F := by
  intro k _ _
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  cases h : F k with
  | none => exact Or.inl rfl
  | some w => exact Or.inr ⟨w, rfl, Or.inr ⟨rfl, by simp⟩⟩

theorem toksDeleting_snoc {γ : LeasingNames} {K : GoString → Bool} {b e : GoString} {hm : HdrM}
    {done : List GoString} {F F' : GoString → Option LeaseVal} {k0 : GoString}
    {v' : Option LeaseVal} (h : ToksDeleting γ K b e hm done F F') (hin : inRange b e k0 = true)
    (hv : v' = none ∨ ∃ w, F' k0 = some w ∧ v' = some (w.del hm)) :
    ToksDeleting γ K b e hm (done ++ [k0]) F (tokSet F' k0 v') := by
  intro k hk hKk
  obtain ⟨h1, h2⟩ := h k hk hKk
  by_cases hkk : k = k0
  · subst hkk
    rw [tokSet_same]
    refine ⟨fun h => absurd (hin.symm.trans h) (by decide), fun _ => ?_⟩
    rcases hv with hv | ⟨w, hw, hv⟩
    · exact Or.inl hv
    · rcases h2 hin with h2 | ⟨w0, h0, h2 | ⟨h2, -⟩⟩
      · rw [h2] at hw; cases hw
      · rw [h2] at hw; cases hw
        exact Or.inr ⟨w0, h0, Or.inl (by rw [hv, LeaseVal.del_del])⟩
      · rw [h2] at hw; cases hw
        exact Or.inr ⟨_, h0, Or.inl hv⟩
  · rw [tokSet_ne F' hkk]
    refine ⟨h1, fun h => ?_⟩
    rcases h2 h with h2 | ⟨w, hw, h2 | ⟨h2, h3⟩⟩
    · exact Or.inl h2
    · exact Or.inr ⟨w, hw, Or.inl h2⟩
    · refine Or.inr ⟨w, hw, Or.inr ⟨h2, ?_⟩⟩
      simp [h3, hkk]

/-- The keys-only get of the range `[b, e)` answers every key of the range, and no other. -/
theorem rangeKeysOnly_keys {b e : GoString} {s kvs : List EtcdKv}
    (h : rangeKvsOk (opGetModel b [withRangeM e, withKeysOnlyM])
      (rangeSel s (opGetModel b [withRangeM e, withKeysOnlyM])) kvs) :
    (∀ v ∈ kvs, inRange b e v.key = true) ∧
      ∀ k, inRange b e k = true → k ∉ kvs.map EtcdKv.key → kvOf s k = none := by
  obtain ⟨l, hp, -, -, -, rfl⟩ := h
  have hsel : rangeSel s (opGetModel b [withRangeM e, withKeysOnlyM]) =
      s.filter (fun v => inRange b e v.key) := by
    simp [rangeSel, rangeIn, kvFilterOk, op_simps]
  rw [hsel] at hp
  have hco : (opGetModel b [withRangeM e, withKeysOnlyM]).base.countOnly = false := by simp [op_simps]
  have hli : (opGetModel b [withRangeM e, withKeysOnlyM]).base.limit = W64 0 := by simp [op_simps]
  have hko : (opGetModel b [withRangeM e, withKeysOnlyM]).keysOnly = true := by simp [op_simps]
  rw [hco, hli, hko]
  simp only [Bool.false_eq_true, ↓reduceIte, show ¬ (0 : Int) < sint.Z (W64 0) by decide]
  constructor
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    exact (List.mem_filter.1 (hp.mem_iff.1 hw)).2
  · intro k hk hn
    unfold kvOf
    refine List.find?_eq_none.2 fun v hv hvk => hn ?_
    have hvk' : v.key = k := by simpa using hvk
    refine List.mem_map.2 ⟨{ v with value := [] }, List.mem_map.2 ⟨v, hp.mem_iff.2 ?_, rfl⟩, hvk'⟩
    exact List.mem_filter.2 ⟨hv, by rw [hvk']; exact hk⟩

/-- The loop done, every key of the range visited (`rangeKeysOnly_keys`). -/
theorem toksDeleted_of_deleting {γ : LeasingNames} {pfx : GoString} {K : GoString → Bool}
    {b e : GoString} {hm : HdrM} {s : List EtcdKv} {done : List GoString}
    {F F' : GoString → Option LeaseVal} (he : e ≠ []) (h : ToksDeleting γ K b e hm done F F')
    (hd : ∀ k, inRange b e k = true → k ∉ done → kvOf s k = none) :
    ToksDeleted γ pfx K b e hm s F F' := by
  intro k hk hKk
  obtain ⟨h1, h2⟩ := h k hk hKk
  refine ⟨h1, fun hin => ?_, fun h => absurd h he⟩
  rcases h2 hin with h2 | ⟨w, hw, h2 | ⟨h2, h3⟩⟩
  · exact Or.inl h2
  · exact Or.inr ⟨w, hw, Or.inl h2⟩
  · exact Or.inr ⟨w, hw, Or.inr ⟨h2, hd k hin h3⟩⟩

/-- **A committed delete** (`opCommitted` of `.delete o`), unpacked: the response's header,
`Succeeded`, its one delete response (owned header, `Deleted`), and etcd's states. -/
theorem opCommitted_delete (lo : w64) (o : OpFull) (G : List EtcdKv → Prop) (resp : Loc) :
    opCommitted (GF := GF) lo (.delete o) G resp ⊢
      ∃ (r : w64) (s : List EtcdKv) (hm : HdrM) (hdr : Loc) (rsl : GoSlice) (p0 w dr h0 : Loc),
        ⌜hm.revision = r⌝ ∗
        structFieldRef etcdserverpb.TxnResponse go!"Header" resp ↦□ hdr ∗ hdrFull hdr hm ∗
        structFieldRef etcdserverpb.TxnResponse go!"Succeeded" resp ↦ true ∗
        structFieldRef etcdserverpb.TxnResponse go!"Responses" resp ↦□ rsl ∗ rsl ↦*□ [p0] ∗
        ⌜p0 ≠ null⌝ ∗
        structFieldRef etcdserverpb.ResponseOp go!"Response" p0 ↦□
          interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseDeleteRange.ty) #w ∗
        structFieldRef etcdserverpb.ResponseOp_ResponseDeleteRange go!"ResponseDeleteRange" w ↦□ dr ∗
        ⌜dr ≠ null⌝ ∗ structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" dr ↦ h0 ∗
        structFieldRef etcdserverpb.DeleteRangeResponse go!"Deleted" dr ↦□
          W64 ((rangeIn s o).length : Int) ∗
        etcdReached r ∗
        ⌜sint.Z lo ≤ sint.Z r ∧ 0 < sint.Z r ∧ sint.Z r < 2 ^ 63 - 1 ∧ EtcdStateWf [] s ∧ G s⌝ ∗
        txnStates [] r s (s.filter (fun v => !inRange o.key o.base.rangeEnd v.key))
          ((rangeIn s o).length != 0) := by
  unfold opCommitted txnRespOwn
  iintro ⟨%r, %s, %hm, %Hhm, ⟨%hdr, %sl, %ps, #HH, #Hhf, HS, #HR, #Hps, Hops⟩, #Hr, %Hf, #Hts⟩
  simp only [applyTxnOp_delete, TxnOpResult.wrote]
  cases ps with
  | nil => simp only [txnOpsRespOwn]; iexfalso; iexact Hops
  | cons p0 ps =>
  cases ps with
  | cons _ _ => simp only [txnOpsRespOwn]; icases Hops with ⟨-, Hf⟩; iexfalso; iexact Hf
  | nil =>
  simp only [txnOpsRespOwn, txnOpRespOwn]
  icases Hops with ⟨⟨%Hp0, %w, %dr, %h0, #Hw, #Hdr, %Hdrn, Hh0, #Hdel⟩, -⟩
  iexists r, s, hm, hdr, sl, p0, w, dr, h0
  iframe
  iframe #
  ipureintro
  exact ⟨Hhm, Hp0, Hdrn, Hf⟩

theorem rangeDeleteOp_key (key e : GoString) : (leasing.rangeDeleteOp key e).key = key := by
  simp [leasing.rangeDeleteOp, op_simps]

theorem rangeDeleteOp_end (key e : GoString) : (leasing.rangeDeleteOp key e).base.rangeEnd = e := by
  simp [leasing.rangeDeleteOp, op_simps]

end lemmas

end EtcdGrove
end Perennial
