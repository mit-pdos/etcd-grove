/-
**What a server reads off a received KV request** (`notes/specs-only/ledger.md`, "MarshalIRR: the request
registrations"): the codec registry's receive side of a DeleteRange and a Txn request is the frozen message
(`delRangeReqRecvU`, `txnReqRecvU`: every level's `…RoC`, its empty `Key` and `RangeEnd` fields `nil`), which
gives the server's predicates (`txn.deleteRangeRequestIsU`, `txn.txnRequestIs0U`) and the wire facts of its
deletes (`txnWireOk`), as plain entailments. A nested put's is `txn.putRequestIs_of_roC`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.TxnReqCodec
public import Proof.go_etcd_io.etcd.client.v3.KVRequestCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbIrrElim
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RequestsIntro

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

/-- grpc's message bound as a number, for `omega`. -/
theorem lt_of_lt_grpcMsgMax {n : Nat} (h : n < grpcMsgMax) : n < 4294967296 := h

theorem reqRecv_keyLen {s : GoSlice} {k : List w8} (h : k.length = sint.nat s.len ∧ 0 ≤ sint.Z s.len)
    (hk : k.length < grpcMsgMax) : sint.Z s.len < 2 ^ 63 - 1 := by
  have := lt_of_lt_grpcMsgMax hk
  have e : sint.nat s.len = (sint.Z s.len).toNat := rfl
  omega

theorem reqRecv_nil_or {s : GoSlice} {xs : List w8} (h : xs = [] → s = slice.nil) : s = slice.nil ∨ xs ≠ [] := by
  by_cases hx : xs = []
  · exact Or.inl (h hx)
  · exact Or.inr hx

theorem reqRecv_nil_or_len {s : GoSlice} {xs : List w8} (hl : xs.length = sint.nat s.len ∧ 0 ≤ sint.Z s.len)
    (h : xs = [] → s = slice.nil) : s = slice.nil ∨ s.len ≠ W64 0 := by
  rcases reqRecv_nil_or h with h | h
  · exact Or.inl h
  · refine Or.inr (fun h0 => h ?_)
    have h1 := hl.1
    rw [h0] at h1
    exact List.eq_nil_of_length_eq_zero (by rw [h1]; rfl)

theorem reqRecv_le_sum : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ l.sum
  | b :: l, a, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := reqRecv_le_sum h; omega

theorem opWireLen_key (o : OpFull) : o.key.length ≤ opWireLen o := by unfold opWireLen; omega

/-- An operation's bound is never 0: it has the fixed part. -/
theorem opWireLen_pos (o : OpFull) : 1 ≤ opWireLen o :=
  Nat.le_trans (by decide : 1 ≤ wireSlack) (Nat.le_add_left _ _)

/-- A put's key fits in its operation's bound (whatever its value, which `putTxnOp` drops under `IgnoreValue`). -/
theorem putTxnOp_key_le (o : OpFull) : o.key.length ≤ (txn.putTxnOp o).wireLen := by
  unfold txn.putTxnOp
  split
  · simp only [TxnOp.wireLen]; omega
  · split <;> simp only [TxnOp.wireLen] <;> omega

mutual
/-- The deletes of an operation, at every depth, are at most its bytes. -/
theorem recvDelCountT_op_le : ∀ op : TxnOp, delCountT [op] ≤ op.wireLen
  | .get o => by simp [delCountT]
  | .put _ _ _ => by simp [delCountT]
  | .putKeep _ _ => by simp [delCountT]
  | .putIgnVal _ _ => by simp [delCountT]
  | .delete o => by
    have := opWireLen_pos o
    simp only [delCountT, TxnOp.wireLen]; omega
  | .txn cs ts es => by
    have h1 := recvDelCountT_le ts
    have h2 := recvDelCountT_le es
    rw [TxnOp.wireLen_txn]
    simp only [delCountT]; omega
theorem recvDelCountT_le : ∀ ops : List TxnOp, delCountT ops ≤ (ops.map TxnOp.wireLen).sum
  | [] => by simp [delCountT]
  | op :: ops => by
    have h1 := recvDelCountT_op_le op
    have h2 := recvDelCountT_le ops
    have h3 : delCountT (op :: ops) = delCountT [op] + delCountT ops := by
      cases op <;> simp only [delCountT] <;> omega
    rw [h3, List.map_cons, List.sum_cons]; omega
end

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## The leaves -/

/-- **A received `DeleteRangeRequest` holds its delete.** -/
theorem delRangeReqRoC_is (l : Loc) (r : DelRangeReqC) (hk : r.key.length < grpcMsgMax) :
    delRangeReqRoC (GF := GF) l r ∗ delRangeReqBytesNil l r ⊢ txn.deleteRangeRequestIs l (delRangeReqToM r) := by
  unfold delRangeReqRoC delRangeReqCells delRangeReqFields delRangeReqBytesNil txn.deleteRangeRequestIs
  iintro ⟨⟨%Hl0, ⟨%s1, %s2, ⟨#F1, #F2, #F3⟩, #HK, #HE⟩, -, -⟩, %t1, %t2, #N1, #N2, %Hn⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ F2 N2
  subst h1
  ihave %Hkl := ownSlice_len _ _ _ $$ HK
  ihave %Hel := ownSlice_len _ _ _ $$ HE
  isplitr
  · ipureintro; exact Hl0
  iexists s1, s2, r.key, r.rangeEnd, r.prevKv
  iframe F1 HK F2 HE F3
  ipureintro
  refine ⟨?_, reqRecv_keyLen Hkl hk, reqRecv_nil_or Hn.2⟩
  rw [txn.rangeEndOf_ok _ _ Hel.1 (reqRecv_nil_or Hn.2)]; rfl

/-- Its `RangeEnd` is `nil` or not empty, as `delWireAtT` says it. -/
theorem delRangeReqRoC_wire (l : Loc) (r : DelRangeReqC) :
    delRangeReqRoC (GF := GF) l r ∗ delRangeReqBytesNil l r ⊢ □ ∀ esl : GoSlice,
      structFieldRef etcdserverpb.DeleteRangeRequest go!"RangeEnd" l ↦□ esl -∗ ⌜esl = slice.nil ∨ esl.len ≠ W64 0⌝ := by
  unfold delRangeReqRoC delRangeReqCells delRangeReqFields delRangeReqBytesNil
  iintro ⟨⟨-, ⟨%s1, %s2, ⟨-, #F2, -⟩, -, #HE⟩, -, -⟩, %t1, %t2, -, #N2, %Hn⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ F2 N2
  subst h1
  ihave %Hel := ownSlice_len _ _ _ $$ HE
  imodintro
  iintro %esl #F
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ F2 F
  subst h2
  ipureintro; exact reqRecv_nil_or_len Hel Hn.2

/-- **A received `RangeRequest` holds its get.** -/
theorem rangeReqRoC_is (l : Loc) (r : RangeReqC) (hk : r.key.length < grpcMsgMax) :
    rangeReqRoC (GF := GF) l r ∗ rangeReqBytesNil l r ⊢ txn.rangeRequestIs l (rangeReqToM r) := by
  unfold rangeReqRoC rangeReqCells rangeReqFields rangeReqBytesNil txn.rangeRequestIs
  iintro ⟨⟨%Hl0, ⟨%s1, %s2, ⟨#F1, #F2, #F3, #F4, #F5, #F6, #F7, #F8, #F9, #F10, #F11, #F12, #F13⟩, #HK, #HE⟩, -, -⟩,
    %t1, %t2, #N1, #N2, %Hn⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ F2 N2
  subst h1
  ihave %Hkl := ownSlice_len _ _ _ $$ HK
  ihave %Hel := ownSlice_len _ _ _ $$ HE
  isplitr
  · ipureintro; exact Hl0
  iexists s1, s2, r.key, r.rangeEnd, r.revision, r.limit, r.sortOrder, r.sortTarget, r.serializable,
    r.keysOnly, r.countOnly, r.minModRevision, r.maxModRevision, r.minCreateRevision, r.maxCreateRevision
  iframe F1 HK F2 HE F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13
  ipureintro
  refine ⟨?_, reqRecv_keyLen Hkl hk, reqRecv_nil_or Hn.2⟩
  rw [txn.rangeEndOf_ok _ _ Hel.1 (reqRecv_nil_or Hn.2)]; rfl

/-- A comparison's oneof wrapper is not a typed `nil`. -/
theorem cmpTUAt_wrapper (iv : GoInterface) (dq db : DFrac) (u : Option CmpTU) :
    cmpTUAt (GF := GF) iv dq db u ⊢ ⌜∀ (T : go.GoType) (w : Loc), iv = interface.mkOk T #w → w ≠ null⌝ := by
  rcases u with _ | (x | x | x | bs | x)
  · iintro H
    ihave %h := cmpTUAt_none_elim _ _ _ $$ H
    ipureintro; intro T w h'; rw [h] at h'; cases h'
  · iintro H
    icases cmpTUAt_version_elim _ _ _ _ $$ H with ⟨%p, %h, -⟩
    ipureintro; intro T w h'; rw [h.1] at h'; obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) h'; exact h.2
  · iintro H
    icases cmpTUAt_createRevision_elim _ _ _ _ $$ H with ⟨%p, %h, -⟩
    ipureintro; intro T w h'; rw [h.1] at h'; obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) h'; exact h.2
  · iintro H
    icases cmpTUAt_modRevision_elim _ _ _ _ $$ H with ⟨%p, %h, -⟩
    ipureintro; intro T w h'; rw [h.1] at h'; obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) h'; exact h.2
  · iintro H
    icases cmpTUAt_value_elim _ _ _ _ $$ H with ⟨%p, %s, %h, -⟩
    ipureintro; intro T w h'; rw [h.1] at h'; obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) h'; exact h.2
  · iintro H
    icases cmpTUAt_lease_elim _ _ _ _ $$ H with ⟨%p, %h, -⟩
    ipureintro; intro T w h'; rw [h.1] at h'; obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) h'; exact h.2

/-- **A received `Compare` holds its comparison.** -/
theorem cmpRoC_is (l : Loc) (x : CmpC) (h : cmpOkM x) (hk : x.key.length < grpcMsgMax) :
    cmpRoC (GF := GF) l x ∗ cmpBytesNil l x ⊢ txn.compareIs l (cmpToM x) := by
  obtain ⟨ht, hr, hf⟩ := h
  unfold cmpRoC cmpCells cmpFields cmpBytesNil txn.compareIs
  dsimp only [cmpToM]
  rw [hr, ht]
  iintro ⟨⟨%Hl0, ⟨%s3, %s4, %iv, ⟨#HR, #HT, #F1, #F2, #HU⟩, #HK, #HE, #Htu⟩, -, -⟩, %t1, %t2, #N1, #N2, %Hn⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ F2 N2
  subst h1
  ihave %Hkl := ownSlice_len _ _ _ $$ HK
  ihave %Hel := ownSlice_len _ _ _ $$ HE
  ihave %Hw := cmpTUAt_wrapper _ _ _ _ $$ Htu
  isplitr
  · ipureintro; exact Hl0
  iexists s3, s4, x.rangeEnd, iv
  iframe HR HT F1 HK F2 HE HU
  isplitr
  · ipureintro; exact (txn.rangeEndOf_ok _ _ Hel.1 (reqRecv_nil_or Hn.2)).symm
  isplitr
  · iapply cmpTUAt_compareUnionAt iv (cmpTargetOfCode x.target) x.targetUnion x.key x.rangeEnd
      (cmpOpOfCode x.result) hf
    iexact Htu
  ipureintro
  exact ⟨Hw, reqRecv_keyLen Hkl hk, reqRecv_nil_or Hn.2⟩

theorem cmpsRoC_is (ps : List Loc) (cs : List CmpC) (h : ∀ x ∈ cs, cmpOkM x)
    (hk : ((cs.map cmpToM).map cmpWireLen).sum < grpcMsgMax) :
    ([∗list] q;x ∈ ps;cs, cmpRoC (GF := GF) q x) ∗ ([∗list] q;x ∈ ps;cs, cmpBytesNil q x) ⊢
      txn.comparesIs ps (cs.map cmpToM) := by
  unfold txn.comparesIs
  iintro ⟨#H, #N⟩
  ihave %hl := BigSepL2.bigSepL2_length $$ H
  isplitl []
  · ipureintro; simpa using hl
  imodintro
  iintro %i %p %m %h1 %h2
  rw [List.getElem?_map] at h2
  cases hx : cs[i]? with
  | none => rw [hx] at h2; cases h2
  | some x =>
    rw [hx] at h2
    simp only [Option.map_some, Option.some.injEq] at h2
    subst h2
    have hm := List.mem_of_getElem? hx
    have hle : cmpWireLen (cmpToM x) ≤ ((cs.map cmpToM).map cmpWireLen).sum :=
      reqRecv_le_sum (List.mem_map.2 ⟨_, List.mem_map.2 ⟨x, hm, rfl⟩, rfl⟩)
    have hkx : x.key.length < grpcMsgMax := by
      have : x.key.length ≤ cmpWireLen (cmpToM x) := by simp only [cmpWireLen, cmpToM]; omega
      omega
    iapply cmpRoC_is p x (h x hm) hkx
    isplitl []
    · iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ q x => cmpRoC (GF := GF) q x) h1 hx)
      iexact H
    · iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ q x => cmpBytesNil (GF := GF) q x) h1 hx)
      iexact N

/-! ## Operations and transactions -/

/-- `requestOpIs0` of a put (its definition's second case, whichever operation `putTxnOp` gives). -/
theorem requestOpIs0_put_intro (p w r : Loc) (o : OpFull) (hp : p ≠ null) :
    structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w : GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestPut go!"RequestPut" w ↦□ r ∗ txn.putRequestIs r o ⊢
      txn.requestOpIs0 (GF := GF) p (txn.putTxnOp o) := by
  have hgen : ∀ op, op = txn.putTxnOp o → (∀ cs ts es, op ≠ .txn cs ts es) →
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w : GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestPut go!"RequestPut" w ↦□ r ∗ txn.putRequestIs r o ⊢
      txn.requestOpIs0 (GF := GF) p op := by
    intro op hop hnt
    cases op with
    | txn cs ts es => exact absurd rfl (hnt cs ts es)
    | _ =>
      unfold txn.requestOpIs0
      iintro ⟨#HR, #HW, #HQ⟩
      imodintro
      isplitr
      · ipureintro; exact hp
      iexists _, w, r, o
      iframe HR
      iright; ileft
      iframe HW HQ
      ipureintro; exact ⟨rfl, hop⟩
  exact hgen _ rfl (txn.putTxnOp_ne_txn o)

theorem delWireAtT_put (p : Loc) (o : OpFull) : ⊢ delWireAtT (GF := GF) p (txn.putTxnOp o) := by
  unfold txn.putTxnOp
  split
  · simp only [delWireAtT]; itrivial
  · split <;> (simp only [delWireAtT]; itrivial)

theorem delWireAtT_pers (p : Loc) (op : TxnOp) : Persistent (delWireAtT (GF := GF) p op) := by
  cases op <;> simp only [delWireAtT] <;> infer_instance

theorem delWiresAtT_pers : ∀ (ps : List Loc) (ops : List TxnOp), Persistent (delWiresAtT (GF := GF) ps ops)
  | [], _ => by simp only [delWiresAtT]; infer_instance
  | _ :: _, [] => by simp only [delWiresAtT]; infer_instance
  | p :: ps, op :: ops => by
    have := delWireAtT_pers (GF := GF) p op
    have := delWiresAtT_pers ps ops
    simp only [delWiresAtT]; infer_instance

attribute [local instance] delWireAtT_pers delWiresAtT_pers

mutual
/-- **A received `RequestOp` holds its operation, its deletes as decoded** (by structural recursion). -/
theorem reqOpRoC_is0 (p : Loc) : ∀ c : ReqOpC, reqOpOkM c →
    (reqOpToM c).wireLen < grpcMsgMax →
    reqOpRoC (GF := GF) p c ∗ reqOpBytesNil p c ⊢ txn.requestOpIs0 p (reqOpToM c) ∗ delWireAtT p (reqOpToM c)
  | ⟨none, _⟩, h, _ => by simp only [reqOpOkM] at h
  | ⟨some (.range r), _⟩, _, hw => by
    have hk : r.key.length < grpcMsgMax := by
      simp only [reqOpToM, TxnOp.wireLen] at hw
      have := opWireLen_key (rangeReqToM r)
      simp only [rangeReqToM, txn.rangeOpOf] at this hw
      omega
    simp only [reqOpRoC, reqOpURo, reqOpToM, reqOpBytesNil, reqOpUBytesNil, delWireAtT]
    iintro ⟨⟨%hp, ⟨%iv, #HR, %w, %q, %hiv, #HW, #HQ⟩, -, -⟩, %iv', #HR', %w', %q', %hiv', #HW', #HN⟩
    ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HR HR'
    subst h1
    obtain ⟨hiv, -⟩ := hiv
    obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) (hiv.symm.trans hiv'.1)
    ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst hiv h2
    isplitl
    · unfold txn.requestOpIs0
      ihave #HQ' := rangeReqRoC_is q r hk $$ [$HQ $HN]
      imodintro
      isplitr
      · ipureintro; exact hp
      iexists _, w, q, _
      iframe HR
      ileft
      iframe HW HQ'
      ipureintro; exact ⟨rfl, rfl⟩
    · itrivial
  | ⟨some (.put r), _⟩, _, hw => by
    have hk : (r.key.length : Int) < 2 ^ 63 - 1 := by
      simp only [reqOpToM] at hw
      have := putTxnOp_key_le (putReqToM r)
      have hw := lt_of_lt_grpcMsgMax hw
      have e : (putReqToM r).key = r.key := rfl
      rw [e] at this
      omega
    simp only [reqOpRoC, reqOpURo, reqOpToM]
    iintro ⟨⟨%hp, ⟨%iv, #HR, %w, %q, %hiv, #HW, #HQ⟩, -, -⟩, -⟩
    obtain ⟨hiv, -⟩ := hiv
    subst hiv
    isplitl
    · iapply requestOpIs0_put_intro p w q (putReqToM r) hp
      iframe HR HW
      iapply (show putReqRoC (GF := GF) q r ⊢ txn.putRequestIs q (putReqToM r) from txn.putRequestIs_of_roC q r hk) $$ HQ
    · iapply delWireAtT_put
  | ⟨some (.delRange r), _⟩, _, hw => by
    have hk : r.key.length < grpcMsgMax := by
      simp only [reqOpToM, TxnOp.wireLen] at hw
      have := opWireLen_key (delRangeReqToM r)
      have e : (delRangeReqToM r).key = r.key := rfl
      rw [e] at this
      omega
    simp only [reqOpRoC, reqOpURo, reqOpToM, reqOpBytesNil, reqOpUBytesNil, delWireAtT]
    iintro ⟨⟨%hp, ⟨%iv, #HR, %w, %q, %hiv, #HW, #HQ⟩, -, -⟩, %iv', #HR', %w', %q', %hiv', #HW', #HN⟩
    ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HR HR'
    subst h1
    obtain ⟨hiv, -⟩ := hiv
    obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) (hiv.symm.trans hiv'.1)
    ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst hiv h2
    isplitl
    · unfold txn.requestOpIs0
      ihave #HQ' := delRangeReqRoC_is q r hk $$ [$HQ $HN]
      imodintro
      isplitr
      · ipureintro; exact hp
      iexists _, w, q, _
      iframe HR
      iright; iright
      iframe HW HQ'
      ipureintro; exact ⟨rfl, rfl⟩
    · ihave #Hd := delRangeReqRoC_wire q r $$ [$HQ $HN]
      imodintro
      iintro %w1 %d1 %esl #G1 #G2 #G3
      ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HR G1
      obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) h3
      ihave %h4 := typedPointsto_agree_wand _ _ _ _ _ $$ HW G2
      subst h4
      iapply Hd $$ G3
  | ⟨some (.txn t), _⟩, h, hw => by
    simp only [reqOpOkM] at h
    simp only [reqOpToM] at hw
    rw [TxnOp.wireLen_txn] at hw
    have hw' : txnWireLen (txnReqToM t) < grpcMsgMax := by unfold txnWireLen; omega
    simp only [reqOpRoC, reqOpURo, reqOpToM, reqOpBytesNil, reqOpUBytesNil, delWireAtT]
    iintro ⟨⟨%hp, ⟨%iv, #HR, %w, %q, %hiv, #HW, HQ⟩, -, -⟩, %iv', #HR', %w', %q', %hiv', #HW', #HN⟩
    ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HR HR'
    subst h1
    obtain ⟨hiv, -⟩ := hiv
    obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) (hiv.symm.trans hiv'.1)
    ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst hiv h2
    ihave ⟨#HT, #HD⟩ := txnReqRoC_is0 q t h hw' $$ [$HQ $HN]
    iunfold txn.txnRequestIs0 at HT
    icases HT with ⟨%hq, #HT⟩
    isplitl
    · unfold txn.requestOpIs0
      imodintro
      isplitr
      · ipureintro; exact hp
      iexists w, q
      iframe HR HW
      isplitr
      · ipureintro; exact hq
      iunfold txn.txnFieldsIs0 at HT
      iexact HT
    · iunfold txnWireOk at HD
      icases HD with ⟨-, #HD⟩
      imodintro
      iintro %w1 %r1 %ssl %fsl %sps %fps #G1 #G2 #G3 #G4 #G5 #G6
      ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HR G1
      obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) h3
      ihave %h4 := typedPointsto_agree_wand _ _ _ _ _ $$ HW G2
      subst h4
      iapply HD $$ G3 G4 G5 G6
/-- **A received `TxnRequest` holds its transaction, its deletes as decoded.** -/
theorem txnReqRoC_is0 (l : Loc) : ∀ t : TxnReqC, txnReqOkM t →
    txnWireLen (txnReqToM t) < grpcMsgMax →
    txnReqRoC (GF := GF) l t ∗ txnReqBytesNil l t ⊢ txn.txnRequestIs0 l (txnReqToM t) ∗ txnWireOk l (txnReqToM t)
  | .mk cs ss fs _, h, hw => by
    simp only [txnReqOkM] at h
    obtain ⟨hc, hs, hf⟩ := h
    simp only [txnReqToM, txnWireLen] at hw
    have d1 := recvDelCountT_le (reqOpsToM ss)
    have d2 := recvDelCountT_le (reqOpsToM fs)
    simp only [txnReqRoC, txnReqBytesNil, txnReqToM]
    iintro ⟨⟨%hl, ⟨⟨%s1, %ps1, #A1, #A2, #A3⟩, ⟨%s2, %ps2, #B1, #B2, B3⟩, ⟨%s3, %ps3, #C1, #C2, C3⟩⟩, -, -⟩,
      ⟨%s1', %ps1', #A1', #A2', #A3'⟩, ⟨%s2', %ps2', #B1', #B2', #B3'⟩, ⟨%s3', %ps3', #C1', #C2', #C3'⟩⟩
    ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ A1 A1'
    ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ B1 B1'
    ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ C1 C1'
    subst h1 h2 h3
    ihave %h1 := ownSlice_agree _ _ _ _ _ $$ A2 A2'
    ihave %h2 := ownSlice_agree _ _ _ _ _ $$ B2 B2'
    ihave %h3 := ownSlice_agree _ _ _ _ _ $$ C2 C2'
    subst h1 h2 h3
    ihave #A := cmpsRoC_is ps1 cs hc (by omega) $$ [$A3 $A3']
    ihave ⟨#B, #BD⟩ := reqOpsRoC_is0 ps2 ss hs (by omega) $$ [$B3 $B3']
    ihave ⟨#C, #CD⟩ := reqOpsRoC_is0 ps3 fs hf (by omega) $$ [$C3 $C3']
    isplitl
    · unfold txn.txnRequestIs0 txn.txnFieldsIs0
      isplitr
      · ipureintro; exact hl
      iexists s1, s2, s3, ps1, ps2, ps3
      iframe A1 A2 A B1 B2 B C1 C2 C
    · unfold txnWireOk
      isplitr
      · ipureintro
        have hw := lt_of_lt_grpcMsgMax hw
        dsimp only
        constructor <;> omega
      imodintro
      iintro %ssl %fsl %sps %fps #G3 #G4 #G5 #G6
      ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ B1 G3
      ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ C1 G5
      subst h1 h2
      ihave %h1 := ownSlice_agree _ _ _ _ _ $$ B2 G4
      ihave %h2 := ownSlice_agree _ _ _ _ _ $$ C2 G6
      subst h1 h2
      iframe BD CD
theorem reqOpsRoC_is0 : ∀ (ps : List Loc) (cs : List ReqOpC), reqOpsOkM cs →
    ((reqOpsToM cs).map TxnOp.wireLen).sum < grpcMsgMax →
    reqOpsRoC (GF := GF) ps cs ∗ reqOpsBytesNil ps cs ⊢
      txn.requestOpsIs0 ps (reqOpsToM cs) ∗ delWiresAtT ps (reqOpsToM cs)
  | [], [], _, _ => by
    simp only [reqOpsRoC, reqOpsToM, txn.requestOpsIs0, delWiresAtT]
    iintro -; isplitl <;> itrivial
  | q :: qs, c :: cs, h, hw => by
    simp only [reqOpsOkM] at h
    simp only [reqOpsToM, List.map_cons, List.sum_cons] at hw
    simp only [reqOpsRoC, reqOpsBytesNil, reqOpsToM, txn.requestOpsIs0, delWiresAtT]
    iintro ⟨⟨A, B⟩, #NA, #NB⟩
    ihave ⟨#A, #DA⟩ := reqOpRoC_is0 q c h.1 (by omega) $$ [$A $NA]
    ihave ⟨#B, #DB⟩ := reqOpsRoC_is0 qs cs h.2 (by omega) $$ [$B $NB]
    iframe A B DA DB
  | [], _ :: _, _, _ => by simp only [reqOpsRoC]; iintro ⟨%h, -⟩; exact h.elim
  | _ :: _, [], _, _ => by simp only [reqOpsRoC]; iintro ⟨%h, -⟩; exact h.elim
end

/-! ## The received requests -/

/-- **A received range request gives the server's predicate and the frozen message.** -/
theorem rangeReqRecvU_is (r : Loc) (o : OpFull) :
    rangeReqRecvU (GF := GF) r o ⊢ txn.rangeRequestIs r o ∗ ∃ c : RangeReqC, rangeReqRoC r c := by
  unfold rangeReqRecvU
  simp only [pbRangeReqC_roC]
  iintro ⟨%c, #H, #N, %hc⟩
  obtain ⟨rfl, hw, -, -⟩ := hc
  have hk : c.key.length < grpcMsgMax := by rw [opWireLen_rangeReqToM] at hw; omega
  isplitl
  · iapply rangeReqRoC_is r c hk
    iframe H N
  · iexists c; iexact H

/-- **A received delete-range request gives the server's predicate.** -/
theorem delRangeReqRecvU_isU (r : Loc) (o : OpFull) :
    delRangeReqRecvU (GF := GF) r o ⊢ txn.deleteRangeRequestIsU r o := by
  unfold delRangeReqRecvU txn.deleteRangeRequestIsU
  simp only [pbDelRangeReqC_roC]
  iintro ⟨%c, #H, #N, %hc⟩
  obtain ⟨rfl, hw, -, -⟩ := hc
  have hk : c.key.length < grpcMsgMax := by rw [opWireLen_delRangeReqToM] at hw; omega
  isplitl
  · iapply delRangeReqRoC_is r c hk
    iframe H N
  · iexists c.uf
    iunfold delRangeReqRoC at H
    icases H with ⟨-, -, #Hm, -⟩
    iapply pbMsg_ufRo $$ Hm

/-! ## The unknown fields of a frozen transaction -/

theorem cmpsRoC_ufRo : ∀ (ps : List Loc) (cs : List CmpC),
    ([∗list] q;c ∈ ps;cs, cmpRoC (GF := GF) q c) ⊢ [∗list] q;c ∈ ps;cs, pbUfRo etcdserverpb.Compare q c.uf :=
  fun ps cs => BigSepL2.bigSepL2_mono fun _ _ => by
    unfold cmpRoC
    iintro ⟨-, -, H, -⟩
    iapply pbMsg_ufRo $$ H

mutual
theorem reqOpRoC_ufRo (l : Loc) : ∀ c : ReqOpC, reqOpRoC (GF := GF) l c ⊢ reqOpUfRo l c
  | ⟨o, uf⟩ => by
    simp only [reqOpRoC, reqOpUfRo]
    iintro ⟨-, ⟨%iv, #HR, H⟩, #Hm, -⟩
    isplitr
    · iapply pbMsg_ufRo $$ Hm
    iexists iv
    iframe HR
    iapply reqOpURo_ufRo iv o $$ H
theorem reqOpURo_ufRo (iv : GoInterface) : ∀ o : Option ReqOpU, reqOpURo (GF := GF) iv o ⊢ reqOpUUfRo iv o
  | none => by simp only [reqOpURo, reqOpUUfRo]; iintro H; iexact H
  | some (.range r) => by
    simp only [reqOpURo, reqOpUUfRo, rangeReqRoC]
    iintro ⟨%w, %q, %h, #HW, -, -, #Hm, -⟩
    iexists w, q
    iframe HW
    isplitr
    · ipureintro; exact h.1
    iapply pbMsg_ufRo $$ Hm
  | some (.put r) => by
    simp only [reqOpURo, reqOpUUfRo, putReqRoC]
    iintro ⟨%w, %q, %h, #HW, -, -, #Hm, -⟩
    iexists w, q
    iframe HW
    isplitr
    · ipureintro; exact h.1
    iapply pbMsg_ufRo $$ Hm
  | some (.delRange r) => by
    simp only [reqOpURo, reqOpUUfRo, delRangeReqRoC]
    iintro ⟨%w, %q, %h, #HW, -, -, #Hm, -⟩
    iexists w, q
    iframe HW
    isplitr
    · ipureintro; exact h.1
    iapply pbMsg_ufRo $$ Hm
  | some (.txn t) => by
    simp only [reqOpURo, reqOpUUfRo]
    iintro ⟨%w, %q, %h, #HW, H⟩
    iexists w, q
    iframe HW
    isplitr
    · ipureintro; exact h.1
    iapply txnReqRoC_ufRo q t $$ H
theorem txnReqRoC_ufRo (l : Loc) : ∀ t : TxnReqC, txnReqRoC (GF := GF) l t ⊢ txnReqUfRo l t
  | .mk cs ss fs uf => by
    simp only [txnReqRoC, txnReqUfRo]
    iintro ⟨-, ⟨⟨%s1, %ps1, #A1, #A2, A3⟩, ⟨%s2, %ps2, #B1, #B2, B3⟩, ⟨%s3, %ps3, #C1, #C2, C3⟩⟩, #Hm, -⟩
    isplitr
    · iapply pbMsg_ufRo $$ Hm
    isplitl [A3]
    · iexists s1, ps1
      iframe A1 A2
      iapply cmpsRoC_ufRo $$ A3
    isplitl [B3]
    · iexists s2, ps2
      iframe B1 B2
      iapply reqOpsRoC_ufRo ps2 ss $$ B3
    · iexists s3, ps3
      iframe C1 C2
      iapply reqOpsRoC_ufRo ps3 fs $$ C3
theorem reqOpsRoC_ufRo : ∀ (ps : List Loc) (cs : List ReqOpC), reqOpsRoC (GF := GF) ps cs ⊢ reqOpsUfRo ps cs
  | [], [] => by simp only [reqOpsRoC, reqOpsUfRo]; iintro H; iexact H
  | q :: qs, c :: cs => by
    simp only [reqOpsRoC, reqOpsUfRo]
    iintro ⟨H1, H2⟩
    isplitl [H1]
    · iapply reqOpRoC_ufRo q c $$ H1
    · iapply reqOpsRoC_ufRo qs cs $$ H2
  | [], _ :: _ => by simp only [reqOpsRoC, reqOpsUfRo]; iintro H; iexact H
  | _ :: _, [] => by simp only [reqOpsRoC, reqOpsUfRo]; iintro H; iexact H
end

/-- **A received transaction request gives the server's predicate and its deletes' wire facts.** -/
theorem txnReqRecvU_is0U (r : Loc) (t : TxnModel) :
    txnReqRecvU (GF := GF) r t ⊢ txn.txnRequestIs0U r t ∗ txnWireOk r t := by
  unfold txnReqRecvU txn.txnRequestIs0U
  simp only [pbTxnReqC_roC]
  iintro ⟨%c, #H, #N, %hc⟩
  obtain ⟨rfl, hok, hw, -⟩ := hc
  ihave ⟨#HT, #HD⟩ := txnReqRoC_is0 r c hok hw $$ [$H $N]
  iframe HT HD
  iexists c
  iapply txnReqRoC_ufRo r c $$ H

end defs

end EtcdGrove
end Perennial
