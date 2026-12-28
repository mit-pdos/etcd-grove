/-
**`TxnRequest`'s request model is satisfiable** (stage A, CP1; the Scope's V for `ProtoMsg`): `pbTxnRequestT`,
the codec's model `pbTxnRequestU` (`TxnReqCodec.lean`: the message held by its content through protobuf's
instance) with its normalizing store `txnReqTree`, and `pbTxnRequestT_reqSat : pbTxnRequestT.ReqSat`.

- **The store** is a mutual tree over the transaction model: the request's comparisons
  (`cmpTree`: `Result`, `Target`, `Key`, `RangeEnd` `nil` if empty, the operand's oneof wrapper of
  the target's kind, always allocated), its `Success` and `Failure` operations (`reqOpTree`: a
  `RequestOp` whose oneof wraps a fresh `RangeRequest`, `PutRequest`, `DeleteRangeRequest` or, for a
  nested transaction, a fresh `TxnRequest` built the same way, recursively), each slice `nil` if
  empty. A put is stored from the model's `TxnOp` (`putOfOp`: the request `putTxnOp` maps back to
  it, without `PrevKv`, which the model forgets); a get and a delete from their `OpFull`, read
  back (`getStrct`, `delStrct`).
- **What the sender gives the store** (pure, `OpsOk`, by `reqOpToM_opOk`): each get's `OpFull` is a range
  request's, each delete's a delete request's, each comparison's unused operand empty, and, from the request's
  `wireLen` premise (`txnWireLen t < grpcMsgMax`), every key shorter than `2 ^ 32`.
- **What the store builds** is what protobuf-go's decoder leaves (`txnReqDecSt`: every struct owned, its empty
  `Key` and `RangeEnd` fields `nil`), of a content reading back as the model; frozen at once at the end
  (`txnReqDecSt_dec`, `txnReqDecC_freeze`), it is the receive side (`txnReqRecvU`). What a server reads off it is
  `ReqRecv.lean`'s `txnReqRecvU_is0U`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKV
public import Proof.go_etcd_io.etcd.client.v3.TxnFrozenView
public import Proof.go_etcd_io.etcd.client.v3.ReqRecv
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeTxn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

/-! ## What the sender gives the store (pure) -/

/-- A get's `OpFull` is a range request's (`rangeReqAt`'s). -/
def GetOk (o : OpFull) : Prop :=
  ∃ (k e : GoString) (rev limit : w64) (order target : w32) (ser ko co : Bool)
    (minM maxM minC maxC : w64), o = txn.rangeOpOf k e rev limit order target ser ko co minM maxM minC maxC

/-- A delete's `OpFull` is a delete request's (`deleteReqAt`'s). -/
def DelOk (o : OpFull) : Prop := ∃ (k e : GoString) (pk : Bool), o = txn.deleteOpOf k e pk

/-- A put's key (the put requests' only bounded field). -/
def putKey : TxnOp → GoString
  | .put k _ _ => k
  | .putKeep k _ => k
  | .putIgnVal k _ => k
  | _ => []

mutual
/-- **An operation the store can build**: a get's and a delete's `OpFull` a request's, every key
shorter than `2 ^ 32`, at every depth. -/
def OpOk : TxnOp → Prop
  | .get o => GetOk o ∧ o.key.length < 2 ^ 32
  | .delete o => DelOk o ∧ o.key.length < 2 ^ 32
  | .txn cs ts es => (∀ c ∈ cs, c.key.length < 2 ^ 32 ∧ c.wireNorm) ∧ OpsOk ts ∧ OpsOk es
  | op => (putKey op).length < 2 ^ 32
/-- Each operation's `OpOk`. -/
def OpsOk : List TxnOp → Prop
  | [] => True
  | op :: ops => OpOk op ∧ OpsOk ops
end

theorem sum_lt_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h; simp; omega

/-! ## The store -/

theorem w32_of_w64_sext (x : w32) : W32 (uint.Z (W64 (sint.Z x))) = x := by
  word

/-- A get the sender holds is read back by its request's fields. -/
theorem getOk_eq {o : OpFull} (h : GetOk o) :
    o = txn.rangeOpOf o.key o.base.rangeEnd o.base.rev o.base.limit (W32 (uint.Z o.sortOrder))
      (W32 (uint.Z o.sortTarget)) o.base.serializable o.keysOnly o.base.countOnly o.base.minModRev
      o.base.maxModRev o.base.minCreateRev o.base.maxCreateRev := by
  obtain ⟨k, e, rev, limit, order, target, ser, ko, co, minM, maxM, minC, maxC, rfl⟩ := h
  simp only [txn.rangeOpOf, w32_of_w64_sext]
  rfl

/-- A delete the sender holds is read back by its request's fields. -/
theorem delOk_eq {o : OpFull} (h : DelOk o) : o = txn.deleteOpOf o.key o.base.rangeEnd o.base.prevKV := by
  obtain ⟨k, e, pk, rfl⟩ := h
  simp only [txn.deleteOpOf]
  rfl

/-- `putTxnOp` maps a put's stored request back to it. -/
theorem putTxnOp_putOfOp (op : TxnOp) (h1 : ∀ o, op ≠ .get o) (h2 : ∀ o, op ≠ .delete o)
    (h3 : ∀ cs ts es, op ≠ .txn cs ts es) : txn.putTxnOp (putOfOp op) = op := by
  cases op with
  | get o => exact absurd rfl (h1 o)
  | delete o => exact absurd rfl (h2 o)
  | txn cs ts es => exact absurd rfl (h3 cs ts es)
  | put k v l => simp [putOfOp, txn.putTxnOp, txn.putOpOf]
  | putKeep k v => simp [putOfOp, txn.putTxnOp, txn.putOpOf]
  | putIgnVal k l => cases l <;> simp [putOfOp, txn.putTxnOp, txn.putOpOf]

/-- What `rangeEndOf` reads of a stored range end (`nil` if empty). -/
theorem rangeEndOf_stored (sl : GoSlice) (e : GoString) (hnil : e = [] → sl = slice.nil)
    (hlen : e.length = sint.nat sl.len) : txn.rangeEndOf sl e = e ∧ (sl = slice.nil ∨ sl.len ≠ W64 0) := by
  by_cases he : e = []
  · subst he
    have := hnil rfl
    subst this
    simp [txn.rangeEndOf]
  · have hne : sl ≠ slice.nil := by
      intro h; subst h
      apply he; apply List.eq_nil_of_length_eq_zero; rw [hlen]; rfl
    refine ⟨by simp [txn.rangeEndOf, hne, he], Or.inr ?_⟩
    intro h0
    apply he; apply List.eq_nil_of_length_eq_zero; rw [hlen, h0]; rfl

/-- A stored key's length bound (`requestOpIs`'s `sint.Z len < 2 ^ 63 - 1`). -/
theorem len_bound (sl : GoSlice) (e : GoString) (hk : e.length < 2 ^ 32)
    (hlen : e.length = sint.nat sl.len) : sint.Z sl.len < 2 ^ 63 - 1 := by
  have e1 : sint.nat sl.len = (sint.Z sl.len).toNat := rfl
  rw [e1] at hlen
  generalize sint.Z sl.len = n at hlen ⊢
  omega

/-! ## The store's WPs -/

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- A stored `bytes` field, frozen, read back. -/
theorem bytes_freeze (sl : GoSlice) (e : GoString) (hnil : e = [] → sl = slice.nil) :
    (sl ↦* e : IProp GF) ⊢ |={⊤}=> sl ↦*□ e ∗
      ⌜txn.rangeEndOf sl e = e ∧ (sl = slice.nil ∨ sl.len ≠ W64 0) ∧ e.length = sint.nat sl.len ∧
        0 ≤ sint.Z sl.len⌝ := by
  iintro H
  ihave %Hl := ownSlice_len _ _ _ $$ H
  imod ownSlice_persist _ _ _ $$ H with #H
  imodintro
  iframe H
  ipureintro
  exact ⟨(rangeEndOf_stored sl e hnil Hl.1).1, (rangeEndOf_stored sl e hnil Hl.1).2, Hl.1, Hl.2⟩

/-- A stored range end (`treeWp_bytes`: `nil` if empty) is `nil` or not empty (the request
predicates' last conjunct, `txn.rangeEndOf_ok`). -/
theorem endOk_of_nil (sl : GoSlice) (e : GoString) (hnil : e = [] → sl = slice.nil) :
    sl = slice.nil ∨ e ≠ [] := by
  by_cases h : e = []
  · exact Or.inl (hnil h)
  · exact Or.inr h

/-! ### Repeated fields with a precondition -/

/-- **Trees of typed results, one per element satisfying `P`.** -/
theorem treeWpL_mapP {A V : Type} (f : A → VTree) (Q : A → V → IProp GF) (P : A → Prop)
    (hf : ∀ a, P a → ∀ Φ : val → IProp GF, (∀ x : V, Q a x -∗ Φ #x) ⊢ treeWp (f a) Φ) :
    ∀ (ys : List A), (∀ a ∈ ys, P a) → ∀ (acc : List val) (Ψ : List val → IProp GF),
    (∀ xs : List V, ([∗list] a;x ∈ ys;xs, Q a x) -∗ Ψ (acc ++ xs.map fun x => #x)) ⊢
      treeWpL (ys.map f) acc Ψ
  | [], _, acc, Ψ => by
    simp only [List.map_nil, treeWpL]
    iintro H
    ihave H := H $$ %([] : List V)
    simp only [List.map_nil, List.append_nil]
    iapply H
    iempintro
  | a :: ys, hP, acc, Ψ => by
    simp only [List.map_cons, treeWpL]
    iintro HΨ
    iapply hf a (hP a (List.mem_cons_self ..))
    iintro %x Hx
    isplitr
    · ipureintro; exact isPanic_intoVal x
    iapply treeWpL_mapP f Q P hf ys (fun b hb => hP b (List.mem_cons_of_mem _ hb)) (acc ++ [(#x)]) Ψ
    iintro %xs Hxs
    ihave H := HΨ $$ %(x :: xs) [Hx Hxs]
    · iframe
    simp only [List.map_cons, List.append_assoc, List.singleton_append]
    iexact H

/-- **A repeated message field of trees**, given what the trees' values satisfy, `nil` if empty. -/
theorem treeWp_sliceL {A V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    [IntoValTyped (GF := GF) V ty] (ts : List VTree) (ys : List A) (Q : A → V → IProp GF)
    (hl : ts.length = ys.length)
    (hts : ∀ Ψ : List val → IProp GF,
      (∀ xs : List V, ([∗list] a;x ∈ ys;xs, Q a x) -∗ Ψ ([] ++ xs.map fun x => #x)) ⊢ treeWpL ts [] Ψ)
    (Φ : val → IProp GF) :
    (∀ (xs : List V) (sl : GoSlice), ⌜xs.length < 2 ^ 63 ∧ (xs = [] → sl = slice.nil)⌝ -∗
        ([∗list] a;x ∈ ys;xs, Q a x) -∗ sl ↦* xs -∗ ownSliceCap V sl (DFrac.own 1) -∗ Φ #sl) ⊢
      treeWp (sliceTree ty ts) Φ := by
  unfold sliceTree
  by_cases hts0 : ts = []
  · subst hts0
    have : ys = [] := List.eq_nil_of_length_eq_zero hl.symm
    subst this
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    simp only [treeWp]
    iintro H
    ihave Hs := ownSlice_nil (V := V) (GF := GF) (DFrac.own 1)
    ihave Hc := ownSliceCap_nil (V := V) (GF := GF)
    iapply H $$ %([] : List V) %slice.nil %(by simp) [] Hs Hc
    iempintro
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hts0)]
    simp only [treeWp]
    iintro H
    iapply hts
    iintro %xs Hxs
    ihave %Hl := BigSepL2.bigSepL2_length $$ Hxs
    simp only [List.nil_append]
    have hl' : ts.length = xs.length := hl.trans Hl
    rw [hl']
    iapply wp_sliceLit_vals xs Φ
    iintro %sl %Hlen Hs Hc
    have hys : ys ≠ [] := fun h => hts0 (List.eq_nil_of_length_eq_zero (by rw [hl, h]; rfl))
    iapply H $$ %xs %sl %(⟨Hlen, fun h => by subst h; exact absurd (List.eq_nil_of_length_eq_zero Hl) hys⟩ :
      xs.length < 2 ^ 63 ∧ (xs = [] → sl = slice.nil)) Hxs Hs Hc

theorem comparesIs_of_sepL2 (cs : List CmpModel) (ps : List Loc) :
    ([∗list] c;p ∈ cs;ps, txn.compareIs (GF := GF) p c) ⊢ txn.comparesIs ps cs := by
  iintro #H
  ihave %Hl := BigSepL2.bigSepL2_length $$ H
  unfold txn.comparesIs
  isplitr
  · ipureintro; exact Hl.symm
  imodintro
  iintro %i %p %c %Hp %Hc
  iapply (BigSepL2.bigSepL2_lookup Hc Hp) $$ H

end wps

section stores
open Iris.ProofMode EtcdPb
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

/-! ## The contents a store builds -/

theorem cmpTarget_code_inv (t : CmpTarget) : cmpTargetOfCode t.code = t := by cases t <;> decide
theorem cmpOp_code_inv (o : CmpOp) : cmpOpOfCode o.code = o := by cases o <;> decide

/-- The oneof a comparison's store builds. -/
def cmpTUOfM (c : CmpModel) : CmpTU :=
  match c.target with
  | .value => .value c.val
  | .version => .version c.num
  | .create => .createRevision c.num
  | .mod => .modRevision c.num
  | .lease => .lease c.num

def cmpOfM (c : CmpModel) : CmpC := ⟨c.op.code, c.target.code, c.key, c.rangeEnd, some (cmpTUOfM c), []⟩

theorem cmpOfM_toM (c : CmpModel) (h : c.wireNorm) : cmpToM (cmpOfM c) = c := by
  rcases c with ⟨k, e, t, o, n, v⟩
  cases t <;> simp_all [cmpToM, cmpOfM, cmpTUOfM, cmpTarget_code_inv, cmpOp_code_inv, cmpTUNum, cmpTUVal,
    CmpModel.wireNorm]

theorem cmpOfM_ok (c : CmpModel) : cmpOkM (cmpOfM c) := by
  rcases c with ⟨k, e, t, o, n, v⟩
  cases t <;> simp [cmpOkM, cmpOfM, cmpTUOfM, cmpTarget_code_inv, cmpOp_code_inv, cmpTUFits]

/-- A sent comparison pins its unused operand. -/
theorem cmpToM_wireNorm (x : CmpC) (h : cmpOkM x) : (cmpToM x).wireNorm := by
  obtain ⟨-, -, hf⟩ := h
  unfold CmpModel.wireNorm cmpToM
  dsimp only
  generalize cmpTargetOfCode x.target = t at hf ⊢
  rcases x with ⟨a, b, c, d, u, e⟩
  dsimp only at hf ⊢
  rcases u with _ | (u | u | u | u | u) <;> cases t <;> simp_all [cmpTUFits, cmpTUNum, cmpTUVal]

def rangeOfM (o : OpFull) : RangeReqC :=
  { key := o.key, rangeEnd := o.base.rangeEnd, limit := o.base.limit, revision := o.base.rev,
    sortOrder := W32 (uint.Z o.sortOrder), sortTarget := W32 (uint.Z o.sortTarget),
    serializable := o.base.serializable, keysOnly := o.keysOnly, countOnly := o.base.countOnly,
    minModRevision := o.base.minModRev, maxModRevision := o.base.maxModRev,
    minCreateRevision := o.base.minCreateRev, maxCreateRevision := o.base.maxCreateRev, uf := [] }

theorem rangeOfM_toM (o : OpFull) (h : GetOk o) : rangeReqToM (rangeOfM o) = o := (getOk_eq h).symm

def delOfM (o : OpFull) : DelRangeReqC := ⟨o.key, o.base.rangeEnd, o.base.prevKV, []⟩

theorem delOfM_toM (o : OpFull) (h : DelOk o) : delRangeReqToM (delOfM o) = o := (delOk_eq h).symm

def putOfM (op : TxnOp) : PutReqC :=
  { key := (putOfOp op).key, value := (putOfOp op).val, lease := (putOfOp op).leaseID,
    prevKv := (putOfOp op).base.prevKV, ignoreValue := (putOfOp op).ignoreValue,
    ignoreLease := (putOfOp op).ignoreLease, uf := [] }

theorem putOfM_toM (op : TxnOp) : putReqToM (putOfM op) = putOfOp op := by
  unfold putOfM putReqToM putOfOp; split <;> rfl

theorem putOfM_ok (op : TxnOp) : (putOfM op).ignoreValue = true → (putOfM op).value = [] := by
  cases op with
  | putIgnVal k l => cases l <;> simp [putOfM, putOfOp, txn.putOpOf]
  | _ => simp [putOfM, putOfOp, txn.putOpOf]

theorem putTxnOp_opOk (o : OpFull) (h : o.key.length < 2 ^ 32) : OpOk (txn.putTxnOp o) := by
  unfold txn.putTxnOp
  split
  · simpa only [OpOk, putKey] using h
  · split <;> simpa only [OpOk, putKey] using h

mutual
/-- **A sent operation is one the store can build**, given the request's bound. -/
theorem reqOpToM_opOk : ∀ c : ReqOpC, reqOpOkM c → (reqOpToM c).wireLen < 2 ^ 32 → OpOk (reqOpToM c)
  | ⟨none, _⟩, h, _ => by simp only [reqOpOkM] at h
  | ⟨some (.range r), _⟩, _, hw => by
    simp only [reqOpToM, TxnOp.wireLen, opWireLen] at hw
    simp only [reqOpToM, OpOk]
    exact ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩, by omega⟩
  | ⟨some (.put r), _⟩, _, hw => by
    simp only [reqOpToM] at hw ⊢
    exact putTxnOp_opOk _ (by have := putTxnOp_key_le (putReqToM r); omega)
  | ⟨some (.delRange r), _⟩, _, hw => by
    simp only [reqOpToM, TxnOp.wireLen, opWireLen] at hw
    simp only [reqOpToM, OpOk]
    exact ⟨⟨_, _, _, rfl⟩, by omega⟩
  | ⟨some (.txn (.mk cs ss fs uf)), _⟩, h, hw => by
    simp only [reqOpOkM, txnReqOkM] at h
    simp only [reqOpToM, txnReqToM] at hw ⊢
    rw [TxnOp.wireLen_txn] at hw
    simp only [OpOk]
    exact ⟨cmpsToM_ok cs h.1 (by omega), reqOpsToM_opsOk ss h.2.1 (by omega), reqOpsToM_opsOk fs h.2.2 (by omega)⟩
theorem reqOpsToM_opsOk : ∀ cs : List ReqOpC, reqOpsOkM cs → ((reqOpsToM cs).map TxnOp.wireLen).sum < 2 ^ 32 →
    OpsOk (reqOpsToM cs)
  | [], _, _ => by simp only [reqOpsToM, OpsOk]
  | c :: cs, h, hw => by
    simp only [reqOpsOkM] at h
    simp only [reqOpsToM, List.map_cons, List.sum_cons] at hw
    simp only [reqOpsToM, OpsOk]
    exact ⟨reqOpToM_opOk c h.1 (by omega), reqOpsToM_opsOk cs h.2 (by omega)⟩
theorem cmpsToM_ok (cs : List CmpC) (h : ∀ x ∈ cs, cmpOkM x)
    (hw : ((cs.map cmpToM).map cmpWireLen).sum < 2 ^ 32) :
    ∀ c ∈ cs.map cmpToM, c.key.length < 2 ^ 32 ∧ c.wireNorm := by
  intro c hc
  have h1 := Nat.lt_of_le_of_lt (sum_lt_of_mem (List.mem_map_of_mem (f := cmpWireLen) hc)) hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  refine ⟨?_, cmpToM_wireNorm x (h x hx)⟩
  simp only [cmpWireLen] at h1; omega
end

section wpsDec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## The store's WPs: what it builds is what the decoder leaves (`…DecSt`) -/

theorem treeWp_unionDec (c : CmpModel) (Φ : val → IProp GF) :
    (∀ w : Loc, cmpTUAt (interface.mkOk (unionTy c.target) #w) (DFrac.own 1) (DFrac.own 1) (some (cmpTUOfM c)) -∗ Φ #w) ⊢
      treeWp (unionTree c) Φ := by
  iintro H
  rcases c with ⟨key, re, target, op, num, val⟩
  cases target with
  | value =>
    simp only [unionTree, unionTy, cmpTUOfM]
    iapply (treeWp_ptr_fupd (V := etcdserverpb.Compare_Value))
    simp only [treeWp, treeWpL]
    iapply treeWp_bytes
    iintro %vsl %Hv Hvs -
    isplitr
    · ipureintro; exact isPanic_intoVal vsl
    simp [litBody, strctKes, kesσ, envσ]
    repeat (isplitr; · ipureintro; trivial)
    wp_auto
    iexists _
    isplitr
    · ipureintro; rfl
    iintro %w Hw
    imodintro
    iapply H $$ %w
    iapply cmpTUAt_value_intro w vsl val $$ Hw Hvs
  | version =>
    simp only [unionTree, unionTy, cmpTUOfM]
    iapply (treeWp_ptr_fupd (V := etcdserverpb.Compare_Version))
    simp only [treeWp, treeWpL, isPanic_intoVal]
    simp [litBody, strctKes, kesσ, envσ]
    repeat (isplitr; · ipureintro; trivial)
    wp_auto
    iexists _
    isplitr
    · ipureintro; rfl
    iintro %w Hw
    imodintro
    iapply H $$ %w
    iapply cmpTUAt_version_intro w num (DFrac.own 1) $$ Hw
  | create =>
    simp only [unionTree, unionTy, cmpTUOfM]
    iapply (treeWp_ptr_fupd (V := etcdserverpb.Compare_CreateRevision))
    simp only [treeWp, treeWpL, isPanic_intoVal]
    simp [litBody, strctKes, kesσ, envσ]
    repeat (isplitr; · ipureintro; trivial)
    wp_auto
    iexists _
    isplitr
    · ipureintro; rfl
    iintro %w Hw
    imodintro
    iapply H $$ %w
    iapply cmpTUAt_createRevision_intro w num (DFrac.own 1) $$ Hw
  | mod =>
    simp only [unionTree, unionTy, cmpTUOfM]
    iapply (treeWp_ptr_fupd (V := etcdserverpb.Compare_ModRevision))
    simp only [treeWp, treeWpL, isPanic_intoVal]
    simp [litBody, strctKes, kesσ, envσ]
    repeat (isplitr; · ipureintro; trivial)
    wp_auto
    iexists _
    isplitr
    · ipureintro; rfl
    iintro %w Hw
    imodintro
    iapply H $$ %w
    iapply cmpTUAt_modRevision_intro w num (DFrac.own 1) $$ Hw
  | lease =>
    simp only [unionTree, unionTy, cmpTUOfM]
    iapply (treeWp_ptr_fupd (V := etcdserverpb.Compare_Lease))
    simp only [treeWp, treeWpL, isPanic_intoVal]
    simp [litBody, strctKes, kesσ, envσ]
    repeat (isplitr; · ipureintro; trivial)
    wp_auto
    iexists _
    isplitr
    · ipureintro; rfl
    iintro %w Hw
    imodintro
    iapply H $$ %w
    iapply cmpTUAt_lease_intro w num (DFrac.own 1) $$ Hw

/-- **A comparison, stored.** -/
theorem treeWp_cmpDec (c : CmpModel) (Φ : val → IProp GF) :
    (∀ q : Loc, cmpDecSt q (cmpOfM c) -∗ Φ #q) ⊢ treeWp (cmpTree c) Φ := by
  iintro H
  unfold cmpTree
  iapply (treeWp_ptr_fupd (V := etcdserverpb.Compare))
  simp only [treeWp, treeWpL]
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  iapply treeWp_bytes
  iintro %ksl %Hk Hks -
  isplitr
  · ipureintro; exact isPanic_intoVal ksl
  iapply treeWp_unionDec
  iintro %w Hu
  isplitr
  · ipureintro; exact isPanic_intoVal w
  iapply treeWp_bytes
  iintro %esl %He Hes -
  isplitr
  · ipureintro; exact isPanic_intoVal esl
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  have hT : ∀ x : go.GoType, True := fun _ => trivial
  cases ht : c.target <;> simp only [unionTy, ht] <;>
  ( wp_auto
    iexists _
    isplitr
    · ipureintro; rfl
    iintro %q Hq
    imodintro
    iapply H $$ %q
    unfold cmpDecSt bytesNilOwn cmpOfM
    iexists _
    iframe Hq Hks Hes Hu
    ihave Hn := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
    ihave Hc := ownSliceCap_nil (V := w8) (GF := GF)
    iframe Hn Hc
    ipureintro
    exact ⟨Hk.2, He.2, rfl, by simp [ht]⟩ )

/-- **A get's request, stored.** -/
theorem treeWp_getDec (o : OpFull) (Φ : val → IProp GF) :
    (∀ r : Loc, rangeReqDecSt r (rangeOfM o) -∗ Φ #r) ⊢
      treeWp (.ptr etcdserverpb.RangeRequest.ty (getStrct o)) Φ := by
  iintro H
  iapply (treeWp_ptr_fupd (V := etcdserverpb.RangeRequest))
  simp only [getStrct, treeWp, treeWpL]
  iapply treeWp_bytes
  iintro %ksl %Hk Hks -
  isplitr
  · ipureintro; exact isPanic_intoVal ksl
  iapply treeWp_bytes
  iintro %esl %He Hes -
  isplitr
  · ipureintro; exact isPanic_intoVal esl
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  imodintro
  iapply H
  unfold rangeReqDecSt bytesNilOwn rangeOfM
  iexists _
  iframe Hp Hks Hes
  ihave Hn := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hc := ownSliceCap_nil (V := w8) (GF := GF)
  iframe Hn Hc
  ipureintro
  exact ⟨Hk.2, He.2, by simp⟩

/-- **A delete's request, stored.** -/
theorem treeWp_delDec (o : OpFull) (Φ : val → IProp GF) :
    (∀ r : Loc, delRangeReqDecSt r (delOfM o) -∗ Φ #r) ⊢
      treeWp (.ptr etcdserverpb.DeleteRangeRequest.ty (delStrct o)) Φ := by
  iintro H
  iapply (treeWp_ptr_fupd (V := etcdserverpb.DeleteRangeRequest))
  simp only [delStrct, treeWp, treeWpL]
  iapply treeWp_bytes
  iintro %ksl %Hk Hks -
  isplitr
  · ipureintro; exact isPanic_intoVal ksl
  iapply treeWp_bytes
  iintro %esl %He Hes -
  isplitr
  · ipureintro; exact isPanic_intoVal esl
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  imodintro
  iapply H
  unfold delRangeReqDecSt bytesNilOwn delOfM
  iexists _
  iframe Hp Hks Hes
  ihave Hn := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hc := ownSliceCap_nil (V := w8) (GF := GF)
  iframe Hn Hc
  ipureintro
  exact ⟨Hk.2, He.2, by simp⟩

/-- **A put's request, stored.** -/
theorem treeWp_putDec (op : TxnOp) (Φ : val → IProp GF) :
    (∀ r : Loc, putReqDecSt r (putOfM op) -∗ Φ #r) ⊢
      treeWp (.ptr etcdserverpb.PutRequest.ty (putReqTree (putOfOp op))) Φ := by
  iintro H
  iapply (treeWp_ptr_fupd (V := etcdserverpb.PutRequest))
  simp only [putReqTree, treeWp, treeWpL]
  iapply treeWp_bytes
  iintro %ksl %Hk Hks -
  isplitr
  · ipureintro; exact isPanic_intoVal ksl
  iapply treeWp_bytes
  iintro %vsl %Hv Hvs -
  isplitr
  · ipureintro; exact isPanic_intoVal vsl
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  imodintro
  iapply H
  unfold putReqDecSt putOfM
  iexists _
  iframe Hp Hks Hvs
  ihave Hn := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hc := ownSliceCap_nil (V := w8) (GF := GF)
  iframe Hn Hc
  ipureintro
  simp

/-- **A `RequestOp` wrapping a fresh `RequestRange`**, as the decoder leaves it. -/
theorem treeWpS_wrapRange (inner : VTree) (P : RangeReqC → Prop)
    (hin : ∀ Ψ : val → IProp GF, (∀ r : Loc, (∃ c, rangeReqDecSt r c ∗ ⌜P c⌝) -∗ Ψ #r) ⊢ treeWp inner Ψ) (Φ : val → IProp GF) :
    (∀ p : Loc, (∃ c, reqOpDecSt p ⟨some (.range c), []⟩ ∗ ⌜P c⌝) -∗ Φ #p) ⊢
      treeWp (wrapTree etcdserverpb.RequestOp_RequestRange.ty go!"RequestRange" etcdserverpb.RangeRequest.ty inner) Φ := by
  iintro H
  unfold wrapTree
  iapply (treeWp_ptr_fupd (V := etcdserverpb.RequestOp))
  simp only [treeWp.eq_4, treeWpL.eq_2, treeWpL.eq_1]
  iapply (treeWp_ptr_fupd (V := etcdserverpb.RequestOp_RequestRange))
  simp only [treeWp.eq_4, treeWpL.eq_2, treeWpL.eq_1]
  iapply hin
  iintro %r Hr
  isplitr
  · ipureintro; exact isPanic_intoVal r
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %w Hw
  ihave %Hwn := typedPointsto_not_null $$ Hw
  icases typedPointsto_split _ _ _ $$ Hw with Hw
  simp only [TypedPointsto.typedPointstoDef]
  icases Hw with ⟨HW, -⟩
  imodintro
  repeat (isplitr; · ipureintro; first | trivial | exact isPanic_intoVal w)
  try simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  imodintro
  iapply H $$ %p
  icases Hr with ⟨%c, Hr, %hc⟩
  iexists c
  isplitl
  · simp only [reqOpDecSt, reqOpUDec]
    iexists _
    iframe Hp
    ihave Hn := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
    ihave Hk := ownSliceCap_nil (V := w8) (GF := GF)
    iframe Hn Hk
    iexists w, r
    iframe HW Hr
    ipureintro; exact ⟨rfl, Hwn⟩
  · ipureintro; exact hc

/-- **A `RequestOp` wrapping a fresh `RequestPut`**, as the decoder leaves it. -/
theorem treeWpS_wrapPut (inner : VTree) (P : PutReqC → Prop)
    (hin : ∀ Ψ : val → IProp GF, (∀ r : Loc, (∃ c, putReqDecSt r c ∗ ⌜P c⌝) -∗ Ψ #r) ⊢ treeWp inner Ψ) (Φ : val → IProp GF) :
    (∀ p : Loc, (∃ c, reqOpDecSt p ⟨some (.put c), []⟩ ∗ ⌜P c⌝) -∗ Φ #p) ⊢
      treeWp (wrapTree etcdserverpb.RequestOp_RequestPut.ty go!"RequestPut" etcdserverpb.PutRequest.ty inner) Φ := by
  iintro H
  unfold wrapTree
  iapply (treeWp_ptr_fupd (V := etcdserverpb.RequestOp))
  simp only [treeWp.eq_4, treeWpL.eq_2, treeWpL.eq_1]
  iapply (treeWp_ptr_fupd (V := etcdserverpb.RequestOp_RequestPut))
  simp only [treeWp.eq_4, treeWpL.eq_2, treeWpL.eq_1]
  iapply hin
  iintro %r Hr
  isplitr
  · ipureintro; exact isPanic_intoVal r
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %w Hw
  ihave %Hwn := typedPointsto_not_null $$ Hw
  icases typedPointsto_split _ _ _ $$ Hw with Hw
  simp only [TypedPointsto.typedPointstoDef]
  icases Hw with ⟨HW, -⟩
  imodintro
  repeat (isplitr; · ipureintro; first | trivial | exact isPanic_intoVal w)
  try simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  imodintro
  iapply H $$ %p
  icases Hr with ⟨%c, Hr, %hc⟩
  iexists c
  isplitl
  · simp only [reqOpDecSt, reqOpUDec]
    iexists _
    iframe Hp
    ihave Hn := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
    ihave Hk := ownSliceCap_nil (V := w8) (GF := GF)
    iframe Hn Hk
    iexists w, r
    iframe HW Hr
    ipureintro; exact ⟨rfl, Hwn⟩
  · ipureintro; exact hc

/-- **A `RequestOp` wrapping a fresh `RequestDeleteRange`**, as the decoder leaves it. -/
theorem treeWpS_wrapDeleteRange (inner : VTree) (P : DelRangeReqC → Prop)
    (hin : ∀ Ψ : val → IProp GF, (∀ r : Loc, (∃ c, delRangeReqDecSt r c ∗ ⌜P c⌝) -∗ Ψ #r) ⊢ treeWp inner Ψ) (Φ : val → IProp GF) :
    (∀ p : Loc, (∃ c, reqOpDecSt p ⟨some (.delRange c), []⟩ ∗ ⌜P c⌝) -∗ Φ #p) ⊢
      treeWp (wrapTree etcdserverpb.RequestOp_RequestDeleteRange.ty go!"RequestDeleteRange" etcdserverpb.DeleteRangeRequest.ty inner) Φ := by
  iintro H
  unfold wrapTree
  iapply (treeWp_ptr_fupd (V := etcdserverpb.RequestOp))
  simp only [treeWp.eq_4, treeWpL.eq_2, treeWpL.eq_1]
  iapply (treeWp_ptr_fupd (V := etcdserverpb.RequestOp_RequestDeleteRange))
  simp only [treeWp.eq_4, treeWpL.eq_2, treeWpL.eq_1]
  iapply hin
  iintro %r Hr
  isplitr
  · ipureintro; exact isPanic_intoVal r
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %w Hw
  ihave %Hwn := typedPointsto_not_null $$ Hw
  icases typedPointsto_split _ _ _ $$ Hw with Hw
  simp only [TypedPointsto.typedPointstoDef]
  icases Hw with ⟨HW, -⟩
  imodintro
  repeat (isplitr; · ipureintro; first | trivial | exact isPanic_intoVal w)
  try simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  imodintro
  iapply H $$ %p
  icases Hr with ⟨%c, Hr, %hc⟩
  iexists c
  isplitl
  · simp only [reqOpDecSt, reqOpUDec]
    iexists _
    iframe Hp
    ihave Hn := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
    ihave Hk := ownSliceCap_nil (V := w8) (GF := GF)
    iframe Hn Hk
    iexists w, r
    iframe HW Hr
    ipureintro; exact ⟨rfl, Hwn⟩
  · ipureintro; exact hc

/-- **A `RequestOp` wrapping a fresh `RequestTxn`**, as the decoder leaves it. -/
theorem treeWpS_wrapTxn (inner : VTree) (P : TxnReqC → Prop)
    (hin : ∀ Ψ : val → IProp GF, (∀ r : Loc, (∃ c, txnReqDecSt r c ∗ ⌜P c⌝) -∗ Ψ #r) ⊢ treeWp inner Ψ) (Φ : val → IProp GF) :
    (∀ p : Loc, (∃ c, reqOpDecSt p ⟨some (.txn c), []⟩ ∗ ⌜P c⌝) -∗ Φ #p) ⊢
      treeWp (wrapTree etcdserverpb.RequestOp_RequestTxn.ty go!"RequestTxn" etcdserverpb.TxnRequest.ty inner) Φ := by
  iintro H
  unfold wrapTree
  iapply (treeWp_ptr_fupd (V := etcdserverpb.RequestOp))
  simp only [treeWp.eq_4, treeWpL.eq_2, treeWpL.eq_1]
  iapply (treeWp_ptr_fupd (V := etcdserverpb.RequestOp_RequestTxn))
  simp only [treeWp.eq_4, treeWpL.eq_2, treeWpL.eq_1]
  iapply hin
  iintro %r Hr
  isplitr
  · ipureintro; exact isPanic_intoVal r
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %w Hw
  ihave %Hwn := typedPointsto_not_null $$ Hw
  icases typedPointsto_split _ _ _ $$ Hw with Hw
  simp only [TypedPointsto.typedPointstoDef]
  icases Hw with ⟨HW, -⟩
  imodintro
  repeat (isplitr; · ipureintro; first | trivial | exact isPanic_intoVal w)
  try simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  imodintro
  iapply H $$ %p
  icases Hr with ⟨%c, Hr, %hc⟩
  iexists c
  isplitl
  · simp only [reqOpDecSt, reqOpUDec]
    iexists _
    iframe Hp
    ihave Hn := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
    ihave Hk := ownSliceCap_nil (V := w8) (GF := GF)
    iframe Hn Hk
    iexists w, r
    iframe HW Hr
    ipureintro; exact ⟨rfl, Hwn⟩
  · ipureintro; exact hc


/-! ### No unknown fields, level by level -/

/-- No unknown fields at any level of an operation (`txnReqUfNil`'s part). -/
def reqOpUfNil (c : ReqOpC) : Prop := ∀ p ∈ reqOpLevels c, p.2 = []

theorem reqOpUfNil_iff (c : ReqOpC) : reqOpUfNil c ↔ c.uf = [] ∧ ∀ p ∈ reqOpULevels c.req, p.2 = [] := by
  simp only [reqOpUfNil, reqOpLevels_eq, List.forall_mem_cons]

theorem txnReqUfNil_iff (t : TxnReqC) : txnReqUfNil t ↔ t.uf = [] ∧ (∀ c ∈ t.compare, c.uf = []) ∧
    (∀ c ∈ t.success, reqOpUfNil c) ∧ (∀ c ∈ t.failure, reqOpUfNil c) := by
  simp only [txnReqUfNil, txnReqLevels_eq, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
    reqOpUfNil, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_ <;>
    exact ⟨fun h c hc p hp => h p (reqOpsLevels_mem.2 ⟨c, hc, hp⟩), fun h p hp => by
      obtain ⟨c, hc, hp⟩ := reqOpsLevels_mem.1 hp
      exact h c hc p hp⟩

theorem reqOpUUfNil_range (r : RangeReqC) (h : r.uf = []) : ∀ p ∈ reqOpULevels (some (.range r)), p.2 = [] := by
  simp [reqOpULevels, h]
theorem reqOpUUfNil_put (r : PutReqC) (h : r.uf = []) : ∀ p ∈ reqOpULevels (some (.put r)), p.2 = [] := by
  simp [reqOpULevels, h]
theorem reqOpUUfNil_delRange (r : DelRangeReqC) (h : r.uf = []) :
    ∀ p ∈ reqOpULevels (some (.delRange r)), p.2 = [] := by
  simp [reqOpULevels, h]

/-- What an operation's store gives: a decoded operation reading back as `op`, no unknown fields. -/
def opS (op : TxnOp) (x : Loc) : IProp GF :=
  iprop(∃ c : ReqOpC, reqOpDecSt x c ∗ ⌜reqOpToM c = op ∧ reqOpOkM c ∧ reqOpUfNil c⌝)

theorem opsS_join : ∀ (ops : List TxnOp) (ps : List Loc),
    ([∗list] op;p ∈ ops;ps, opS (GF := GF) op p) ⊢
      ∃ cs : List ReqOpC, reqOpsDecSt ps cs ∗ ⌜reqOpsToM cs = ops ∧ reqOpsOkM cs ∧ ∀ c ∈ cs, reqOpUfNil c⌝
  | [], [] => by
    iintro -; iexists []
    simp only [reqOpsDecSt, reqOpsToM, reqOpsOkM]
    ipureintro; simp
  | [], _ :: _ => by
    iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
  | _ :: _, [] => by
    iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
  | op :: ops, p :: ps => by
    iintro ⟨H12, Hs⟩
    iunfold opS at H12
    icases H12 with ⟨%c, H0, %h0⟩
    icases opsS_join ops ps $$ Hs with ⟨%cs, H5, %h5⟩
    iexists (c :: cs)
    simp only [reqOpsDecSt, reqOpsToM, reqOpsOkM]
    iframe H0 H5
    ipureintro
    refine ⟨by rw [h0.1, h5.1], ⟨h0.2.1, h5.2.1⟩, ?_⟩
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact h0.2.2
    · exact h5.2.2 d hd

theorem cmpsS_join : ∀ (cs : List CmpModel) (ps : List Loc),
    ([∗list] c;p ∈ cs;ps, cmpDecSt (GF := GF) p (cmpOfM c)) ⊢ [∗list] p;c ∈ ps;cs.map cmpOfM, cmpDecSt p c
  | [], [] => by
    simp only [List.map_nil]
    iintro -
    iapply (BigSepL2.bigSepL2_nil (Φ := fun _ p c => cmpDecSt (GF := GF) p c)).2
    itrivial
  | [], _ :: _ => by
    iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
  | _ :: _, [] => by
    iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
  | c :: cs, p :: ps => by
    iintro ⟨H1, Hs⟩
    simp only [List.map_cons]
    iapply (BigSepL2.bigSepL2_cons (PROP := IProp GF)).2
    iframe H1
    iapply cmpsS_join cs ps $$ Hs

/-- What a transaction's store gives. -/
def txnS (cs : List CmpModel) (ts es : List TxnOp) (x : Loc) : IProp GF :=
  iprop(∃ t : TxnReqC, txnReqDecSt x t ∗ ⌜txnReqToM t = ⟨cs, ts, es⟩ ∧ txnReqOkM t ∧ txnReqUfNil t⌝)

def BranchWpS (ops : List TxnOp) (bt : VTree) : Prop :=
  ∀ Φ : val → IProp GF,
    (∀ (xs : List Loc) (sl : GoSlice), ⌜xs.length < 2 ^ 63 ∧ (xs = [] → sl = slice.nil)⌝ -∗
      ([∗list] a;x ∈ ops;xs, opS a x) -∗ sl ↦* xs -∗ ownSliceCap Loc sl (DFrac.own 1) -∗ Φ #sl) ⊢
      treeWp bt Φ

/-- **A transaction request's fields, stored.** -/
theorem treeWp_txnStrctS (cs : List CmpModel) (ts es : List TxnOp) (tsT esT : VTree)
    (hcs : ∀ c ∈ cs, c.wireNorm) (hT : BranchWpS (GF := GF) ts tsT)
    (hE : BranchWpS (GF := GF) es esT) (Φ : val → IProp GF) :
    (∀ x : etcdserverpb.TxnRequest, (∀ p : Loc, p ↦ x -∗ txnS cs ts es p) -∗ Φ #x) ⊢
      treeWp (txnStrct cs tsT esT) Φ := by
  iintro H
  simp only [txnStrct, treeWp, treeWpL]
  iapply (treeWp_sliceL (V := Loc) (cs.map cmpTree) cs
    (fun c x => cmpDecSt (GF := GF) x (cmpOfM c))
    (by simp) (fun Ψ => treeWpL_mapP cmpTree _ (fun _ => True) (fun c _ Φ => treeWp_cmpDec c Φ) cs
      (fun _ _ => trivial) [] Ψ))
  iintro %cxs %csl %Hc Hcs Hcsl Hcc
  isplitr
  · ipureintro; exact isPanic_intoVal csl
  iapply (hT _)
  iintro %sxs %ssl %Hs Hss Hssl Hsc
  isplitr
  · ipureintro; exact isPanic_intoVal ssl
  iapply (hE _)
  iintro %fxs %fsl %Hf Hfs Hfsl Hfc
  isplitr
  · ipureintro; exact isPanic_intoVal fsl
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iapply H
  iintro %p Hp
  ihave Hcs := cmpsS_join cs cxs $$ Hcs
  icases opsS_join ts sxs $$ Hss with ⟨%ss, Hss, %hs⟩
  icases opsS_join es fxs $$ Hfs with ⟨%fs, Hfs, %hf⟩
  unfold txnS
  iexists (TxnReqC.mk (cs.map cmpOfM) ss fs [])
  isplitl
  · simp only [txnReqDecSt]
    iexists _
    iframe Hp
    ihave Hn := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
    ihave Hk := ownSliceCap_nil (V := w8) (GF := GF)
    isplitl [Hcs Hcsl Hcc]
    · iexists cxs; iframe Hcsl Hcc Hcs
    isplitl [Hss Hssl Hsc]
    · iexists sxs; iframe Hssl Hsc Hss
    isplitl [Hfs Hfsl Hfc]
    · iexists fxs; iframe Hfsl Hfc Hfs
    iframe Hn Hk
  ipureintro
  refine ⟨?_, ?_, ?_⟩
  · simp only [txnReqToM, hs.1, hf.1, List.map_map]
    congr 1
    refine (List.map_congr_left (g := id) fun c hc => cmpOfM_toM c (hcs c hc)).trans (List.map_id _)
  · simp only [txnReqOkM]
    refine ⟨fun x hx => ?_, hs.2.1, hf.2.1⟩
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact cmpOfM_ok c
  · refine (txnReqUfNil_iff _).2 ⟨rfl, fun x hx => ?_, hs.2.2, hf.2.2⟩
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 (show x ∈ cs.map cmpOfM from hx)
    rfl

theorem opS_put (op : TxnOp) (h1 : ∀ o, op ≠ .get o) (h2 : ∀ o, op ≠ .delete o) (h3 : ∀ cs ts es, op ≠ .txn cs ts es)
    (Φ : val → IProp GF) :
    (∀ p : Loc, opS op p -∗ Φ #p) ⊢
      treeWp (wrapTree etcdserverpb.RequestOp_RequestPut.ty go!"RequestPut"
        etcdserverpb.PutRequest.ty (.ptr etcdserverpb.PutRequest.ty (putReqTree (putOfOp op)))) Φ := by
  iintro H
  iapply (treeWpS_wrapPut _ (fun c => c = putOfM op) (fun Ψ => by
    iintro HΨ
    iapply (treeWp_putDec op Ψ)
    iintro %r Hr
    iapply HΨ
    iexists _; iframe Hr; ipureintro; rfl))
  iintro %p ⟨%c, Hc, %hc⟩
  subst hc
  iapply H
  unfold opS
  iexists _
  iframe Hc
  ipureintro
  refine ⟨?_, ?_, (reqOpUfNil_iff _).2 ⟨rfl, reqOpUUfNil_put _ rfl⟩⟩
  · simp only [reqOpToM, putOfM_toM]
    exact putTxnOp_putOfOp op h1 h2 h3
  · simp only [reqOpOkM]; exact putOfM_ok op

mutual
/-- **An operation, stored**, a nested transaction's recursively. -/
theorem treeWp_reqOpS : ∀ (op : TxnOp), OpOk op → ∀ Φ : val → IProp GF,
    (∀ p : Loc, opS op p -∗ Φ #p) ⊢ treeWp (reqOpTree op) Φ
  | .get o, hok, Φ => by
    simp only [OpOk] at hok
    iintro H
    simp only [reqOpTree]
    iapply (treeWpS_wrapRange _ (fun c => c = rangeOfM o) (fun Ψ => by
      iintro HΨ
      iapply (treeWp_getDec o Ψ)
      iintro %r Hr
      iapply HΨ
      iexists _; iframe Hr; ipureintro; rfl))
    iintro %p ⟨%c, Hc, %hc⟩
    subst hc
    iapply H
    unfold opS
    iexists _
    iframe Hc
    ipureintro
    exact ⟨by simp only [reqOpToM, rangeOfM_toM o hok.1], by simp only [reqOpOkM],
      (reqOpUfNil_iff _).2 ⟨rfl, reqOpUUfNil_range _ rfl⟩⟩
  | .delete o, hok, Φ => by
    simp only [OpOk] at hok
    iintro H
    simp only [reqOpTree]
    iapply (treeWpS_wrapDeleteRange _ (fun c => c = delOfM o) (fun Ψ => by
      iintro HΨ
      iapply (treeWp_delDec o Ψ)
      iintro %r Hr
      iapply HΨ
      iexists _; iframe Hr; ipureintro; rfl))
    iintro %p ⟨%c, Hc, %hc⟩
    subst hc
    iapply H
    unfold opS
    iexists _
    iframe Hc
    ipureintro
    exact ⟨by simp only [reqOpToM, delOfM_toM o hok.1], by simp only [reqOpOkM],
      (reqOpUfNil_iff _).2 ⟨rfl, reqOpUUfNil_delRange _ rfl⟩⟩
  | .txn cs ts es, hok, Φ => by
    simp only [OpOk] at hok
    obtain ⟨hcs, hts, hes⟩ := hok
    iintro H
    simp only [reqOpTree]
    iapply (treeWpS_wrapTxn _ (fun t => txnReqToM t = ⟨cs, ts, es⟩ ∧ txnReqOkM t ∧ txnReqUfNil t)
      (fun Ψ => by
        iintro HΨ
        iapply (treeWp_ptr_fupd (V := etcdserverpb.TxnRequest))
        iapply (treeWp_txnStrctS cs ts es _ _ (fun c hc => (hcs c hc).2)
          (fun Φ' => treeWp_sliceL (reqOpsTree ts) ts opS (reqOpsTree_length ts)
            (fun Ψ' => treeWpL_reqOpsS ts hts [] Ψ') Φ')
          (fun Φ' => treeWp_sliceL (reqOpsTree es) es opS (reqOpsTree_length es)
            (fun Ψ' => treeWpL_reqOpsS es hes [] Ψ') Φ'))
        iintro %x Hx
        iexists x
        isplitr
        · ipureintro; rfl
        iintro %q Hq
        imodintro
        iapply HΨ
        ihave HQ := Hx $$ Hq
        unfold txnS
        iexact HQ))
    iintro %p ⟨%t, Hc, %ht⟩
    iapply H
    unfold opS
    iexists _
    iframe Hc
    ipureintro
    exact ⟨by simp only [reqOpToM, ht.1], by simp only [reqOpOkM]; exact ht.2.1,
      (reqOpUfNil_iff _).2 ⟨rfl, ht.2.2⟩⟩
  | .put k v l, _, Φ => by
    simp only [reqOpTree]
    exact opS_put (.put k v l) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ _ h => by cases h) Φ
  | .putKeep k v, _, Φ => by
    simp only [reqOpTree]
    exact opS_put (.putKeep k v) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ _ h => by cases h) Φ
  | .putIgnVal k l, _, Φ => by
    simp only [reqOpTree]
    exact opS_put (.putIgnVal k l) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ _ h => by cases h) Φ
/-- **Operations, stored, in order.** -/
theorem treeWpL_reqOpsS : ∀ (ops : List TxnOp), OpsOk ops → ∀ (acc : List val) (Ψ : List val → IProp GF),
    (∀ xs : List Loc, ([∗list] a;x ∈ ops;xs, opS a x) -∗ Ψ (acc ++ xs.map fun x => #x)) ⊢
      treeWpL (reqOpsTree ops) acc Ψ
  | [], _, acc, Ψ => by
    simp only [reqOpsTree, treeWpL]
    iintro H
    ihave H := H $$ %([] : List Loc)
    simp only [List.map_nil, List.append_nil]
    iapply H
    iempintro
  | op :: ops, hok, acc, Ψ => by
    simp only [OpsOk] at hok
    simp only [reqOpsTree, treeWpL]
    iintro HΨ
    iapply (treeWp_reqOpS op hok.1)
    iintro %x Hx
    isplitr
    · ipureintro; exact isPanic_intoVal x
    iapply (treeWpL_reqOpsS ops hok.2 (acc ++ [(#x)]) Ψ)
    iintro %xs Hxs
    ihave H := HΨ $$ %(x :: xs) [Hx Hxs]
    · iframe
    simp only [List.map_cons, List.append_assoc, List.singleton_append]
    iexact H
end

theorem branchWpS (ops : List TxnOp) (h : OpsOk ops) :
    BranchWpS (GF := GF) ops
      (sliceTree (go.GoType.PointerType etcdserverpb.RequestOp.ty) (reqOpsTree ops)) :=
  fun Φ => treeWp_sliceL (reqOpsTree ops) ops opS (reqOpsTree_length ops)
    (fun Ψ => treeWpL_reqOpsS ops h [] Ψ) Φ

/-- **`TxnRequest`'s model** (2026-12-23): `pbTxnRequestU`, the message held by its content through protobuf's instance
(sent owned, received frozen), a proved codec, with its store. -/
def pbTxnRequestT : ProtoMsgT GF :=
  { pbTxnRequestU with }

/-- **Some transaction's request fits** (`[v6a]` item 5: the `wireLen` premise is satisfiable). -/
theorem pbTxnRequestT_wireLen_ok : ∃ m, (pbTxnRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨TxnModel.empty, by simp [pbTxnRequestT, pbTxnRequestU, pbTxnRequest, txnWireLen, TxnModel.empty, grpcMsgMax]⟩

/-- **`pbTxnRequestT`'s request model is satisfiable.** -/
theorem pbTxnRequestT_reqSat : (pbTxnRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.TxnRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.TxnRequest etcdserverpb.TxnRequest.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.TxnRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.TxnRequest etcdserverpb.TxnRequest.ty), fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show txnReqSendU (GF := GF) null m ⊢ False
    unfold txnReqSendU
    iintro ⟨%c, Hc, -⟩
    ihave Hc := (show (pbTxnReqO (GF := GF)).ownC null c ⊢ txnReqOwnC null c from .rfl) $$ Hc
    unfold txnReqOwnC txnReqOwnP
    icases Hc with ⟨%x1, %x2, %x3, %x4, %x5, %x6, %x7, %v, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l (m : TxnModel)
  simp only [pbTxnRequestT, pbTxnRequestU, pbTxnRequest]
  iintro ⟨Hs, %Hw, Hl⟩
  ihave %Hm : ⌜∃ c, txnReqToM c = m ∧ txnReqOkM c ∧ txnReqDepth c ≤ pbRecursionLimit⌝ $$ [Hs]
  · unfold txnReqSendU
    icases Hs with ⟨%c, -, %h⟩
    ipureintro; exact ⟨c, h.1, h.2.2.1, h.2.2.2.2⟩
  obtain ⟨⟨cs, ss, fs, uf⟩, hm, hok, hd⟩ := Hm
  have hok' := hok
  simp only [txnReqOkM] at hok'
  have Hw' := Hw
  rw [← hm] at Hw'
  simp only [txnReqToM, txnWireLen, grpcMsgMax] at Hw'
  have hcs := cmpsToM_ok cs hok'.1 (by omega)
  have hts := reqOpsToM_opsOk ss hok'.2.1 (by omega)
  have hes := reqOpsToM_opsOk fs hok'.2.2 (by omega)
  have hm' : m = ⟨cs.map cmpToM, reqOpsToM ss, reqOpsToM fs⟩ := by rw [← hm]; rfl
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.TxnRequest) (ty := etcdserverpb.TxnRequest.ty) l
    (zero_val etcdserverpb.TxnRequest))
  simp only [txnReqTree]
  iapply (treeWp_txnStrctS m.cmps m.thenOps m.elseOps _ _ (by rw [hm']; exact fun c hc => (hcs c hc).2)
    (branchWpS m.thenOps (by rw [hm']; exact hts)) (branchWpS m.elseOps (by rw [hm']; exact hes)))
  iintro %x Hx
  iexists x
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave HQ := Hx $$ Hl
  unfold txnS
  icases HQ with ⟨%t, Ht, %ht⟩
  imod (txnReqDecSt_dec l t (txnReqUfOk_of_nil ht.2.2) ⊤) $$ Ht with Ht
  imod ((show txnReqDecC l t ⊢ |={⊤}=> txnReqRoC l t ∗ txnReqBytesNil l t from txnReqDecC_freeze l t ⊤)) $$ Ht with ⟨Hc, HN⟩
  imodintro
  iframe Hs
  isplitl
  · unfold txnReqRecvU
    simp only [pbTxnReqC_roC]
    iexists t
    isplitl [Hc]
    · iexact Hc
    iframe HN
    ipureintro
    have ht1 : txnReqToM t = m := ht.1
    refine ⟨ht1, ht.2.1, Hw, ?_, ht.2.2, Nat.lt_of_le_of_lt
      (txnReqSize_le_wire t ht.2.2 ht.2.1 (by rw [ht1]; exact Hw)) (by rw [ht1]; exact Hw)⟩
    rw [txnReqDepth_eq_model t ht.2.1, ht1, ← hm, ← txnReqDepth_eq_model _ hok]
    exact hd
  · ipureintro; trivial

end wpsDec
end stores

/-- **`TxnRequest`'s registration** (prototype-only axiom; the Scope's R, `[v5]`'s split
registries: a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbTxnRequestT_reg {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [HeapGS HasLC.hasLC GF] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions] :
    grpcReqModelOf GF etcdserverpb.TxnRequest.ty = some (pbTxnRequestT (GF := GF))

/-- `pbTxnRequestT` may be used (registered). -/
theorem pbTxnRequestT_ok {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [HeapGS HasLC.hasLC GF] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions] :
    grpcReqOk (pbTxnRequestT (GF := GF)) := .of_reg rfl pbTxnRequestT_reg

end EtcdGrove
end Perennial
