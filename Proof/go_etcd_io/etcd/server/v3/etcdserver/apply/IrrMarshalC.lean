/-
**What the marshalled bytes of an `InternalRaftRequest` say of its model, and when it is refused** (#91, landing B,
2026-12-23): heap-free facts that take `proto.MarshalIRR`'s post from the codec's (`irrEnc`, `irrDecodeC`, `irrRefused`).

- `utf8ValidB_eq_pbcodec`: the two readings of Go's UTF-8 check agree (`utf8ValidB_of_pbcodec` is one direction).
- `irrRefused_not_utf8Ok`: a refused content's model is not `irrUtf8Ok`.
- `txnReqDepth_model`, `irrTxnDepthOk_of_model`: the content's nesting is its model's (for a content the model holds), so
  `irrDepthOk` gives `irrTxnDepthOk`.
- `irrEnc_post`: for a content that marshals, encoded below `2^63` bytes: the bytes decode to the model, are not empty if
  there is a header, and are at least as long as every key and value the request puts.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrDepth
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.IrrRefused

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace apply

open EtcdPb

/-! ## UTF-8 -/

/-- **Go's `utf8.ValidString` (`utf8ValidB`) implies pbcodec's check**: the converse of `utf8ValidB_of_pbcodec`. -/
theorem pbcodec_of_utf8ValidB : ∀ s : List w8, utf8ValidB s = true → models_lab.pbcodec.utf8Valid s = true
  | [] => fun _ => by rw [models_lab.pbcodec.utf8Valid.eq_def]
  | b :: rest => by
    intro h
    rw [utf8ValidB.eq_def] at h
    rw [models_lab.pbcodec.utf8Valid.eq_def]
    dsimp only at h ⊢
    have hb : b.toNat < 256 := b.isLt
    by_cases h0 : b.toNat < 0x80
    · rw [if_pos h0] at h ⊢
      exact pbcodec_of_utf8ValidB rest h
    rw [if_neg h0] at h ⊢
    by_cases h1 : b.toNat < 0xc2 ∨ b.toNat > 0xf4
    · have hl : utf8Lead b.toNat = none := by
        unfold utf8Lead
        repeat' split
        all_goals first | rfl | omega
      rw [hl] at h
      simp at h
    rw [if_neg h1]
    by_cases h2 : b.toNat < 0xe0
    · rw [if_pos h2]
      have hl : utf8Lead b.toNat = some (1, 0x80, 0xBF) := by
        unfold utf8Lead; rw [if_pos (by omega)]
      rw [hl] at h
      rcases rest with _ | ⟨c1, r⟩
      · simp at h
      · simp only [Bool.and_eq_true, models_lab.pbcodec.utf8Cont, decide_eq_true_eq] at h ⊢
        exact ⟨h.1, pbcodec_of_utf8ValidB r h.2⟩
    rw [if_neg h2]
    by_cases h3 : b.toNat < 0xf0
    · rw [utf8Lead_two b.toNat (by omega) h3] at h
      rcases rest with _ | ⟨c1, _ | ⟨c2, r⟩⟩
      · simp at h
      · simp at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only
      rw [if_neg (by omega), if_pos h3]
      simp only [Bool.and_eq_true, models_lab.pbcodec.utf8Cont, decide_eq_true_eq]
      exact ⟨h.1.2, pbcodec_of_utf8ValidB r h.2⟩
    · rw [utf8Lead_three b.toNat (by omega) (by omega)] at h
      rcases rest with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, r⟩⟩⟩
      · simp at h
      · simp at h
      · simp at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only
      rw [if_neg (by omega), if_neg h3]
      simp only [Bool.and_eq_true, models_lab.pbcodec.utf8Cont, decide_eq_true_eq]
      exact ⟨⟨h.1.1.2, h.1.2⟩, pbcodec_of_utf8ValidB r h.2⟩
termination_by s => s.length

/-- **The two readings of Go's UTF-8 check agree.** -/
theorem utf8Valid_iff_pbcodec (s : GoString) : utf8Valid s ↔ models_lab.pbcodec.utf8Valid s = true :=
  ⟨pbcodec_of_utf8ValidB s, utf8ValidB_of_pbcodec s⟩

/-- **A refused content's model is not `irrUtf8Ok`.** -/
theorem irrRefused_not_utf8Ok {c : IrrC} (hr : irrRefused c) : ¬ irrUtf8Ok (irrOfC c) := by
  rintro ⟨hd, hs⟩
  apply hr
  have hs' : ∀ s ∈ irrStrings (irrOfC c), models_lab.pbcodec.utf8Valid s = true :=
    fun s h => (utf8Valid_iff_pbcodec s).1 (hs s h)
  simp only [irrStrings, List.mem_append, or_imp, forall_and] at hs'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩ := hs'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; exact h1 _ (by simp only [irrOfC, hx]; exact List.mem_singleton.2 rfl)
  · intro x hx
    exact ⟨h2 _ (by simp [irrOfC, hx]), h2 _ (by simp [irrOfC, hx]), h2 _ (by simp [irrOfC, hx])⟩
  · intro x hx
    exact ⟨h3 _ (by simp [irrOfC, hx]), h3 _ (by simp [irrOfC, hx]), h3 _ (by simp [irrOfC, hx])⟩
  · intro x hx; exact h4 _ (by simp only [irrOfC, hx]; exact List.mem_singleton.2 rfl)
  · intro x hx; exact h5 _ (by simp only [irrOfC, hx]; exact List.mem_singleton.2 rfl)
  · intro x hx
    exact ⟨h6 _ (by simp [irrOfC, hx]), h6 _ (by simp [irrOfC, hx]), h6 _ (by simp [irrOfC, hx])⟩
  · intro x hx; exact ⟨h7 _ (by simp [irrOfC, hx]), h7 _ (by simp [irrOfC, hx])⟩
  · intro x hx; exact ⟨h8 _ (by simp [irrOfC, hx]), h8 _ (by simp [irrOfC, hx])⟩
  · intro x hx; exact h9 _ (by simp only [irrOfC, hx]; exact List.mem_singleton.2 rfl)
  · intro x hx; exact h10 _ (by simp only [irrOfC, hx]; exact List.mem_singleton.2 rfl)
  · intro x hx; exact h11 _ (by simp only [irrOfC, hx]; exact List.mem_singleton.2 rfl)
  · intro x hx; exact h12 _ (by simp only [irrOfC, hx]; exact List.mem_singleton.2 rfl)
  · intro x hx; exact h13 _ (by simp only [irrOfC, hx]; exact List.mem_singleton.2 rfl)
  · intro x hx; exact h14 _ (by simp only [irrOfC, hx]; exact List.mem_singleton.2 rfl)
  · intro x hx a ha
    exact ⟨h15 _ (by simp [irrOfC, hx, ha]), fun s hs => h15 _ (by simp [irrOfC, hx, ha, hs])⟩
  · intro x hx; exact h16 _ (by simp only [irrOfC, hx]; exact List.mem_singleton.2 rfl)
  · intro x hx; simp [irrOfC, hx] at hd

/-! ## The nesting -/

mutual
theorem reqOpDepth_model : ∀ c : ReqOpC, reqOpCOk c → (txn.TxnOpW.toOp (reqOpOfC c)).msgDepth = reqOpDepth c
  | ⟨some (.range _), _⟩, _ => by simp [reqOpOfC, txn.TxnOpW.toOp, reqOpDepth, TxnOp.msgDepth]
  | ⟨some (.put r), _⟩, _ => by
    simp only [reqOpOfC, txn.TxnOpW.toOp, reqOpDepth, txn.putTxnOp]
    split
    · simp [TxnOp.msgDepth]
    · split <;> simp [TxnOp.msgDepth]
  | ⟨some (.delRange _), _⟩, _ => by simp [reqOpOfC, txn.TxnOpW.toOp, reqOpDepth, TxnOp.msgDepth]
  | ⟨some (.txn t), _⟩, h => by
    have h' := txnReqDepth_model t (by simpa only [reqOpCOk] using h)
    simp only [TxnModel.msgDepth, txn.TxnModelW.toModel] at h'
    simp only [reqOpOfC, txn.TxnOpW.toOp, reqOpDepth, TxnOp.msgDepth]
    rw [← h']
    by_cases hc : (txnOfC t).cmps = [] <;> simp only [hc, ↓reduceIte] <;> omega
  | ⟨none, _⟩, h => by simp [reqOpCOk] at h
/-- **A transaction's nesting is its model's**, for one the model holds. -/
theorem txnReqDepth_model : ∀ t : TxnReqC, txnReqCOk t → (txnOfC t).toModel.msgDepth = txnReqDepth t
  | .mk cs ss fs _, h => by
    simp only [txnReqCOk] at h
    have h1 := reqOpsDepth_model ss h.2.1
    have h2 := reqOpsDepth_model fs h.2.2
    simp only [txnOfC, txn.TxnModelW.toModel, TxnModel.msgDepth, txnReqDepth, h1, h2, List.map_eq_nil_iff]
theorem reqOpsDepth_model : ∀ cs : List ReqOpC, reqOpsCOk cs →
    depthMax ((txn.TxnOpW.toOps (reqOpsOfC cs)).map TxnOp.msgDepth) = reqOpsDepth cs
  | [], _ => by simp [reqOpsOfC, txn.TxnOpW.toOps, depthMax, reqOpsDepth]
  | c :: cs, h => by
    simp only [reqOpsCOk] at h
    have h1 := reqOpDepth_model c h.1
    have h2 := reqOpsDepth_model cs h.2
    simp only [depthMax] at h2
    simp only [reqOpsOfC, txn.TxnOpW.toOps, List.map_cons, depthMax, List.foldr_cons, reqOpsDepth, h1, h2]
end

/-- **`proto.MarshalIRR`'s depth premise is the content's.** -/
theorem irrTxnDepthOk_of_model {c : IrrC} (hr : irrRepr c) (hd : irrDepthOk (irrOfC c)) : irrTxnDepthOk c := by
  intro t ht
  have h1 := hd (txnOfC t).toModel (by simp only [IRRModel.txn, irrOfC, ht]; rfl)
  have h2 := txnReqDepth_model t (hr.2.2.2.1 t ht)
  simp only [txnDepthOk, protoRecursionLimit] at h1
  show txnReqDepth t + 1 ≤ pbRecursionLimit
  simp only [pbRecursionLimit]
  omega

/-! ## The puts' bytes -/

theorem putsLe_putTxnOp {N : Nat} (o : OpFull) (hk : o.key.length ≤ N) (hv : o.val.length ≤ N) :
    (txn.putTxnOp o).putsLe N := by
  unfold txn.putTxnOp
  split
  · simpa only [TxnOp.putsLe] using hk
  · split <;> exact ⟨hk, hv⟩

theorem putReqSize_bytes_le (r : PutReqC) : r.key.length ≤ putReqSize r ∧ r.value.length ≤ putReqSize r := by
  have h1 := length_le_lenSize r.key
  have h2 := length_le_lenSize r.value
  unfold putReqSize
  omega

mutual
theorem reqOp_putsLe {N : Nat} : ∀ c : ReqOpC, reqOpSize c ≤ N → (txn.TxnOpW.toOp (reqOpOfC c)).putsLe N
  | ⟨some (.range _), _⟩, _ => by simp [reqOpOfC, txn.TxnOpW.toOp, TxnOp.putsLe]
  | ⟨some (.put r), _⟩, h => by
    simp only [reqOpSize, msgLen] at h
    have hb := putReqSize_bytes_le r
    simp only [reqOpOfC, txn.TxnOpW.toOp]
    exact putsLe_putTxnOp _ (show r.key.length ≤ N by omega) (show r.value.length ≤ N by omega)
  | ⟨some (.delRange _), _⟩, _ => by simp [reqOpOfC, txn.TxnOpW.toOp, TxnOp.putsLe]
  | ⟨some (.txn t), _⟩, h => by
    simp only [reqOpSize, msgLen] at h
    have h' := txnReq_putsLe t (N := N) (by omega)
    simp only [reqOpOfC, txn.TxnOpW.toOp, TxnOp.putsLe]
    exact h'
  | ⟨none, _⟩, _ => by simp [reqOpOfC, txn.TxnOpW.toOp, txn.TxnOpW.toOps, TxnOp.putsLe, TxnOp.opsPutsLe]
/-- **A transaction puts no key or value longer than its encoding.** -/
theorem txnReq_putsLe {N : Nat} : ∀ t : TxnReqC, txnReqSize t ≤ N → (txnOfC t).toModel.putsLe N
  | .mk cs ss fs _, h => by
    simp only [txnReqSize] at h
    have h1 := reqOps_putsLe ss (N := N) (by omega)
    have h2 := reqOps_putsLe fs (N := N) (by omega)
    simp only [txnOfC, txn.TxnModelW.toModel, TxnModel.putsLe]
    exact ⟨h1, h2⟩
theorem reqOps_putsLe {N : Nat} : ∀ cs : List ReqOpC, reqOpsSize cs ≤ N →
    TxnOp.opsPutsLe N (txn.TxnOpW.toOps (reqOpsOfC cs))
  | [], _ => by simp [reqOpsOfC, txn.TxnOpW.toOps, TxnOp.opsPutsLe]
  | c :: cs, h => by
    simp only [reqOpsSize, msgLen] at h
    simp only [reqOpsOfC, txn.TxnOpW.toOps, TxnOp.opsPutsLe]
    exact ⟨reqOp_putsLe c (by omega), reqOps_putsLe cs (by omega)⟩
end

/-- **A request puts no key or value longer than its encoding.** -/
theorem irrPutsLe_size (c : IrrC) : irrPutsLe (irrSize c) (irrOfC c) := by
  constructor
  · intro o ho
    replace ho : c.put.map putOfC = some o := ho
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 ho
    have hb := putReqSize_bytes_le r
    have hs : putReqSize r ≤ irrSize c := by
      have h : optLenSizeT 1 (c.put.map irrWPut.size) = 1 + varintSize (putReqSize r) + putReqSize r := by
        rw [hr]; rfl
      unfold irrSize
      omega
    exact ⟨show r.key.length ≤ _ by omega, show r.value.length ≤ _ by omega⟩
  · intro t ht
    replace ht : (c.txn.map txnOfC).map txn.TxnModelW.toModel = some t := ht
    obtain ⟨tw, htw, rfl⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.1 htw
    show ((txnOfC t').toModel).putsLe _
    apply txnReq_putsLe
    have h : optLenSizeT 1 (c.txn.map irrWTxn.size) = 1 + varintSize (txnReqSize t') + txnReqSize t' := by
      rw [ht']; rfl
    unfold irrSize
    omega

/-- **What the marshalled bytes say of the request** (`proto.MarshalIRR.spec`'s success arm). -/
theorem irrEnc_post {c : IrrC} (hr : irrRepr c) (hu : irrUfValid c) (hm : irrStrOk c) (hs : irrSize c < 2 ^ 63) :
    irrDecode (irrEnc c) = some (irrOfC c) ∧ ((irrOfC c).header ≠ none → irrEnc c ≠ []) ∧
      irrPutsLe (irrEnc c).length (irrOfC c) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold irrDecode
    rw [irrDecodeC_enc c hu hm hs]
    simp only [Option.bind_some, if_pos hr]
  · intro hh he
    have hl := irrEnc_length c
    rw [he] at hl
    cases hch : c.header with
    | none => exact absurd (show c.header.map headerOfC = none by rw [hch]; rfl) hh
    | some h =>
      have h2 : 0 < optLenSizeT 2 (c.header.map irrWHeader.size) := by
        rw [hch]; simp only [Option.map_some, optLenSizeT]; omega
      unfold irrSize at hl
      simp only [List.length_nil] at hl
      omega
  · rw [irrEnc_length]
    exact irrPutsLe_size c

end apply
end EtcdGrove
end Perennial
