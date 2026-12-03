/-
**The wire format of `etcdserverpb.RequestOp` and `etcdserverpb.TxnRequest`, together** (#37 S4.3 batch E,
2026-12-03): the two types nest each other (a `RequestOp`'s member `request_txn` is a `TxnRequest`, whose
`success` and `failure` are `RequestOp`s), so their contents are one nested inductive and every function on
them is defined by structural recursion over it (or over the decoder's depth). Pure (no Go type); the message
types over them are `PbTxnRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message RequestOp {
      oneof request { RangeRequest request_range = 1;  PutRequest request_put = 2;
                      DeleteRangeRequest request_delete_range = 3;  TxnRequest request_txn = 4; }
    }
    message TxnRequest {
      repeated Compare compare = 1;  repeated RequestOp success = 2;  repeated RequestOp failure = 3;
    }

- **The content** (`ReqOpC`, `TxnReqC`): a `RequestOp` holds its oneof's member, if set, with that member's
  content (`ReqOpUN`), and its unknown fields; a `TxnRequest` its three lists and its unknown fields.
  `ReqOpN`/`ReqOpUN` are parametric in the transaction's content, so that `TxnReqC` is one inductive
  nested through them (`ReqOpC := ReqOpN TxnReqC`): a structure, with `{ c with … }`.
- **The encoding** as protobuf-go writes it (the oneof's set member whatever its value, as `Compare`'s: batch C's
  oneof shape, `notes/decisions.md`; each element of a repeated field its own record), **its size**
  (`reqOpSize`, `txnReqSize`), with the round trip.
- **The decoder's depth** (`reqOpDecodeD d`, `txnReqDecodeD d`): the generated `PbModelDecode(b, depth)`
  fails at depth 0 and decodes each nested message at `depth - 1` (protobuf-go's recursion limit,
  `proto.UnmarshalOptions.RecursionLimit`, 10000 for `proto.Unmarshal`: `internal/impl/decode.go:105`). The
  decoder is defined by structural recursion on the depth, so it is what Go does at every depth, the
  limit's failure included; the round trip holds for a content whose nesting (`reqOpDepth`, this message
  included) is at most the depth.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompareWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeRequestWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-! ## The content -/

/-- **The member of `RequestOp`'s oneof `request` that is set**, with its content (`α`: a transaction's). -/
inductive ReqOpUN (α : Type) where
  | range (r : RangeReqC)
  | put (r : PutReqC)
  | delRange (r : DelRangeReqC)
  | txn (t : α)

/-- **A `RequestOp`'s wire content** (`α`: a transaction's): its oneof's member, and its unknown fields. -/
structure ReqOpN (α : Type) where
  req : Option (ReqOpUN α)
  uf : List w8

/-- **A `TxnRequest`'s wire content**: its comparisons, its two lists of operations, its unknown fields. -/
inductive TxnReqC where
  | mk (compare : List CmpC) (success failure : List (ReqOpN TxnReqC)) (uf : List w8)

/-- **A `RequestOp`'s wire content.** -/
abbrev ReqOpC := ReqOpN TxnReqC

/-- **The member of a `RequestOp`'s oneof.** -/
abbrev ReqOpU := ReqOpUN TxnReqC

def TxnReqC.compare : TxnReqC → List CmpC
  | .mk c _ _ _ => c
def TxnReqC.success : TxnReqC → List ReqOpC
  | .mk _ s _ _ => s
def TxnReqC.failure : TxnReqC → List ReqOpC
  | .mk _ _ f _ => f
def TxnReqC.uf : TxnReqC → List w8
  | .mk _ _ _ u => u

@[simp] theorem TxnReqC.compare_mk (c s f u) : (TxnReqC.mk c s f u).compare = c := rfl
@[simp] theorem TxnReqC.success_mk (c s f u) : (TxnReqC.mk c s f u).success = s := rfl
@[simp] theorem TxnReqC.failure_mk (c s f u) : (TxnReqC.mk c s f u).failure = f := rfl
@[simp] theorem TxnReqC.uf_mk (c s f u) : (TxnReqC.mk c s f u).uf = u := rfl

theorem TxnReqC.eta (t : TxnReqC) : t = .mk t.compare t.success t.failure t.uf := by
  cases t; rfl

/-- The empty `RequestOp` (`RequestOp{}`). -/
def reqOpEmpty : ReqOpC := ⟨none, []⟩

/-- The empty `TxnRequest` (`TxnRequest{}`). -/
def txnReqEmpty : TxnReqC := .mk [] [] [] []

/-! ## The size -/

/-- A message field's record size (a small field number: a one-byte tag), its message of size `n`. -/
def msgLen (n : Nat) : Nat := 1 + varintSize n + n

mutual
/-- **protobuf's size of a `RequestOp`.** -/
def reqOpSize : ReqOpC → Nat
  | ⟨none, uf⟩ => uf.length
  | ⟨some (.range r), uf⟩ => msgLen (rangeReqSize r) + uf.length
  | ⟨some (.put r), uf⟩ => msgLen (putReqSize r) + uf.length
  | ⟨some (.delRange r), uf⟩ => msgLen (delRangeReqSize r) + uf.length
  | ⟨some (.txn t), uf⟩ => msgLen (txnReqSize t) + uf.length
/-- **protobuf's size of a `TxnRequest`.** -/
def txnReqSize : TxnReqC → Nat
  | .mk cs ss fs uf => (cs.map fun c => msgLen (cmpSize c)).sum + reqOpsSize ss + reqOpsSize fs + uf.length
/-- A repeated `RequestOp` field's size. -/
def reqOpsSize : List ReqOpC → Nat
  | [] => 0
  | c :: cs => msgLen (reqOpSize c) + reqOpsSize cs
end

/-- The member's size (`RequestOp.PbModelSize`'s `switch`). -/
def reqOpUSize : Option ReqOpU → Nat
  | none => 0
  | some (.range r) => msgLen (rangeReqSize r)
  | some (.put r) => msgLen (putReqSize r)
  | some (.delRange r) => msgLen (delRangeReqSize r)
  | some (.txn t) => msgLen (txnReqSize t)

theorem reqOpSize_eq (c : ReqOpC) : reqOpSize c = reqOpUSize c.req + c.uf.length := by
  rcases c with ⟨_ | (r | r | r | t), uf⟩ <;> simp [reqOpSize, reqOpUSize]

theorem txnReqSize_eq (t : TxnReqC) :
    txnReqSize t = (t.compare.map fun c => msgLen (cmpSize c)).sum + reqOpsSize t.success +
      reqOpsSize t.failure + t.uf.length := by
  cases t; simp [txnReqSize]

theorem reqOpsSize_eq (cs : List ReqOpC) : reqOpsSize cs = (cs.map fun c => msgLen (reqOpSize c)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [reqOpsSize, ih]

theorem reqOpsSize_append (a b : List ReqOpC) : reqOpsSize (a ++ b) = reqOpsSize a + reqOpsSize b := by
  simp [reqOpsSize_eq]

theorem reqOpsSize_mem_le {cs : List ReqOpC} {c : ReqOpC} (h : c ∈ cs) : msgLen (reqOpSize c) ≤ reqOpsSize cs := by
  induction cs with
  | nil => simp at h
  | cons d cs ih =>
    simp only [List.mem_cons] at h
    simp only [reqOpsSize]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem msgLen_gt (n : Nat) : n < msgLen n := by
  unfold msgLen; omega

/-! ## The nesting depth -/

mutual
/-- **The nesting of a `RequestOp`**, itself included: the decoder's depth it needs. -/
def reqOpDepth : ReqOpC → Nat
  | ⟨none, _⟩ => 1
  | ⟨some (.txn t), _⟩ => 1 + txnReqDepth t
  | ⟨some _, _⟩ => 2
/-- **The nesting of a `TxnRequest`**, itself included. -/
def txnReqDepth : TxnReqC → Nat
  | .mk cs ss fs _ => 1 + max (if cs = [] then 0 else 1) (max (reqOpsDepth ss) (reqOpsDepth fs))
def reqOpsDepth : List ReqOpC → Nat
  | [] => 0
  | c :: cs => max (reqOpDepth c) (reqOpsDepth cs)
end

theorem reqOpsDepth_mem_le {cs : List ReqOpC} {c : ReqOpC} (h : c ∈ cs) : reqOpDepth c ≤ reqOpsDepth cs := by
  induction cs with
  | nil => simp at h
  | cons d cs ih =>
    simp only [List.mem_cons] at h
    simp only [reqOpsDepth]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem reqOpDepth_pos (c : ReqOpC) : 1 ≤ reqOpDepth c := by
  rcases c with ⟨_ | (r | r | r | t), uf⟩ <;> simp [reqOpDepth]

/-! ## The encoding -/

mutual
/-- **The bytes protobuf-go writes for a `RequestOp` holding `c`.** -/
def reqOpEnc : ReqOpC → List w8
  | ⟨none, uf⟩ => Wire.encode [] uf
  | ⟨some (.range r), uf⟩ => Wire.encode [(1, .len (rangeReqEnc r))] uf
  | ⟨some (.put r), uf⟩ => Wire.encode [(2, .len (putReqEnc r))] uf
  | ⟨some (.delRange r), uf⟩ => Wire.encode [(3, .len (delRangeReqEnc r))] uf
  | ⟨some (.txn t), uf⟩ => Wire.encode [(4, .len (txnReqEnc t))] uf
/-- **The bytes protobuf-go writes for a `TxnRequest` holding `t`.** -/
def txnReqEnc : TxnReqC → List w8
  | .mk cs ss fs uf =>
    Wire.encode (cs.map (fun c => (1, Wire.FVal.len (cmpEnc c))) ++ reqOpsRecs 2 ss ++ reqOpsRecs 3 fs) uf
/-- A repeated `RequestOp` field's records. -/
def reqOpsRecs (num : Nat) : List ReqOpC → List (Nat × Wire.FVal)
  | [] => []
  | c :: cs => (num, .len (reqOpEnc c)) :: reqOpsRecs num cs
end

/-- The oneof's records (`reqOpEnc`'s). -/
def reqOpURecs : Option ReqOpU → List (Nat × Wire.FVal)
  | none => []
  | some (.range r) => [(1, .len (rangeReqEnc r))]
  | some (.put r) => [(2, .len (putReqEnc r))]
  | some (.delRange r) => [(3, .len (delRangeReqEnc r))]
  | some (.txn t) => [(4, .len (txnReqEnc t))]

/-- The records of a `TxnRequest` (`txnReqEnc`'s). -/
def txnReqRecs (t : TxnReqC) : List (Nat × Wire.FVal) :=
  t.compare.map (fun c => (1, Wire.FVal.len (cmpEnc c))) ++ reqOpsRecs 2 t.success ++ reqOpsRecs 3 t.failure

theorem reqOpEnc_eq (c : ReqOpC) : reqOpEnc c = Wire.encode (reqOpURecs c.req) c.uf := by
  rcases c with ⟨_ | (r | r | r | t), uf⟩ <;> simp [reqOpEnc, reqOpURecs]

theorem txnReqEnc_eq (t : TxnReqC) : txnReqEnc t = Wire.encode (txnReqRecs t) t.uf := by
  cases t; simp [txnReqEnc, txnReqRecs]

theorem reqOpsRecs_eq (num : Nat) (cs : List ReqOpC) :
    reqOpsRecs num cs = cs.map fun c => (num, Wire.FVal.len (reqOpEnc c)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [reqOpsRecs, ih]

/-- One message record's bytes, as the generated `PbModelAppend` writes it: its tag, its size, its bytes. -/
def msgRec (num n : Nat) (bs : List w8) : List w8 := Wire.tag num 2 ++ (varintEnc n ++ bs)

/-- An element's record, as the generated `PbModelAppend` writes it. -/
def reqOpRec (num : Nat) (c : ReqOpC) : List w8 := msgRec num (reqOpSize c) (reqOpEnc c)

/-- A `Compare` element's record. -/
def cmpRec (num : Nat) (c : CmpC) : List w8 := msgRec num (cmpSize c) (cmpEnc c)

theorem msgRec_length (num n : Nat) (bs : List w8) (h : num * 8 + 2 < 128) (hn : bs.length = n) :
    (msgRec num n bs).length = msgLen n := by
  simp [msgRec, Wire.tag_length_small num 2 h, msgLen, varintSize, hn]
  omega

/-- **The encoding's length is the size** (by induction on the size). -/
theorem enc_length_aux : ∀ N : Nat,
    (∀ c : ReqOpC, reqOpSize c < N → (reqOpEnc c).length = reqOpSize c) ∧
    (∀ t : TxnReqC, txnReqSize t < N → (txnReqEnc t).length = txnReqSize t) := by
  intro N
  induction N with
  | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨ihc, iht⟩ := ih
    have hrec : ∀ (num : Nat) (bs : List w8), num * 8 + 2 < 128 →
        (Wire.encFields [(num, Wire.FVal.len bs)]).length = msgLen bs.length := by
      intro num bs h
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, Wire.tag_length_small num 2 h,
        msgLen, varintSize]
      omega
    have hops : ∀ (num : Nat) (cs : List ReqOpC), num * 8 + 2 < 128 → reqOpsSize cs ≤ N →
        (Wire.encFields (reqOpsRecs num cs)).length = reqOpsSize cs := by
      intro num cs h
      induction cs with
      | nil => intro _; rfl
      | cons c cs ihl =>
        intro hs
        simp only [reqOpsRecs, reqOpsSize] at hs ⊢
        have h1 : reqOpSize c < N := by have := msgLen_gt (reqOpSize c); omega
        have e1 := ihc c h1
        simp only [Wire.encFields, List.length_append, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
          Wire.tag_length_small num 2 h, e1]
        rw [ihl (by omega)]
        simp [msgLen, varintSize]; omega
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases c with ⟨_ | (r | r | r | t), uf⟩
      · simp [reqOpEnc, reqOpSize, Wire.encode, Wire.encFields]
      · simp only [reqOpEnc, reqOpSize, Wire.encode_length]
        rw [hrec 1 _ (by decide), rangeReqEnc_length]
      · simp only [reqOpEnc, reqOpSize, Wire.encode_length]
        rw [hrec 2 _ (by decide), putReqEnc_length]
      · simp only [reqOpEnc, reqOpSize, Wire.encode_length]
        rw [hrec 3 _ (by decide), delRangeReqEnc_length]
      · simp only [reqOpEnc, reqOpSize, Wire.encode_length] at hc ⊢
        have ht : txnReqSize t < N := by have := msgLen_gt (txnReqSize t); omega
        rw [hrec 4 _ (by decide), iht t ht]
    · intro t ht
      rcases t with ⟨cs, ss, fs, uf⟩
      simp only [txnReqEnc, txnReqSize, Wire.encode_length, Wire.encFields_append, List.length_append] at ht ⊢
      rw [hops 2 ss (by decide) (by omega), hops 3 fs (by decide) (by omega)]
      have hc : (Wire.encFields (cs.map fun c => (1, Wire.FVal.len (cmpEnc c)))).length =
          (cs.map fun c => msgLen (cmpSize c)).sum := by
        clear ht
        induction cs with
        | nil => rfl
        | cons c cs ihl =>
          simp only [List.map_cons, Wire.encFields, List.length_append, List.sum_cons, ihl,
            Wire.record, Wire.FVal.wt, Wire.FVal.payload, Wire.tag_length_small 1 2 (by decide), cmpEnc_length]
          simp [msgLen, varintSize]; omega
      rw [hc]

theorem reqOpEnc_length (c : ReqOpC) : (reqOpEnc c).length = reqOpSize c :=
  (enc_length_aux (reqOpSize c + 1)).1 c (by omega)

theorem txnReqEnc_length (t : TxnReqC) : (txnReqEnc t).length = txnReqSize t :=
  (enc_length_aux (txnReqSize t + 1)).2 t (by omega)

/-- **`reqOpEnc` as the generated `PbModelAppend` writes it**: the member's record, then the unknown fields. -/
def reqOpUEnc : Option ReqOpU → List w8
  | none => []
  | some (.range r) => msgRec 1 (rangeReqSize r) (rangeReqEnc r)
  | some (.put r) => msgRec 2 (putReqSize r) (putReqEnc r)
  | some (.delRange r) => msgRec 3 (delRangeReqSize r) (delRangeReqEnc r)
  | some (.txn t) => msgRec 4 (txnReqSize t) (txnReqEnc t)

theorem reqOpEnc_unfold (c : ReqOpC) : reqOpEnc c = reqOpUEnc c.req ++ c.uf := by
  rcases c with ⟨_ | (r | r | r | t), uf⟩ <;>
    simp [reqOpEnc, reqOpUEnc, Wire.encode, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      msgRec, rangeReqEnc_length, putReqEnc_length, delRangeReqEnc_length, txnReqEnc_length]

theorem encFields_reqOpsRecs (num : Nat) (cs : List ReqOpC) :
    Wire.encFields (reqOpsRecs num cs) = cs.flatMap (reqOpRec num) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [reqOpsRecs, Wire.encFields, ih, Wire.record, Wire.FVal.wt, Wire.FVal.payload, reqOpRec, msgRec,
      reqOpEnc_length]

theorem encFields_cmpRecs (num : Nat) (cs : List CmpC) :
    Wire.encFields (cs.map fun c => (num, Wire.FVal.len (cmpEnc c))) = cs.flatMap (cmpRec num) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [Wire.encFields, ih, Wire.record, Wire.FVal.wt, Wire.FVal.payload, cmpRec, msgRec, cmpEnc_length]

/-- **`txnReqEnc` as the generated `PbModelAppend` writes it**: each list's records, then the unknown fields. -/
theorem txnReqEnc_unfold (t : TxnReqC) :
    txnReqEnc t = t.compare.flatMap (cmpRec 1) ++ t.success.flatMap (reqOpRec 2) ++
      t.failure.flatMap (reqOpRec 3) ++ t.uf := by
  rw [txnReqEnc_eq, txnReqRecs, Wire.encode, Wire.encFields_append, Wire.encFields_append,
    encFields_cmpRecs, encFields_reqOpsRecs, encFields_reqOpsRecs]

theorem reqOpRec_length (num : Nat) (h : num * 8 + 2 < 128) (c : ReqOpC) :
    (reqOpRec num c).length = msgLen (reqOpSize c) :=
  msgRec_length num _ _ h (reqOpEnc_length c)

theorem cmpRec_length (num : Nat) (h : num * 8 + 2 < 128) (c : CmpC) :
    (cmpRec num c).length = msgLen (cmpSize c) :=
  msgRec_length num _ _ h (cmpEnc_length c)

/-! ## The decoding -/

/-- A nested message decoded at depth `d` (`depth - 1`): the generated `PbModelDecode` fails at depth 0. -/
def atDepth {α : Type} (d : Nat) (x : Option α) : Option α := if d = 0 then none else x

/-- The current member's range content, or the empty one (the decoder decodes into the member it holds when
the record is of the same member, else into a new one). -/
def ReqOpN.rangeOr {α : Type} (c : ReqOpN α) : RangeReqC :=
  match c.req with | some (.range r) => r | _ => rangeReqEmpty
def ReqOpN.putOr {α : Type} (c : ReqOpN α) : PutReqC :=
  match c.req with | some (.put r) => r | _ => putReqEmpty
def ReqOpN.delRangeOr {α : Type} (c : ReqOpN α) : DelRangeReqC :=
  match c.req with | some (.delRange r) => r | _ => delRangeReqEmpty
def ReqOpN.txnOr (c : ReqOpC) : TxnReqC :=
  match c.req with | some (.txn t) => t | _ => txnReqEmpty

/-- **A known record merged into a `RequestOp`** (`PbModelDecodeField`'s known case): the member's bytes
decoded, at depth `d` (`depth - 1`), into the member it holds if the same, else into an empty one, which
becomes the oneof's member; `txnDec` decodes a transaction's (at depth `d`). -/
def reqOpApplyK (d : Nat) (txnDec : TxnReqC → List w8 → Option TxnReqC) (c : ReqOpC) :
    Nat × Wire.FVal → Option ReqOpC
  | (1, .len bs) => (atDepth d (rangeReqDecodeInto c.rangeOr bs)).map fun r => { c with req := some (.range r) }
  | (2, .len bs) => (atDepth d (putReqDecodeInto c.putOr bs)).map fun r => { c with req := some (.put r) }
  | (3, .len bs) => (atDepth d (delRangeReqDecodeInto c.delRangeOr bs)).map fun r =>
      { c with req := some (.delRange r) }
  | (4, .len bs) => (txnDec c.txnOr bs).map fun t => { c with req := some (.txn t) }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def reqOpFold (d : Nat) (txnDec : TxnReqC → List w8 → Option TxnReqC) (oc : Option ReqOpC)
    (ks : List (Nat × Wire.FVal)) : Option ReqOpC :=
  ks.foldl (fun oc p => oc.bind (reqOpApplyK d txnDec · p)) oc

/-- **`bs` decoded into a `RequestOp` holding `c`** (merging), its members at depth `d`. -/
def reqOpDecodeW (d : Nat) (txnDec : TxnReqC → List w8 → Option TxnReqC) (c : ReqOpC) (bs : List w8) :
    Option ReqOpC :=
  (Wire.decode reqOpSchema bs).bind fun p =>
    (reqOpFold d txnDec (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

/-- A `TxnRequest` with an element appended to a list. -/
def TxnReqC.addCompare (t : TxnReqC) (x : CmpC) : TxnReqC := .mk (t.compare ++ [x]) t.success t.failure t.uf
def TxnReqC.addSuccess (t : TxnReqC) (x : ReqOpC) : TxnReqC := .mk t.compare (t.success ++ [x]) t.failure t.uf
def TxnReqC.addFailure (t : TxnReqC) (x : ReqOpC) : TxnReqC := .mk t.compare t.success (t.failure ++ [x]) t.uf
def TxnReqC.setUf (t : TxnReqC) (u : List w8) : TxnReqC := .mk t.compare t.success t.failure u

@[simp] theorem TxnReqC.addCompare_uf (t : TxnReqC) (x) : (t.addCompare x).uf = t.uf := rfl
@[simp] theorem TxnReqC.addSuccess_uf (t : TxnReqC) (x) : (t.addSuccess x).uf = t.uf := rfl
@[simp] theorem TxnReqC.addFailure_uf (t : TxnReqC) (x) : (t.addFailure x).uf = t.uf := rfl
@[simp] theorem TxnReqC.setUf_uf (t : TxnReqC) (u) : (t.setUf u).uf = u := rfl
@[simp] theorem TxnReqC.setUf_compare (t : TxnReqC) (u) : (t.setUf u).compare = t.compare := rfl
@[simp] theorem TxnReqC.setUf_success (t : TxnReqC) (u) : (t.setUf u).success = t.success := rfl
@[simp] theorem TxnReqC.setUf_failure (t : TxnReqC) (u) : (t.setUf u).failure = t.failure := rfl
@[simp] theorem TxnReqC.addCompare_setUf (t : TxnReqC) (x u) : (t.addCompare x).setUf u = (t.setUf u).addCompare x := rfl
@[simp] theorem TxnReqC.addSuccess_setUf (t : TxnReqC) (x u) : (t.addSuccess x).setUf u = (t.setUf u).addSuccess x := rfl
@[simp] theorem TxnReqC.addFailure_setUf (t : TxnReqC) (x u) : (t.addFailure x).setUf u = (t.setUf u).addFailure x := rfl
@[simp] theorem TxnReqC.setUf_setUf (t : TxnReqC) (u v) : (t.setUf u).setUf v = t.setUf v := rfl
@[simp] theorem TxnReqC.setUf_self (t : TxnReqC) : t.setUf t.uf = t := by cases t; rfl

/-- **A known record merged into a `TxnRequest`**: a new element decoded, at depth `d`, from the record's
bytes and appended (`opDec` decodes a `RequestOp`'s, at depth `d`). -/
def txnReqApplyK (d : Nat) (opDec : ReqOpC → List w8 → Option ReqOpC) (t : TxnReqC) :
    Nat × Wire.FVal → Option TxnReqC
  | (1, .len bs) => (atDepth d (cmpDecodeInto cmpEmpty bs)).map t.addCompare
  | (2, .len bs) => (opDec reqOpEmpty bs).map t.addSuccess
  | (3, .len bs) => (opDec reqOpEmpty bs).map t.addFailure
  | _ => some t

def txnReqFold (d : Nat) (opDec : ReqOpC → List w8 → Option ReqOpC) (ot : Option TxnReqC)
    (ks : List (Nat × Wire.FVal)) : Option TxnReqC :=
  ks.foldl (fun ot p => ot.bind (txnReqApplyK d opDec · p)) ot

/-- **`bs` decoded into a `TxnRequest` holding `t`** (merging), its elements at depth `d`. -/
def txnReqDecodeW (d : Nat) (opDec : ReqOpC → List w8 → Option ReqOpC) (t : TxnReqC) (bs : List w8) :
    Option TxnReqC :=
  (Wire.decode txnReqSchema bs).bind fun p =>
    (txnReqFold d opDec (some t) p.1).map fun t' => t'.setUf (t.uf ++ p.2)

mutual
/-- **`PbModelDecode(b, d)` of a `RequestOp` holding `c`**: `none` at depth 0 or where it errs. -/
def reqOpDecodeD : Nat → ReqOpC → List w8 → Option ReqOpC
  | 0, _, _ => none
  | d + 1, c, bs => reqOpDecodeW d (txnReqDecodeD d) c bs
/-- **`PbModelDecode(b, d)` of a `TxnRequest` holding `t`.** -/
def txnReqDecodeD : Nat → TxnReqC → List w8 → Option TxnReqC
  | 0, _, _ => none
  | d + 1, t, bs => txnReqDecodeW d (reqOpDecodeD d) t bs
end

/-- protobuf-go's recursion limit (`proto.Unmarshal`'s, `pbmodelcodec.DefaultRecursionLimit`). -/
def pbRecursionLimit : Nat := 10000

/-- **`proto.Unmarshal` into a `RequestOp`.** -/
def reqOpDecodeC (bs : List w8) : Option ReqOpC := reqOpDecodeD pbRecursionLimit reqOpEmpty bs

/-- **`proto.Unmarshal` into a `TxnRequest`.** -/
def txnReqDecodeC (bs : List w8) : Option TxnReqC := txnReqDecodeD pbRecursionLimit txnReqEmpty bs

/-- One record's value (`RequestOp.PbModelDecodeField` at depth `d + 1`). -/
def reqOpStep (d : Nat) (c : ReqOpC) (num wt : Nat) (bs : List w8) : Option (ReqOpC × List w8) :=
  if Wire.known reqOpSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (reqOpApplyK d (txnReqDecodeD d) c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

/-- One record's value (`TxnRequest.PbModelDecodeField` at depth `d + 1`). -/
def txnReqStep (d : Nat) (t : TxnReqC) (num wt : Nat) (bs : List w8) : Option (TxnReqC × List w8) :=
  if Wire.known txnReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (txnReqApplyK d (reqOpDecodeD d) t (num, v)).map fun t' => (t', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      (t.setUf (t.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length)), r)

/-! ### The decoders' loops -/

theorem reqOpFold_none (d txnDec) (ks : List (Nat × Wire.FVal)) : reqOpFold d txnDec none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [reqOpFold] using ih

theorem txnReqFold_none (d opDec) (ks : List (Nat × Wire.FVal)) : txnReqFold d opDec none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [txnReqFold] using ih

theorem reqOpApplyK_uf {d txnDec} {c c' : ReqOpC} {p : Nat × Wire.FVal} (h : reqOpApplyK d txnDec c p = some c') :
    c'.uf = c.uf := by
  unfold reqOpApplyK at h
  split at h <;> first | (cases h; rfl) | (simp at h; obtain ⟨a, -, rfl⟩ := h; rfl)

theorem txnReqApplyK_uf {d opDec} {t t' : TxnReqC} {p : Nat × Wire.FVal} (h : txnReqApplyK d opDec t p = some t') :
    t'.uf = t.uf := by
  unfold txnReqApplyK at h
  split at h <;> first | (cases h; rfl) | (simp at h; obtain ⟨a, -, rfl⟩ := h; rfl)

theorem reqOpApplyK_setuf (d txnDec) (c : ReqOpC) (u : List w8) (p : Nat × Wire.FVal) :
    reqOpApplyK d txnDec { c with uf := u } p = (reqOpApplyK d txnDec c p).map fun c' => { c' with uf := u } := by
  unfold reqOpApplyK
  split <;> simp [ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr, Option.map_map,
    Function.comp_def]

theorem txnReqApplyK_setuf (d opDec) (t : TxnReqC) (u : List w8) (p : Nat × Wire.FVal) :
    txnReqApplyK d opDec (t.setUf u) p = (txnReqApplyK d opDec t p).map fun t' => t'.setUf u := by
  unfold txnReqApplyK
  split <;> simp [Option.map_map, Function.comp_def]

theorem reqOpFold_setuf (d txnDec) (ks : List (Nat × Wire.FVal)) : ∀ (c : ReqOpC) (u : List w8),
    reqOpFold d txnDec (some { c with uf := u }) ks =
      (reqOpFold d txnDec (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [reqOpFold, List.foldl_cons, Option.bind_some]
    rw [reqOpApplyK_setuf]
    cases h : reqOpApplyK d txnDec c p with
    | none =>
      have h0 := reqOpFold_none d txnDec ks
      simp only [reqOpFold] at h0
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [reqOpFold] at this
      exact this

theorem txnReqFold_setuf (d opDec) (ks : List (Nat × Wire.FVal)) : ∀ (t : TxnReqC) (u : List w8),
    txnReqFold d opDec (some (t.setUf u)) ks = (txnReqFold d opDec (some t) ks).map fun t' => t'.setUf u := by
  induction ks with
  | nil => intro t u; rfl
  | cons p ks ih =>
    intro t u
    simp only [txnReqFold, List.foldl_cons, Option.bind_some]
    rw [txnReqApplyK_setuf]
    cases h : txnReqApplyK d opDec t p with
    | none =>
      have h0 := txnReqFold_none d opDec ks
      simp only [txnReqFold] at h0
      simp [h0]
    | some t1 =>
      simp only [Option.map_some]
      have := ih t1 u
      simp only [txnReqFold] at this
      exact this

theorem reqOpFold_uf (d txnDec) (ks : List (Nat × Wire.FVal)) : ∀ (c c' : ReqOpC),
    reqOpFold d txnDec (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [reqOpFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [reqOpFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : reqOpApplyK d txnDec c p with
    | none =>
      rw [h1] at h
      have := reqOpFold_none d txnDec ks
      simp only [reqOpFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, reqOpApplyK_uf h1]

theorem txnReqFold_uf (d opDec) (ks : List (Nat × Wire.FVal)) : ∀ (t t' : TxnReqC),
    txnReqFold d opDec (some t) ks = some t' → t'.uf = t.uf := by
  induction ks with
  | nil => intro t t' h; simp [txnReqFold] at h; subst h; rfl
  | cons p ks ih =>
    intro t t' h
    simp only [txnReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : txnReqApplyK d opDec t p with
    | none =>
      rw [h1] at h
      have := txnReqFold_none d opDec ks
      simp only [txnReqFold] at this
      rw [this] at h; cases h
    | some t1 =>
      rw [h1] at h
      rw [ih t1 t' h, txnReqApplyK_uf h1]

theorem reqOpDecodeW_nil (d txnDec) (c : ReqOpC) : reqOpDecodeW d txnDec c [] = some c := by
  simp [reqOpDecodeW, Wire.decode_nil, reqOpFold]

theorem txnReqDecodeW_nil (d opDec) (t : TxnReqC) : txnReqDecodeW d opDec t [] = some t := by
  simp [txnReqDecodeW, Wire.decode_nil, txnReqFold]

/-- **The `RequestOp` decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem reqOpDecodeD_step (d : Nat) (c : ReqOpC) (bs : List w8) (hne : bs ≠ []) :
    reqOpDecodeD (d + 1) c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match reqOpStep d c num wt r with
          | none => none
          | some (c', r') => reqOpDecodeD (d + 1) c' r' := by
  simp only [reqOpDecodeD]
  unfold reqOpDecodeW
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold reqOpStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : reqOpApplyK d (txnReqDecodeD d) c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode reqOpSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, reqOpFold, List.foldl_cons, ha]
            have := reqOpFold_none d (txnReqDecodeD d) p.1
            simp only [reqOpFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode reqOpSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, reqOpFold, List.foldl_cons, ha]
            have hu := reqOpApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (reqOpApplyK d (txnReqDecodeD d) · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode reqOpSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [reqOpFold_setuf d (txnReqDecodeD d) p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : reqOpFold d (txnReqDecodeD d) (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-- **The `TxnRequest` decoder's loop body**, on a non-empty input. -/
theorem txnReqDecodeD_step (d : Nat) (t : TxnReqC) (bs : List w8) (hne : bs ≠ []) :
    txnReqDecodeD (d + 1) t bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match txnReqStep d t num wt r with
          | none => none
          | some (t', r') => txnReqDecodeD (d + 1) t' r' := by
  simp only [txnReqDecodeD]
  unfold txnReqDecodeW
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some q0 =>
    obtain ⟨num, wt, r⟩ := q0
    simp only
    split
    · rfl
    unfold txnReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : txnReqApplyK d (reqOpDecodeD d) t (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode txnReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, txnReqFold, List.foldl_cons, ha]
            have := txnReqFold_none d (reqOpDecodeD d) p.1
            simp only [txnReqFold] at this
            simp [this]
        | some t1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode txnReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, txnReqFold, List.foldl_cons, ha]
            have hu := txnReqApplyK_uf ha
            cases hf : List.foldl (fun ot p => ot.bind (txnReqApplyK d (reqOpDecodeD d) · p)) (some t1) p.1 with
            | none => rfl
            | some t2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode txnReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [txnReqFold_setuf d (reqOpDecodeD d) p.1 t (t.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : txnReqFold d (reqOpDecodeD d) (some t) p.1 with
          | none => rfl
          | some t2 =>
            simp only [Option.map_some, TxnReqC.setUf_setUf, TxnReqC.setUf_uf, List.append_assoc]

theorem reqOpDecodeD_nil (d : Nat) (c : ReqOpC) : reqOpDecodeD (d + 1) c [] = some c := by
  simp only [reqOpDecodeD]; exact reqOpDecodeW_nil _ _ c

theorem txnReqDecodeD_nil (d : Nat) (t : TxnReqC) : txnReqDecodeD (d + 1) t [] = some t := by
  simp only [txnReqDecodeD]; exact txnReqDecodeW_nil _ _ t

/-! ## The levels and their unknown fields -/

mutual
/-- **Each level of a `RequestOp`, its schema and unknown fields**: its own, its member's (and, for a
transaction, its levels). -/
def reqOpLevels : ReqOpC → List (FieldSchema × List w8)
  | ⟨none, uf⟩ => [(reqOpSchema, uf)]
  | ⟨some (.range r), uf⟩ => [(reqOpSchema, uf), (rangeReqSchema, r.uf)]
  | ⟨some (.put r), uf⟩ => [(reqOpSchema, uf), (putReqSchema, r.uf)]
  | ⟨some (.delRange r), uf⟩ => [(reqOpSchema, uf), (delRangeReqSchema, r.uf)]
  | ⟨some (.txn t), uf⟩ => (reqOpSchema, uf) :: txnReqLevels t
/-- **Each level of a `TxnRequest`**: its own, each comparison's, each operation's levels. -/
def txnReqLevels : TxnReqC → List (FieldSchema × List w8)
  | .mk cs ss fs uf => (txnReqSchema, uf) :: (cs.map fun c => (cmpSchema, c.uf)) ++ reqOpsLevels ss ++ reqOpsLevels fs
def reqOpsLevels : List ReqOpC → List (FieldSchema × List w8)
  | [] => []
  | c :: cs => reqOpLevels c ++ reqOpsLevels cs
end

/-- **The unknown fields of every level of a `RequestOp` are as the decoder leaves them.** -/
def reqOpUfOk (c : ReqOpC) : Prop := ∀ p ∈ reqOpLevels c, ufWire p.1 p.2

/-- **The unknown fields of every level of a `TxnRequest` are as the decoder leaves them.** -/
def txnReqUfOk (t : TxnReqC) : Prop := ∀ p ∈ txnReqLevels t, ufWire p.1 p.2

theorem reqOpsLevels_mem {cs : List ReqOpC} {p : FieldSchema × List w8} :
    p ∈ reqOpsLevels cs ↔ ∃ c ∈ cs, p ∈ reqOpLevels c := by
  induction cs with
  | nil => simp [reqOpsLevels]
  | cons c cs ih => simp [reqOpsLevels, ih]

/-- The member's levels. -/
def reqOpULevels : Option ReqOpU → List (FieldSchema × List w8)
  | none => []
  | some (.range r) => [(rangeReqSchema, r.uf)]
  | some (.put r) => [(putReqSchema, r.uf)]
  | some (.delRange r) => [(delRangeReqSchema, r.uf)]
  | some (.txn t) => txnReqLevels t

theorem reqOpLevels_eq (c : ReqOpC) : reqOpLevels c = (reqOpSchema, c.uf) :: reqOpULevels c.req := by
  rcases c with ⟨_ | (r | r | r | t), uf⟩ <;> rfl

theorem txnReqLevels_eq (t : TxnReqC) : txnReqLevels t = (txnReqSchema, t.uf) ::
    ((t.compare.map fun c => (cmpSchema, c.uf)) ++ reqOpsLevels t.success ++ reqOpsLevels t.failure) := by
  cases t; simp [txnReqLevels]

/-- A member's levels valid. -/
def reqOpUUfOk (o : Option ReqOpU) : Prop := ∀ p ∈ reqOpULevels o, ufWire p.1 p.2

theorem reqOpUfOk_iff (c : ReqOpC) : reqOpUfOk c ↔ ufWire reqOpSchema c.uf ∧ reqOpUUfOk c.req := by
  simp [reqOpUfOk, reqOpUUfOk, reqOpLevels_eq]

theorem txnReqUfOk_iff (t : TxnReqC) : txnReqUfOk t ↔ ufWire txnReqSchema t.uf ∧
    (∀ c ∈ t.compare, ufWire cmpSchema c.uf) ∧ (∀ c ∈ t.success, reqOpUfOk c) ∧ (∀ c ∈ t.failure, reqOpUfOk c) := by
  simp only [txnReqUfOk, txnReqLevels_eq, List.mem_cons, List.mem_append, List.mem_map, reqOpsLevels_mem,
    reqOpUfOk]
  constructor
  · intro h
    refine ⟨h _ (Or.inl rfl), ?_, ?_, ?_⟩
    · intro c hc; exact h _ (Or.inr (Or.inl (Or.inl ⟨c, hc, rfl⟩)))
    · intro c hc p hp; exact h _ (Or.inr (Or.inl (Or.inr ⟨c, hc, hp⟩)))
    · intro c hc p hp; exact h _ (Or.inr (Or.inr ⟨c, hc, hp⟩))
  · rintro ⟨h0, h1, h2, h3⟩ p hp
    rcases hp with rfl | ((⟨c, hc, rfl⟩ | ⟨c, hc, hp⟩) | ⟨c, hc, hp⟩)
    · exact h0
    · exact h1 c hc
    · exact h2 c hc p hp
    · exact h3 c hc p hp

theorem reqOpUUfOk_txn (t : TxnReqC) : reqOpUUfOk (some (.txn t)) ↔ txnReqUfOk t := Iff.rfl

theorem reqOpUUfOk_range (r : RangeReqC) : reqOpUUfOk (some (.range r)) ↔ ufWire rangeReqSchema r.uf := by
  simp [reqOpUUfOk, reqOpULevels]
theorem reqOpUUfOk_put (r : PutReqC) : reqOpUUfOk (some (.put r)) ↔ ufWire putReqSchema r.uf := by
  simp [reqOpUUfOk, reqOpULevels]
theorem reqOpUUfOk_delRange (r : DelRangeReqC) : reqOpUUfOk (some (.delRange r)) ↔ ufWire delRangeReqSchema r.uf := by
  simp [reqOpUUfOk, reqOpULevels]

/-! ## The round trip -/

theorem reqOp_recOk (num : Nat) (bs : List w8) (h1 : 1 ≤ num ∧ num ≤ 4) (h : bs.length < 2 ^ 64) :
    Wire.RecOk reqOpSchema (num, .len bs) := by
  refine ⟨h1.1, by simp; omega, ?_, h⟩
  have : num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [Wire.known, reqOpSchema, Wire.FVal.wt]

theorem txnReq_recOk (num : Nat) (bs : List w8) (h1 : 1 ≤ num ∧ num ≤ 3) (h : bs.length < 2 ^ 64) :
    Wire.RecOk txnReqSchema (num, .len bs) := by
  refine ⟨h1.1, by simp; omega, ?_, h⟩
  have : num = 1 ∨ num = 2 ∨ num = 3 := by omega
  rcases this with rfl | rfl | rfl <;> simp [Wire.known, txnReqSchema, Wire.FVal.wt]

theorem txnReqFold_append (d opDec) (ot : Option TxnReqC) (a b : List (Nat × Wire.FVal)) :
    txnReqFold d opDec ot (a ++ b) = txnReqFold d opDec (txnReqFold d opDec ot a) b := by
  simp [txnReqFold, List.foldl_append]

theorem txnReqFold_cmps (d opDec) (hd : d ≠ 0) (cs : List CmpC)
    (hk : ∀ c ∈ cs, cmpDecodeInto cmpEmpty (cmpEnc c) = some c) :
    ∀ t : TxnReqC, txnReqFold d opDec (some t) (cs.map fun c => (1, Wire.FVal.len (cmpEnc c))) =
      some (.mk (t.compare ++ cs) t.success t.failure t.uf) := by
  induction cs with
  | nil => intro t; simp [txnReqFold]; exact TxnReqC.eta t
  | cons c cs ih =>
    intro t
    have h1 := hk c (List.mem_cons_self ..)
    have := ih (fun c' hc' => hk c' (List.mem_cons_of_mem _ hc')) (t.addCompare c)
    simp only [txnReqFold, List.map_cons, List.foldl_cons, Option.bind_some, txnReqApplyK, atDepth, hd,
      ite_false, h1, Option.map_some] at this ⊢
    rw [this]
    simp [TxnReqC.addCompare]

theorem txnReqFold_ops (d opDec) (num : Nat) (hn : num = 2 ∨ num = 3) (cs : List ReqOpC)
    (hk : ∀ c ∈ cs, opDec reqOpEmpty (reqOpEnc c) = some c) :
    ∀ t : TxnReqC, txnReqFold d opDec (some t) (reqOpsRecs num cs) =
      some (if num = 2 then .mk t.compare (t.success ++ cs) t.failure t.uf
            else .mk t.compare t.success (t.failure ++ cs) t.uf) := by
  induction cs with
  | nil => intro t; rcases hn with rfl | rfl <;> simp [txnReqFold, reqOpsRecs] <;> exact TxnReqC.eta t
  | cons c cs ih =>
    intro t
    have h1 := hk c (List.mem_cons_self ..)
    rcases hn with rfl | rfl
    · have := ih (fun c' hc' => hk c' (List.mem_cons_of_mem _ hc')) (t.addSuccess c)
      simp only [txnReqFold, reqOpsRecs, List.foldl_cons, Option.bind_some, txnReqApplyK, h1,
        Option.map_some] at this ⊢
      rw [this]
      simp [TxnReqC.addSuccess]
    · have := ih (fun c' hc' => hk c' (List.mem_cons_of_mem _ hc')) (t.addFailure c)
      simp only [txnReqFold, reqOpsRecs, List.foldl_cons, Option.bind_some, txnReqApplyK, h1,
        Option.map_some] at this ⊢
      rw [this]
      simp [TxnReqC.addFailure]

theorem le_sum_map_of_mem {α : Type} {f : α → Nat} {l : List α} {a : α} (h : a ∈ l) : f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.mem_cons] at h
    simp only [List.map_cons, List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

/-- **The round trip, at every nesting the decoder's depth allows** (by induction on the size). -/
theorem decode_enc_aux : ∀ N : Nat,
    (∀ c : ReqOpC, reqOpSize c < N → reqOpUfOk c → reqOpSize c < 2 ^ 63 → ∀ d, reqOpDepth c ≤ d →
      reqOpDecodeD d reqOpEmpty (reqOpEnc c) = some c) ∧
    (∀ t : TxnReqC, txnReqSize t < N → txnReqUfOk t → txnReqSize t < 2 ^ 63 → ∀ d, txnReqDepth t ≤ d →
      txnReqDecodeD d txnReqEmpty (txnReqEnc t) = some t) := by
  intro N
  induction N with
  | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨ihc, iht⟩ := ih
    refine ⟨?_, ?_⟩
    · intro c hc hu hs d hd
      have hu' := (reqOpUfOk_iff c).1 hu
      obtain ⟨o, uf⟩ := c
      obtain ⟨hu0, hu1⟩ := hu'
      simp only at hu0 hu1
      rcases o with _ | (r | r | r | t)
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp [reqOpDepth] at hd; omega⟩
        have hdec : Wire.decode reqOpSchema (reqOpEnc ⟨none, uf⟩) = some ([], uf) :=
          Wire.decode_encode (ks := []) (fun p hp => by simp at hp) hu0
        simp only [reqOpDecodeD, reqOpDecodeW, hdec, Option.bind_some]
        simp [reqOpFold, reqOpEmpty]
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp [reqOpDepth] at hd; omega⟩
        have hd' : d' ≠ 0 := by simp [reqOpDepth] at hd; omega
        have hr : rangeReqSize r < 2 ^ 63 := by
          have := msgLen_gt (rangeReqSize r); simp only [reqOpSize] at hs; omega
        have hl : (rangeReqEnc r).length < 2 ^ 64 := by rw [rangeReqEnc_length]; omega
        have hdec : Wire.decode reqOpSchema (reqOpEnc ⟨some (.range r), uf⟩) =
            some ([(1, .len (rangeReqEnc r))], uf) :=
          Wire.decode_encode (ks := [(1, .len (rangeReqEnc r))]) (fun p hp => by
            simp only [List.mem_singleton] at hp; subst hp; exact reqOp_recOk 1 _ (by omega) hl) hu0
        simp only [reqOpDecodeD, reqOpDecodeW, hdec, Option.bind_some]
        have e := rangeReqDecodeC_enc r ((reqOpUUfOk_range r).1 hu1)
          (by have := rangeReqSize_key_le r; omega) (by have := rangeReqSize_rangeEnd_le r; omega)
        simp only [rangeReqDecodeC] at e
        simp [reqOpFold, reqOpApplyK, atDepth, hd', ReqOpN.rangeOr, reqOpEmpty, e]
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp [reqOpDepth] at hd; omega⟩
        have hd' : d' ≠ 0 := by simp [reqOpDepth] at hd; omega
        have hr : putReqSize r < 2 ^ 63 := by
          have := msgLen_gt (putReqSize r); simp only [reqOpSize] at hs; omega
        have hl : (putReqEnc r).length < 2 ^ 64 := by rw [putReqEnc_length]; omega
        have hdec : Wire.decode reqOpSchema (reqOpEnc ⟨some (.put r), uf⟩) =
            some ([(2, .len (putReqEnc r))], uf) :=
          Wire.decode_encode (ks := [(2, .len (putReqEnc r))]) (fun p hp => by
            simp only [List.mem_singleton] at hp; subst hp; exact reqOp_recOk 2 _ (by omega) hl) hu0
        simp only [reqOpDecodeD, reqOpDecodeW, hdec, Option.bind_some]
        have e := putReqDecodeC_enc r ((reqOpUUfOk_put r).1 hu1)
          (by have := putReqSize_key_le r; omega) (by have := putReqSize_value_le r; omega)
        simp only [putReqDecodeC] at e
        simp [reqOpFold, reqOpApplyK, atDepth, hd', ReqOpN.putOr, reqOpEmpty, e]
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp [reqOpDepth] at hd; omega⟩
        have hd' : d' ≠ 0 := by simp [reqOpDepth] at hd; omega
        have hr : delRangeReqSize r < 2 ^ 63 := by
          have := msgLen_gt (delRangeReqSize r); simp only [reqOpSize] at hs; omega
        have hl : (delRangeReqEnc r).length < 2 ^ 64 := by rw [delRangeReqEnc_length]; omega
        have hdec : Wire.decode reqOpSchema (reqOpEnc ⟨some (.delRange r), uf⟩) =
            some ([(3, .len (delRangeReqEnc r))], uf) :=
          Wire.decode_encode (ks := [(3, .len (delRangeReqEnc r))]) (fun p hp => by
            simp only [List.mem_singleton] at hp; subst hp; exact reqOp_recOk 3 _ (by omega) hl) hu0
        simp only [reqOpDecodeD, reqOpDecodeW, hdec, Option.bind_some]
        have e := delRangeReqDecodeC_enc r ((reqOpUUfOk_delRange r).1 hu1)
          (by have := delRangeReqSize_key_le r; omega) (by have := delRangeReqSize_rangeEnd_le r; omega)
        simp only [delRangeReqDecodeC] at e
        simp [reqOpFold, reqOpApplyK, atDepth, hd', ReqOpN.delRangeOr, reqOpEmpty, e]
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp [reqOpDepth] at hd; omega⟩
        have hdt : txnReqDepth t ≤ d' := by simp [reqOpDepth] at hd; omega
        have hlt : txnReqSize t < N := by
          have := msgLen_gt (txnReqSize t); simp only [reqOpSize] at hc; omega
        have hr : txnReqSize t < 2 ^ 63 := by
          have := msgLen_gt (txnReqSize t); simp only [reqOpSize] at hs; omega
        have hl : (txnReqEnc t).length < 2 ^ 64 := by rw [txnReqEnc_length]; omega
        have hdec : Wire.decode reqOpSchema (reqOpEnc ⟨some (.txn t), uf⟩) =
            some ([(4, .len (txnReqEnc t))], uf) :=
          Wire.decode_encode (ks := [(4, .len (txnReqEnc t))]) (fun p hp => by
            simp only [List.mem_singleton] at hp; subst hp; exact reqOp_recOk 4 _ (by omega) hl) hu0
        simp only [reqOpDecodeD, reqOpDecodeW, hdec, Option.bind_some]
        have e := iht t hlt ((reqOpUUfOk_txn t).1 hu1) hr d' hdt
        simp [reqOpFold, reqOpApplyK, ReqOpN.txnOr, reqOpEmpty, e]
    · intro t ht hu hs d hd
      obtain ⟨hu0, hu1, hu2, hu3⟩ := (txnReqUfOk_iff t).1 hu
      rcases t with ⟨cs, ss, fs, uf⟩
      simp only [TxnReqC.compare_mk, TxnReqC.success_mk, TxnReqC.failure_mk, TxnReqC.uf_mk] at hu0 hu1 hu2 hu3
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp [txnReqDepth] at hd; omega⟩
      simp only [txnReqDepth] at hd
      simp only [txnReqSize] at ht hs
      -- each element decodes back
      have hcs : ∀ c ∈ cs, cmpDecodeInto cmpEmpty (cmpEnc c) = some c := by
        intro c hc
        have hle : msgLen (cmpSize c) ≤ (cs.map fun c => msgLen (cmpSize c)).sum :=
          le_sum_map_of_mem (f := fun c => msgLen (cmpSize c)) hc
        have := msgLen_gt (cmpSize c)
        exact cmpDecodeC_enc c (hu1 c hc) (by have := cmpSize_key_le c; omega)
          (by have := cmpSize_rangeEnd_le c; omega) (cmpSize_tu_ok c (by omega))
      have hops : ∀ (l : List ReqOpC), reqOpsSize l ≤ reqOpsSize ss + reqOpsSize fs → reqOpsDepth l ≤ d' →
          (∀ c ∈ l, reqOpUfOk c) → ∀ c ∈ l, reqOpDecodeD d' reqOpEmpty (reqOpEnc c) = some c := by
        intro l hl hld hlu c hc
        have h1 := reqOpsSize_mem_le hc
        have h2 := msgLen_gt (reqOpSize c)
        exact ihc c (by omega) (hlu c hc) (by omega) d' (Nat.le_trans (reqOpsDepth_mem_le hc) hld)
      have hd' : cs ≠ [] → d' ≠ 0 := by intro hne; simp [hne] at hd; omega
      -- the records
      have hrecs : ∀ p ∈ txnReqRecs (.mk cs ss fs uf), Wire.RecOk txnReqSchema p := by
        intro p hp
        simp only [txnReqRecs, TxnReqC.compare_mk, TxnReqC.success_mk, TxnReqC.failure_mk, List.mem_append,
          List.mem_map, reqOpsRecs_eq] at hp
        rcases hp with (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
        · have hle : msgLen (cmpSize c) ≤ (cs.map fun c => msgLen (cmpSize c)).sum :=
            le_sum_map_of_mem (f := fun c => msgLen (cmpSize c)) hc
          have := msgLen_gt (cmpSize c)
          exact txnReq_recOk 1 _ (by omega) (by rw [cmpEnc_length]; omega)
        · have := reqOpsSize_mem_le hc; have := msgLen_gt (reqOpSize c)
          exact txnReq_recOk 2 _ (by omega) (by rw [reqOpEnc_length]; omega)
        · have := reqOpsSize_mem_le hc; have := msgLen_gt (reqOpSize c)
          exact txnReq_recOk 3 _ (by omega) (by rw [reqOpEnc_length]; omega)
      have hdec : Wire.decode txnReqSchema (txnReqEnc (.mk cs ss fs uf)) =
          some (txnReqRecs (.mk cs ss fs uf), uf) := by
        rw [txnReqEnc_eq]; exact Wire.decode_encode hrecs hu0
      simp only [txnReqDecodeD, txnReqDecodeW, hdec, Option.bind_some]
      simp only [txnReqRecs, TxnReqC.compare_mk, TxnReqC.success_mk, TxnReqC.failure_mk, txnReqFold_append]
      have e1 : txnReqFold d' (reqOpDecodeD d') (some txnReqEmpty) (cs.map fun c => (1, Wire.FVal.len (cmpEnc c))) =
          some (.mk cs [] [] []) := by
        by_cases hne : cs = []
        · subst hne; rfl
        · rw [txnReqFold_cmps d' _ (hd' hne) cs hcs]; rfl
      rw [e1, txnReqFold_ops d' _ 2 (Or.inl rfl) ss (hops ss (by omega) (by omega) hu2),
        txnReqFold_ops d' _ 3 (Or.inr rfl) fs (hops fs (by omega) (by omega) hu3)]
      simp [TxnReqC.setUf, txnReqEmpty]

/-- **`proto.Unmarshal` decodes a `RequestOp`'s encoding back to it**, its nesting within the limit. -/
theorem reqOpDecodeC_enc (c : ReqOpC) (hu : reqOpUfOk c) (hs : reqOpSize c < 2 ^ 63)
    (hd : reqOpDepth c ≤ pbRecursionLimit) : reqOpDecodeC (reqOpEnc c) = some c :=
  (decode_enc_aux (reqOpSize c + 1)).1 c (by omega) hu hs _ hd

/-- **`proto.Unmarshal` decodes a `TxnRequest`'s encoding back to it**, its nesting within the limit. -/
theorem txnReqDecodeC_enc (t : TxnReqC) (hu : txnReqUfOk t) (hs : txnReqSize t < 2 ^ 63)
    (hd : txnReqDepth t ≤ pbRecursionLimit) : txnReqDecodeC (txnReqEnc t) = some t :=
  (decode_enc_aux (txnReqSize t + 1)).2 t (by omega) hu hs _ hd

/-! ## One record (`PbModelDecodeField`) -/

theorem known_reqOp (num wt : Nat) :
    Wire.known reqOpSchema num wt = true ↔ (num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 2 := by
  simp only [Wire.known, reqOpSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem known_txnReq (num wt : Nat) :
    Wire.known txnReqSchema num wt = true ↔ (num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2 := by
  simp only [Wire.known, txnReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem reqOpStep_len (d : Nat) (c : ReqOpC) (num : Nat) (hn : num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4)
    (bs : List w8) :
    reqOpStep d c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (reqOpApplyK d (txnReqDecodeD d) c (num, .len body)).map fun c' => (c', r) := by
  unfold reqOpStep
  have : Wire.known reqOpSchema num 2 = true := (known_reqOp num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem reqOpStep_unknown (d : Nat) (c : ReqOpC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 2)) :
    reqOpStep d c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold reqOpStep
  have : Wire.known reqOpSchema num wt = false := by
    cases hk : Wire.known reqOpSchema num wt
    · rfl
    · exact absurd ((known_reqOp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

theorem txnReqStep_len (d : Nat) (t : TxnReqC) (num : Nat) (hn : num = 1 ∨ num = 2 ∨ num = 3) (bs : List w8) :
    txnReqStep d t num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (txnReqApplyK d (reqOpDecodeD d) t (num, .len body)).map fun t' => (t', r) := by
  unfold txnReqStep
  have : Wire.known txnReqSchema num 2 = true := (known_txnReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem txnReqStep_unknown (d : Nat) (t : TxnReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2)) :
    txnReqStep d t num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        (t.setUf (t.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length)), r) := by
  unfold txnReqStep
  have : Wire.known txnReqSchema num wt = false := by
    cases hk : Wire.known txnReqSchema num wt
    · rfl
    · exact absurd ((known_txnReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

theorem reqOpStep_drop {d : Nat} {c c' : ReqOpC} {num wt : Nat} {bs r : List w8}
    (h : reqOpStep d c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold reqOpStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : reqOpApplyK d (txnReqDecodeD d) c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem txnReqStep_drop {d : Nat} {t t' : TxnReqC} {num wt : Nat} {bs r : List w8}
    (h : txnReqStep d t num wt bs = some (t', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold txnReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : txnReqApplyK d (reqOpDecodeD d) t (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

/-! ## The decoded content's size -/

theorem putReqSize_empty : putReqSize putReqEmpty = 0 := by decide
theorem delRangeReqSize_empty : delRangeReqSize delRangeReqEmpty = 0 := by decide
theorem txnReqSize_empty : txnReqSize txnReqEmpty = 0 := rfl
theorem reqOpSize_empty : reqOpSize reqOpEmpty = 0 := rfl

theorem txn_varintSize_mul128 (x : Nat) (hx : 1 ≤ x) : varintSize (128 * x) = varintSize x + 1 := by
  unfold varintSize
  rw [Wire.varintEnc_ge128 (by omega)]
  simp only [List.length_cons]
  rw [show 128 * x / 128 = x by omega]

theorem txn_varintSize_two (x : Nat) : varintSize (2 * x) ≤ varintSize x + 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have := varintSize_mono (128 * x) (2 * x) (by omega)
    rw [txn_varintSize_mul128 x (by omega)] at this
    exact this

/-- A nested message's record, its message grown by its bytes' decoding. -/
theorem msgLen_grow (x y m : Nat) (h : y ≤ x + 2 * m) : msgLen y ≤ msgLen x + 1 + varintSize m + 2 * m := by
  have h1 := varintSize_mono (x + 2 * m) y h
  have h2 := varintSize_add_le x (2 * m)
  have h3 := txn_varintSize_two m
  unfold msgLen; omega

theorem msgLen_zero : msgLen 0 = 2 := by
  simp [msgLen, varintSize, Wire.varintEnc_lt128]

theorem reqOp_rangeOr_le (c : ReqOpC) : msgLen (rangeReqSize c.rangeOr) ≤ reqOpUSize c.req + 2 := by
  rcases c with ⟨_ | (r | r | r | t), uf⟩ <;>
    simp [ReqOpN.rangeOr, reqOpUSize, rangeReqSize_empty, msgLen_zero]
theorem reqOp_putOr_le (c : ReqOpC) : msgLen (putReqSize c.putOr) ≤ reqOpUSize c.req + 2 := by
  rcases c with ⟨_ | (r | r | r | t), uf⟩ <;>
    simp [ReqOpN.putOr, reqOpUSize, putReqSize_empty, msgLen_zero]
theorem reqOp_delRangeOr_le (c : ReqOpC) : msgLen (delRangeReqSize c.delRangeOr) ≤ reqOpUSize c.req + 2 := by
  rcases c with ⟨_ | (r | r | r | t), uf⟩ <;>
    simp [ReqOpN.delRangeOr, reqOpUSize, delRangeReqSize_empty, msgLen_zero]
theorem reqOp_txnOr_le (c : ReqOpC) : msgLen (txnReqSize c.txnOr) ≤ reqOpUSize c.req + 2 := by
  rcases c with ⟨_ | (r | r | r | t), uf⟩ <;>
    simp [ReqOpN.txnOr, reqOpUSize, txnReqSize_empty, msgLen_zero]

/-- One record's growth of a `RequestOp`, its nested transactions' decoder bounded likewise. -/
theorem reqOpStep_size (d : Nat)
    (ih : ∀ (bs : List w8) (t t' : TxnReqC), txnReqDecodeD d t bs = some t' →
      txnReqSize t' ≤ txnReqSize t + 2 * bs.length)
    {c c1 : ReqOpC} {num wt : Nat} {r r1 : List w8} (h : reqOpStep d c num wt r = some (c1, r1)) :
    reqOpSize c1 + 2 * r1.length ≤ reqOpSize c + 2 * (varintSize (num * 8 + wt) + r.length) := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    rw [reqOpStep_len d c num hn] at h
    cases hl : Wire.readLen r with
    | none => simp [hl] at h
    | some p =>
      obtain ⟨body, r'⟩ := p
      simp only [hl] at h
      obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
      obtain ⟨hs, -⟩ := readVarint_size hv
      have hbl : (r0.take m).length = m := by simp; omega
      have hvm := varintSize_pos1 m
      rw [reqOpSize_eq c]
      rcases hn with rfl | rfl | rfl | rfl
      · simp only [reqOpApplyK, atDepth] at h
        split at h
        · simp at h
        cases hd : rangeReqDecodeInto c.rangeOr (r0.take m) with
        | none => simp [hd] at h
        | some x =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := rangeReqDecodeInto_size _ _ _ _ (Nat.le_refl _) hd
          rw [hbl] at h1
          have h2 := msgLen_grow _ _ m h1
          have h3 := reqOp_rangeOr_le c
          simp only [reqOpSize, List.length_drop]
          omega
      · simp only [reqOpApplyK, atDepth] at h
        split at h
        · simp at h
        cases hd : putReqDecodeInto c.putOr (r0.take m) with
        | none => simp [hd] at h
        | some x =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := putReqDecodeInto_size _ _ _ _ (Nat.le_refl _) hd
          rw [hbl] at h1
          have h2 := msgLen_grow (putReqSize c.putOr) (putReqSize x) m (by omega)
          have h3 := reqOp_putOr_le c
          simp only [reqOpSize, List.length_drop]
          omega
      · simp only [reqOpApplyK, atDepth] at h
        split at h
        · simp at h
        cases hd : delRangeReqDecodeInto c.delRangeOr (r0.take m) with
        | none => simp [hd] at h
        | some x =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := delRangeReqDecodeInto_size _ _ _ _ (Nat.le_refl _) hd
          rw [hbl] at h1
          have h2 := msgLen_grow (delRangeReqSize c.delRangeOr) (delRangeReqSize x) m (by omega)
          have h3 := reqOp_delRangeOr_le c
          simp only [reqOpSize, List.length_drop]
          omega
      · simp only [reqOpApplyK] at h
        cases hd : txnReqDecodeD d c.txnOr (r0.take m) with
        | none => simp [hd] at h
        | some x =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := ih _ _ _ hd
          rw [hbl] at h1
          have h2 := msgLen_grow _ _ m h1
          have h3 := reqOp_txnOr_le c
          simp only [reqOpSize, List.length_drop]
          omega
  · rw [reqOpStep_unknown _ _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      rw [reqOpSize_eq, reqOpSize_eq]
      simp only [List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- One record's growth of a `TxnRequest`, its elements' decoder bounded likewise. -/
theorem txnReqStep_size (d : Nat)
    (ih : ∀ (bs : List w8) (c c' : ReqOpC), reqOpDecodeD d c bs = some c' →
      reqOpSize c' ≤ reqOpSize c + 2 * bs.length)
    {t t1 : TxnReqC} {num wt : Nat} {r r1 : List w8} (h : txnReqStep d t num wt r = some (t1, r1)) :
    txnReqSize t1 + 2 * r1.length ≤ txnReqSize t + 2 * (varintSize (num * 8 + wt) + r.length) := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    rw [txnReqStep_len d t num hn] at h
    cases hl : Wire.readLen r with
    | none => simp [hl] at h
    | some p =>
      obtain ⟨body, r'⟩ := p
      simp only [hl] at h
      obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
      obtain ⟨hs, -⟩ := readVarint_size hv
      have hbl : (r0.take m).length = m := by simp; omega
      have hvm := varintSize_pos1 m
      rcases hn with rfl | rfl | rfl
      · simp only [txnReqApplyK, atDepth] at h
        split at h
        · simp at h
        cases hd : cmpDecodeInto cmpEmpty (r0.take m) with
        | none => simp [hd] at h
        | some x =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := cmpDecodeInto_size _ _ _ _ (Nat.le_refl _) hd
          rw [hbl, cmpSize_empty] at h1
          have h2 := msgLen_grow 0 _ m (by omega)
          rw [txnReqSize_eq, txnReqSize_eq]
          simp only [TxnReqC.addCompare, TxnReqC.compare_mk, TxnReqC.success_mk, TxnReqC.failure_mk,
            TxnReqC.uf_mk, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, List.length_drop, msgLen_zero] at h2 ⊢
          omega
      · simp only [txnReqApplyK] at h
        cases hd : reqOpDecodeD d reqOpEmpty (r0.take m) with
        | none => simp [hd] at h
        | some x =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := ih _ _ _ hd
          rw [hbl, reqOpSize_empty] at h1
          have h2 := msgLen_grow 0 _ m (by omega)
          rw [txnReqSize_eq, txnReqSize_eq]
          simp only [TxnReqC.addSuccess, TxnReqC.compare_mk, TxnReqC.success_mk, TxnReqC.failure_mk,
            TxnReqC.uf_mk, reqOpsSize_append, reqOpsSize, List.length_drop, msgLen_zero] at h2 ⊢
          omega
      · simp only [txnReqApplyK] at h
        cases hd : reqOpDecodeD d reqOpEmpty (r0.take m) with
        | none => simp [hd] at h
        | some x =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := ih _ _ _ hd
          rw [hbl, reqOpSize_empty] at h1
          have h2 := msgLen_grow 0 _ m (by omega)
          rw [txnReqSize_eq, txnReqSize_eq]
          simp only [TxnReqC.addFailure, TxnReqC.compare_mk, TxnReqC.success_mk, TxnReqC.failure_mk,
            TxnReqC.uf_mk, reqOpsSize_append, reqOpsSize, List.length_drop, msgLen_zero] at h2 ⊢
          omega
  · rw [txnReqStep_unknown _ _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      rw [txnReqSize_eq, txnReqSize_eq]
      simp only [TxnReqC.setUf_compare, TxnReqC.setUf_success, TxnReqC.setUf_failure, TxnReqC.setUf_uf,
        List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem decode_size_aux : ∀ d : Nat,
    (∀ (bs : List w8) (c c' : ReqOpC), reqOpDecodeD d c bs = some c' →
      reqOpSize c' ≤ reqOpSize c + 2 * bs.length) ∧
    (∀ (bs : List w8) (t t' : TxnReqC), txnReqDecodeD d t bs = some t' →
      txnReqSize t' ≤ txnReqSize t + 2 * bs.length) := by
  intro d
  induction d with
  | zero => exact ⟨fun _ _ _ h => by simp [reqOpDecodeD] at h, fun _ _ _ h => by simp [txnReqDecodeD] at h⟩
  | succ d ih =>
    obtain ⟨ihc, iht⟩ := ih
    refine ⟨fun bs c c' h => ?_, fun bs t t' h => ?_⟩
    · have key : ∀ (n : Nat) (bs : List w8) (c c' : ReqOpC), bs.length ≤ n → reqOpDecodeD (d + 1) c bs = some c' →
          reqOpSize c' ≤ reqOpSize c + 2 * bs.length := by
        intro n
        induction n with
        | zero =>
          intro bs c c' hn h
          have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst this
          rw [reqOpDecodeD_nil] at h
          cases h; simp
        | succ n ihn =>
          intro bs c c' hn h
          by_cases hne : bs = []
          · subst hne
            rw [reqOpDecodeD_nil] at h
            cases h; simp
          rw [reqOpDecodeD_step d c bs hne] at h
          cases ht : Wire.readTag (2 ^ 29) bs with
          | none => simp [ht] at h
          | some q =>
            obtain ⟨num, wt, r⟩ := q
            simp only [ht] at h
            split at h
            · cases h
            cases hst : reqOpStep d c num wt r with
            | none => simp [hst] at h
            | some p =>
              obtain ⟨c1, r1⟩ := p
              simp only [hst] at h
              obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
              have htg := varintSize_val_le tg
              rw [htval] at htg
              have h1 : 1 ≤ tg.length := htv.1
              have hs1 := reqOpStep_size d iht hst
              have hsuf := (reqOpStep_drop hst).2
              have := ihn r1 c1 c' (by simp only [List.length_append] at hn; omega) h
              simp only [List.length_append]
              omega
      exact key bs.length bs c c' (Nat.le_refl _) h
    · have key : ∀ (n : Nat) (bs : List w8) (c c' : TxnReqC), bs.length ≤ n → txnReqDecodeD (d + 1) c bs = some c' →
          txnReqSize c' ≤ txnReqSize c + 2 * bs.length := by
        intro n
        induction n with
        | zero =>
          intro bs c c' hn h
          have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst this
          rw [txnReqDecodeD_nil] at h
          cases h; simp
        | succ n ihn =>
          intro bs c c' hn h
          by_cases hne : bs = []
          · subst hne
            rw [txnReqDecodeD_nil] at h
            cases h; simp
          rw [txnReqDecodeD_step d c bs hne] at h
          cases ht : Wire.readTag (2 ^ 29) bs with
          | none => simp [ht] at h
          | some q =>
            obtain ⟨num, wt, r⟩ := q
            simp only [ht] at h
            split at h
            · cases h
            cases hst : txnReqStep d c num wt r with
            | none => simp [hst] at h
            | some p =>
              obtain ⟨c1, r1⟩ := p
              simp only [hst] at h
              obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
              have htg := varintSize_val_le tg
              rw [htval] at htg
              have h1 : 1 ≤ tg.length := htv.1
              have hs1 := txnReqStep_size d ihc hst
              have hsuf := (txnReqStep_drop hst).2
              have := ihn r1 c1 c' (by simp only [List.length_append] at hn; omega) h
              simp only [List.length_append]
              omega
      exact key bs.length bs t t' (Nat.le_refl _) h

/-- **`proto.Unmarshal`'s `RequestOp` is at most twice its bytes** (an enum's re-encoding: `Compare`'s). -/
theorem reqOpDecodeC_size {bs : List w8} {c : ReqOpC} (h : reqOpDecodeC bs = some c) :
    reqOpSize c ≤ 2 * bs.length := by
  have := (decode_size_aux _).1 bs reqOpEmpty c h
  rw [reqOpSize_empty] at this; omega

theorem txnReqDecodeC_size {bs : List w8} {t : TxnReqC} (h : txnReqDecodeC bs = some t) :
    txnReqSize t ≤ 2 * bs.length := by
  have := (decode_size_aux _).2 bs txnReqEmpty t h
  rw [txnReqSize_empty] at this; omega

/-! ## The decoded content's validity -/

theorem rangeReqDecodeInto_ufOk {c c' : RangeReqC} {bs : List w8} (hc : ufWire rangeReqSchema c.uf)
    (h : rangeReqDecodeInto c bs = some c') : ufWire rangeReqSchema c'.uf := by
  unfold rangeReqDecodeInto at h
  cases hd : Wire.decode rangeReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    exact ufWire_append hc (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))

theorem putReqDecodeInto_ufOk {c c' : PutReqC} {bs : List w8} (hc : ufWire putReqSchema c.uf)
    (h : putReqDecodeInto c bs = some c') : ufWire putReqSchema c'.uf := by
  unfold putReqDecodeInto at h
  cases hd : Wire.decode putReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    exact ufWire_append hc (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))

theorem delRangeReqDecodeInto_ufOk {c c' : DelRangeReqC} {bs : List w8} (hc : ufWire delRangeReqSchema c.uf)
    (h : delRangeReqDecodeInto c bs = some c') : ufWire delRangeReqSchema c'.uf := by
  unfold delRangeReqDecodeInto at h
  cases hd : Wire.decode delRangeReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    exact ufWire_append hc (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))

theorem reqOpApplyK_valid (d : Nat) (txnDec : TxnReqC → List w8 → Option TxnReqC)
    (ih : ∀ t bs t', txnDec t bs = some t' → txnReqUfOk t → txnReqUfOk t')
    {c c1 : ReqOpC} {p : Nat × Wire.FVal} (hc : reqOpUUfOk c.req)
    (h : reqOpApplyK d txnDec c p = some c1) : reqOpUUfOk c1.req := by
  unfold reqOpApplyK at h
  split at h
  · simp only [atDepth] at h; split at h; · simp at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine (reqOpUUfOk_range x).2 (rangeReqDecodeInto_ufOk ?_ hx)
    rcases c with ⟨_ | (r | r | r | t), uf⟩ <;> simp [ReqOpN.rangeOr, rangeReqEmpty] at hc ⊢
    · exact .nil
    · exact (reqOpUUfOk_range r).1 hc
    all_goals exact .nil
  · simp only [atDepth] at h; split at h; · simp at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine (reqOpUUfOk_put x).2 (putReqDecodeInto_ufOk ?_ hx)
    rcases c with ⟨_ | (r | r | r | t), uf⟩ <;> simp [ReqOpN.putOr, putReqEmpty] at hc ⊢
    · exact .nil
    · exact .nil
    · exact (reqOpUUfOk_put r).1 hc
    all_goals exact .nil
  · simp only [atDepth] at h; split at h; · simp at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine (reqOpUUfOk_delRange x).2 (delRangeReqDecodeInto_ufOk ?_ hx)
    rcases c with ⟨_ | (r | r | r | t), uf⟩ <;> simp [ReqOpN.delRangeOr, delRangeReqEmpty] at hc ⊢
    · exact .nil
    · exact .nil
    · exact .nil
    · exact (reqOpUUfOk_delRange r).1 hc
    · exact .nil
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine (reqOpUUfOk_txn x).2 (ih _ _ _ hx ?_)
    rcases c with ⟨_ | (r | r | r | t), uf⟩ <;> simp only [ReqOpN.txnOr]
    · intro p hp; simp [txnReqEmpty, txnReqLevels, reqOpsLevels] at hp; subst hp; exact .nil
    · intro p hp; simp [txnReqEmpty, txnReqLevels, reqOpsLevels] at hp; subst hp; exact .nil
    · intro p hp; simp [txnReqEmpty, txnReqLevels, reqOpsLevels] at hp; subst hp; exact .nil
    · intro p hp; simp [txnReqEmpty, txnReqLevels, reqOpsLevels] at hp; subst hp; exact .nil
    · exact (reqOpUUfOk_txn t).1 hc
  · cases h; exact hc

theorem txnReqApplyK_valid (d : Nat) (opDec : ReqOpC → List w8 → Option ReqOpC)
    (ih : ∀ c bs c', opDec c bs = some c' → reqOpUfOk c → reqOpUfOk c')
    {t t1 : TxnReqC} {p : Nat × Wire.FVal}
    (hc : (∀ c ∈ t.compare, ufWire cmpSchema c.uf) ∧ (∀ c ∈ t.success, reqOpUfOk c) ∧ (∀ c ∈ t.failure, reqOpUfOk c))
    (h : txnReqApplyK d opDec t p = some t1) :
    (∀ c ∈ t1.compare, ufWire cmpSchema c.uf) ∧ (∀ c ∈ t1.success, reqOpUfOk c) ∧ (∀ c ∈ t1.failure, reqOpUfOk c) := by
  have he : reqOpUfOk reqOpEmpty := by
    intro p hp; simp [reqOpEmpty, reqOpLevels] at hp; subst hp; exact .nil
  obtain ⟨h1, h2, h3⟩ := hc
  unfold txnReqApplyK at h
  split at h
  · simp only [atDepth] at h; split at h; · simp at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine ⟨?_, h2, h3⟩
    intro c hc
    simp only [TxnReqC.addCompare, TxnReqC.compare_mk, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact h1 c hc
    · exact cmpDecodeC_uf hx
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine ⟨h1, ?_, h3⟩
    intro c hc
    simp only [TxnReqC.addSuccess, TxnReqC.success_mk, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact h2 c hc
    · exact ih _ _ _ hx he
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine ⟨h1, h2, ?_⟩
    intro c hc
    simp only [TxnReqC.addFailure, TxnReqC.failure_mk, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact h3 c hc
    · exact ih _ _ _ hx he
  · cases h; exact ⟨h1, h2, h3⟩

theorem decode_valid_aux : ∀ d : Nat,
    (∀ (c : ReqOpC) (bs : List w8) (c' : ReqOpC), reqOpDecodeD d c bs = some c' → reqOpUfOk c → reqOpUfOk c') ∧
    (∀ (t : TxnReqC) (bs : List w8) (t' : TxnReqC), txnReqDecodeD d t bs = some t' → txnReqUfOk t →
      txnReqUfOk t') := by
  intro d
  induction d with
  | zero => exact ⟨fun _ _ _ h => by simp [reqOpDecodeD] at h, fun _ _ _ h => by simp [txnReqDecodeD] at h⟩
  | succ d ih =>
    obtain ⟨ihc, iht⟩ := ih
    refine ⟨fun c bs c' h hc => ?_, fun t bs t' h ht => ?_⟩
    · simp only [reqOpDecodeD, reqOpDecodeW] at h
      cases hd : Wire.decode reqOpSchema bs with
      | none => simp [hd] at h
      | some p =>
        simp only [hd, Option.bind_some] at h
        cases hf : reqOpFold d (txnReqDecodeD d) (some c) p.1 with
        | none => simp [hf] at h
        | some c2 =>
          simp only [hf, Option.map_some, Option.some.injEq] at h
          subst h
          have hfold : ∀ (ks : List (Nat × Wire.FVal)) (a b : ReqOpC), reqOpUUfOk a.req →
              reqOpFold d (txnReqDecodeD d) (some a) ks = some b → reqOpUUfOk b.req := by
            intro ks
            induction ks with
            | nil => intro a b ha hb; simp [reqOpFold] at hb; subst hb; exact ha
            | cons q ks ihk =>
              intro a b ha hb
              simp only [reqOpFold, List.foldl_cons, Option.bind_some] at hb
              cases h1 : reqOpApplyK d (txnReqDecodeD d) a q with
              | none =>
                rw [h1] at hb
                have := reqOpFold_none d (txnReqDecodeD d) ks
                simp only [reqOpFold] at this
                rw [this] at hb; cases hb
              | some a1 =>
                rw [h1] at hb
                exact ihk a1 b (reqOpApplyK_valid d _ iht ha h1) hb
          have hc' := (reqOpUfOk_iff c).1 hc
          refine (reqOpUfOk_iff _).2 ⟨?_, hfold p.1 c c2 hc'.2 hf⟩
          exact ufWire_append hc'.1 (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))
    · simp only [txnReqDecodeD, txnReqDecodeW] at h
      cases hd : Wire.decode txnReqSchema bs with
      | none => simp [hd] at h
      | some p =>
        simp only [hd, Option.bind_some] at h
        cases hf : txnReqFold d (reqOpDecodeD d) (some t) p.1 with
        | none => simp [hf] at h
        | some t2 =>
          simp only [hf, Option.map_some, Option.some.injEq] at h
          subst h
          have hfold : ∀ (ks : List (Nat × Wire.FVal)) (a b : TxnReqC),
              ((∀ c ∈ a.compare, ufWire cmpSchema c.uf) ∧ (∀ c ∈ a.success, reqOpUfOk c) ∧
                (∀ c ∈ a.failure, reqOpUfOk c)) →
              txnReqFold d (reqOpDecodeD d) (some a) ks = some b →
              ((∀ c ∈ b.compare, ufWire cmpSchema c.uf) ∧ (∀ c ∈ b.success, reqOpUfOk c) ∧
                (∀ c ∈ b.failure, reqOpUfOk c)) := by
            intro ks
            induction ks with
            | nil => intro a b ha hb; simp [txnReqFold] at hb; subst hb; exact ha
            | cons q ks ihk =>
              intro a b ha hb
              simp only [txnReqFold, List.foldl_cons, Option.bind_some] at hb
              cases h1 : txnReqApplyK d (reqOpDecodeD d) a q with
              | none =>
                rw [h1] at hb
                have := txnReqFold_none d (reqOpDecodeD d) ks
                simp only [txnReqFold] at this
                rw [this] at hb; cases hb
              | some a1 =>
                rw [h1] at hb
                exact ihk a1 b (txnReqApplyK_valid d _ ihc ha h1) hb
          have ht' := (txnReqUfOk_iff t).1 ht
          have := hfold p.1 t t2 ht'.2 hf
          refine (txnReqUfOk_iff _).2 ⟨?_, ?_⟩
          · simp only [TxnReqC.setUf_uf]
            exact ufWire_append ht'.1 (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))
          · simpa using this

theorem reqOpDecodeC_valid {bs : List w8} {c : ReqOpC} (h : reqOpDecodeC bs = some c) : reqOpUfOk c :=
  (decode_valid_aux _).1 _ _ _ h (by intro p hp; simp [reqOpEmpty, reqOpLevels] at hp; subst hp; exact .nil)

theorem txnReqDecodeC_valid {bs : List w8} {t : TxnReqC} (h : txnReqDecodeC bs = some t) : txnReqUfOk t :=
  (decode_valid_aux _).2 _ _ _ h (by
    intro p hp; simp [txnReqEmpty, txnReqLevels, reqOpsLevels] at hp; subst hp; exact .nil)

end EtcdPb
end EtcdGrove
end Perennial
