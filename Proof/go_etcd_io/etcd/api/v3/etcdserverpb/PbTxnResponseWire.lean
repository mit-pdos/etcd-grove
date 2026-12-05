/-
**The wire format of `etcdserverpb.ResponseOp` and `etcdserverpb.TxnResponse`, together** (#37 S4.3 batch E,
2026-12-03): the two types nest each other (a `ResponseOp`'s member `response_txn` is a `TxnResponse`, whose
`responses` are `ResponseOp`s), so their contents are one nested inductive and every function on them is defined
by structural recursion over it (or over the decoder's depth), as `RequestOp`'s and `TxnRequest`'s
(`PbTxnRequestWire.lean`, whose `msgLen`, `msgRec`, `atDepth` and `pbRecursionLimit` this file uses). Pure (no Go
type); the message types over them are `PbTxnResponse.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message ResponseOp {
      oneof response { RangeResponse response_range = 1;  PutResponse response_put = 2;
                       DeleteRangeResponse response_delete_range = 3;  TxnResponse response_txn = 4; }
    }
    message TxnResponse {
      ResponseHeader header = 1;  bool succeeded = 2;  repeated ResponseOp responses = 3;
    }

- **The content** (`RespOpC`, `TxnRespC`): a `ResponseOp` holds its oneof's member, if set, with that member's
  content (`RespOpUN`), and its unknown fields; a `TxnResponse` its header (if set), its flag, its list of
  operations and its unknown fields.
- **The encoding** as protobuf-go writes it (the oneof's set member whatever its value; the header, the flag if
  true, each element of `responses` its own record), **its size** (`respOpSize`, `txnRespSize`), with the round
  trip.
- **The decoder's depth** (`respOpDecodeD d`, `txnRespDecodeD d`), as the request side's: the generated
  `PbModelDecode(b, depth)` fails at depth 0 and decodes each nested message at `depth - 1`; the leaves' own
  sub-messages (their headers and key-values) one level further down (`rangeRespDecodeD`, ...). The round trip
  holds for a content whose nesting (`respOpDepth`, this message included) is at most the depth.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-! ## The content -/

/-- **The member of `ResponseOp`'s oneof `response` that is set**, with its content (`α`: a transaction's). -/
inductive RespOpUN (α : Type) where
  | range (r : RangeRespC)
  | put (r : PutRespC)
  | delRange (r : DelRangeRespC)
  | txn (t : α)

/-- **A `ResponseOp`'s wire content** (`α`: a transaction's): its oneof's member, and its unknown fields. -/
structure RespOpN (α : Type) where
  resp : Option (RespOpUN α)
  uf : List w8

/-- **A `TxnResponse`'s wire content**: its header (if set), its flag, its operations, its unknown fields. -/
inductive TxnRespC where
  | mk (header : Option HdrC) (succeeded : Bool) (responses : List (RespOpN TxnRespC)) (uf : List w8)

/-- **A `ResponseOp`'s wire content.** -/
abbrev RespOpC := RespOpN TxnRespC

/-- **The member of a `ResponseOp`'s oneof.** -/
abbrev RespOpU := RespOpUN TxnRespC

def TxnRespC.header : TxnRespC → Option HdrC
  | .mk h _ _ _ => h
def TxnRespC.succeeded : TxnRespC → Bool
  | .mk _ s _ _ => s
def TxnRespC.responses : TxnRespC → List RespOpC
  | .mk _ _ rs _ => rs
def TxnRespC.uf : TxnRespC → List w8
  | .mk _ _ _ u => u

@[simp] theorem TxnRespC.header_mk (h s rs u) : (TxnRespC.mk h s rs u).header = h := rfl
@[simp] theorem TxnRespC.succeeded_mk (h s rs u) : (TxnRespC.mk h s rs u).succeeded = s := rfl
@[simp] theorem TxnRespC.responses_mk (h s rs u) : (TxnRespC.mk h s rs u).responses = rs := rfl
@[simp] theorem TxnRespC.uf_mk (h s rs u) : (TxnRespC.mk h s rs u).uf = u := rfl

theorem TxnRespC.eta (t : TxnRespC) : t = .mk t.header t.succeeded t.responses t.uf := by
  cases t; rfl

/-- The empty `ResponseOp` (`ResponseOp{}`). -/
def respOpEmpty : RespOpC := ⟨none, []⟩

/-- The empty `TxnResponse` (`TxnResponse{}`). -/
def txnRespEmpty : TxnRespC := .mk none false [] []

/-! ## The size -/

/-- The header's record size (`optLenSize`, as `RangeResponse`'s). -/
def hdrOptSize (h : Option HdrC) : Nat := optLenSize (h.map hdrSize)

/-- A proto3 `bool`'s record size (its record iff true). -/
def txnBoolSize (b : Bool) : Nat := if b then 2 else 0

theorem txnBoolSize_le (b : Bool) : txnBoolSize b ≤ 2 := by cases b <;> simp [txnBoolSize]

mutual
/-- **protobuf's size of a `ResponseOp`.** -/
def respOpSize : RespOpC → Nat
  | ⟨none, uf⟩ => uf.length
  | ⟨some (.range r), uf⟩ => msgLen (rangeRespSize r) + uf.length
  | ⟨some (.put r), uf⟩ => msgLen (putRespSize r) + uf.length
  | ⟨some (.delRange r), uf⟩ => msgLen (delRangeRespSize r) + uf.length
  | ⟨some (.txn t), uf⟩ => msgLen (txnRespSize t) + uf.length
/-- **protobuf's size of a `TxnResponse`.** -/
def txnRespSize : TxnRespC → Nat
  | .mk h s rs uf => hdrOptSize h + txnBoolSize s + respOpsSize rs + uf.length
/-- A repeated `ResponseOp` field's size. -/
def respOpsSize : List RespOpC → Nat
  | [] => 0
  | c :: cs => msgLen (respOpSize c) + respOpsSize cs
end

/-- The member's size (`ResponseOp.PbModelSize`'s `switch`). -/
def respOpUSize : Option RespOpU → Nat
  | none => 0
  | some (.range r) => msgLen (rangeRespSize r)
  | some (.put r) => msgLen (putRespSize r)
  | some (.delRange r) => msgLen (delRangeRespSize r)
  | some (.txn t) => msgLen (txnRespSize t)

theorem respOpSize_eq (c : RespOpC) : respOpSize c = respOpUSize c.resp + c.uf.length := by
  rcases c with ⟨_ | (r | r | r | t), uf⟩ <;> simp [respOpSize, respOpUSize]

theorem txnRespSize_eq (t : TxnRespC) :
    txnRespSize t = hdrOptSize t.header + txnBoolSize t.succeeded + respOpsSize t.responses +
      t.uf.length := by
  cases t <;> rfl

theorem respOpsSize_eq (cs : List RespOpC) : respOpsSize cs = (cs.map fun c => msgLen (respOpSize c)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [respOpsSize, ih]

theorem respOpsSize_append (a b : List RespOpC) : respOpsSize (a ++ b) = respOpsSize a + respOpsSize b := by
  simp [respOpsSize_eq]

theorem respOpsSize_mem_le {cs : List RespOpC} {c : RespOpC} (h : c ∈ cs) :
    msgLen (respOpSize c) ≤ respOpsSize cs := by
  induction cs with
  | nil => simp at h
  | cons d cs ih =>
    simp only [List.mem_cons] at h
    simp only [respOpsSize]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

/-! ## The nesting depth -/

mutual
/-- **The nesting of a `ResponseOp`**, itself included: the decoder's depth it needs. -/
def respOpDepth : RespOpC → Nat
  | ⟨none, _⟩ => 1
  | ⟨some (.range r), _⟩ => 1 + rangeRespDepth r
  | ⟨some (.put r), _⟩ => 1 + putRespDepth r
  | ⟨some (.delRange r), _⟩ => 1 + delRangeRespDepth r
  | ⟨some (.txn t), _⟩ => 1 + txnRespDepth t
/-- **The nesting of a `TxnResponse`**, itself included. -/
def txnRespDepth : TxnRespC → Nat
  | .mk h _ rs _ => 1 + max (if h.isSome then 1 else 0) (respOpsDepth rs)
def respOpsDepth : List RespOpC → Nat
  | [] => 0
  | c :: cs => max (respOpDepth c) (respOpsDepth cs)
end

theorem respOpsDepth_mem_le {cs : List RespOpC} {c : RespOpC} (h : c ∈ cs) : respOpDepth c ≤ respOpsDepth cs := by
  induction cs with
  | nil => simp at h
  | cons d cs ih =>
    simp only [List.mem_cons] at h
    simp only [respOpsDepth]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem respOpDepth_pos (c : RespOpC) : 1 ≤ respOpDepth c := by
  rcases c with ⟨_ | (r | r | r | t), uf⟩ <;> simp [respOpDepth]

/-! ## The encoding -/

mutual
/-- **The bytes protobuf-go writes for a `ResponseOp` holding `c`.** -/
def respOpEnc : RespOpC → List w8
  | ⟨none, uf⟩ => Wire.encode [] uf
  | ⟨some (.range r), uf⟩ => Wire.encode [(1, .len (rangeRespEnc r))] uf
  | ⟨some (.put r), uf⟩ => Wire.encode [(2, .len (putRespEnc r))] uf
  | ⟨some (.delRange r), uf⟩ => Wire.encode [(3, .len (delRangeRespEnc r))] uf
  | ⟨some (.txn t), uf⟩ => Wire.encode [(4, .len (txnRespEnc t))] uf
/-- **The bytes protobuf-go writes for a `TxnResponse` holding `t`.** -/
def txnRespEnc : TxnRespC → List w8
  | .mk h s rs uf =>
    Wire.encode (Wire.optF 1 (fun h => .len (hdrEnc h)) h ++ boolF 2 s ++ respOpsRecs 3 rs) uf
/-- A repeated `ResponseOp` field's records. -/
def respOpsRecs (num : Nat) : List RespOpC → List (Nat × Wire.FVal)
  | [] => []
  | c :: cs => (num, .len (respOpEnc c)) :: respOpsRecs num cs
end

/-- The oneof's records (`respOpEnc`'s). -/
def respOpURecs : Option RespOpU → List (Nat × Wire.FVal)
  | none => []
  | some (.range r) => [(1, .len (rangeRespEnc r))]
  | some (.put r) => [(2, .len (putRespEnc r))]
  | some (.delRange r) => [(3, .len (delRangeRespEnc r))]
  | some (.txn t) => [(4, .len (txnRespEnc t))]

/-- The records of a `TxnResponse` (`txnRespEnc`'s). -/
def txnRespRecs (t : TxnRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) t.header ++ boolF 2 t.succeeded ++ respOpsRecs 3 t.responses

theorem respOpEnc_eq (c : RespOpC) : respOpEnc c = Wire.encode (respOpURecs c.resp) c.uf := by
  rcases c with ⟨_ | (r | r | r | t), uf⟩ <;> simp [respOpEnc, respOpURecs]

theorem txnRespEnc_eq (t : TxnRespC) : txnRespEnc t = Wire.encode (txnRespRecs t) t.uf := by
  cases t; simp [txnRespEnc, txnRespRecs]

theorem respOpsRecs_eq (num : Nat) (cs : List RespOpC) :
    respOpsRecs num cs = cs.map fun c => (num, Wire.FVal.len (respOpEnc c)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [respOpsRecs, ih]

/-- An element's record, as the generated `PbModelAppend` writes it. -/
def respOpRec (num : Nat) (c : RespOpC) : List w8 := msgRec num (respOpSize c) (respOpEnc c)

/-- The header's record, as the generated `PbModelAppend` writes it (nothing if unset). -/
def hdrOptRec (h : Option HdrC) : List w8 :=
  match h with
  | none => []
  | some h => msgRec 1 (hdrSize h) (hdrEnc h)

theorem encFields_hdrOpt (h : Option HdrC) :
    Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) h) = hdrOptRec h := by
  cases h <;> simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrOptRec, msgRec,
    hdrEnc_length]

theorem hdrOptRec_length (h : Option HdrC) : (hdrOptRec h).length = hdrOptSize h := by
  cases h with
  | none => rfl
  | some h =>
    simp only [hdrOptRec, hdrOptSize, Option.map_some, optLenSize]
    rw [msgRec_length 1 _ _ (by decide) (hdrEnc_length h)]
    rfl

theorem encFields_boolF2 (s : Bool) :
    Wire.encFields (boolF 2 s) = (if s then Wire.tag 2 0 ++ varintEnc 1 else []) := by
  unfold boolF
  cases s <;> simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

theorem boolRec2_length (s : Bool) :
    (if s then Wire.tag 2 0 ++ varintEnc 1 else []).length = txnBoolSize s := by
  cases s <;> simp [txnBoolSize, Wire.tag_length_small 2 0 (by decide), varintEnc, varintSize] <;> decide

/-- **The encoding's length is the size** (by induction on the size). -/
theorem resp_enc_length_aux : ∀ N : Nat,
    (∀ c : RespOpC, respOpSize c < N → (respOpEnc c).length = respOpSize c) ∧
    (∀ t : TxnRespC, txnRespSize t < N → (txnRespEnc t).length = txnRespSize t) := by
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
    have hops : ∀ (num : Nat) (cs : List RespOpC), num * 8 + 2 < 128 → respOpsSize cs ≤ N →
        (Wire.encFields (respOpsRecs num cs)).length = respOpsSize cs := by
      intro num cs h
      induction cs with
      | nil => intro _; rfl
      | cons c cs ihl =>
        intro hs
        simp only [respOpsRecs, respOpsSize] at hs ⊢
        have h1 : respOpSize c < N := by have := msgLen_gt (respOpSize c); omega
        have e1 := ihc c h1
        simp only [Wire.encFields, List.length_append, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
          Wire.tag_length_small num 2 h, e1]
        rw [ihl (by omega)]
        simp [msgLen, varintSize]; omega
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases c with ⟨_ | (r | r | r | t), uf⟩
      · simp [respOpEnc, respOpSize, Wire.encode, Wire.encFields]
      · simp only [respOpEnc, respOpSize, Wire.encode_length]
        rw [hrec 1 _ (by decide), rangeRespEnc_length]
      · simp only [respOpEnc, respOpSize, Wire.encode_length]
        rw [hrec 2 _ (by decide), putRespEnc_length]
      · simp only [respOpEnc, respOpSize, Wire.encode_length]
        rw [hrec 3 _ (by decide), delRangeRespEnc_length]
      · simp only [respOpEnc, respOpSize, Wire.encode_length] at hc ⊢
        have ht : txnRespSize t < N := by have := msgLen_gt (txnRespSize t); omega
        rw [hrec 4 _ (by decide), iht t ht]
    · intro t ht
      rcases t with ⟨h, s, rs, uf⟩
      simp only [txnRespEnc, txnRespSize, Wire.encode_length, Wire.encFields_append, List.length_append] at ht ⊢
      rw [hops 3 rs (by decide) (by omega), encFields_hdrOpt, hdrOptRec_length, encFields_boolF2,
        boolRec2_length]

theorem respOpEnc_length (c : RespOpC) : (respOpEnc c).length = respOpSize c :=
  (resp_enc_length_aux (respOpSize c + 1)).1 c (by omega)

theorem txnRespEnc_length (t : TxnRespC) : (txnRespEnc t).length = txnRespSize t :=
  (resp_enc_length_aux (txnRespSize t + 1)).2 t (by omega)

/-- **`respOpEnc` as the generated `PbModelAppend` writes it**: the member's record, then the unknown fields. -/
def respOpUEnc : Option RespOpU → List w8
  | none => []
  | some (.range r) => msgRec 1 (rangeRespSize r) (rangeRespEnc r)
  | some (.put r) => msgRec 2 (putRespSize r) (putRespEnc r)
  | some (.delRange r) => msgRec 3 (delRangeRespSize r) (delRangeRespEnc r)
  | some (.txn t) => msgRec 4 (txnRespSize t) (txnRespEnc t)

theorem respOpEnc_unfold (c : RespOpC) : respOpEnc c = respOpUEnc c.resp ++ c.uf := by
  rcases c with ⟨_ | (r | r | r | t), uf⟩ <;>
    simp [respOpEnc, respOpUEnc, Wire.encode, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      msgRec, rangeRespEnc_length, putRespEnc_length, delRangeRespEnc_length, txnRespEnc_length]

theorem encFields_respOpsRecs (num : Nat) (cs : List RespOpC) :
    Wire.encFields (respOpsRecs num cs) = cs.flatMap (respOpRec num) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [respOpsRecs, Wire.encFields, ih, Wire.record, Wire.FVal.wt, Wire.FVal.payload, respOpRec, msgRec,
      respOpEnc_length]

/-- **`txnRespEnc` as the generated `PbModelAppend` writes it**: the header's record, the flag's, each
operation's, then the unknown fields. -/
theorem txnRespEnc_unfold (t : TxnRespC) :
    txnRespEnc t = hdrOptRec t.header ++ (if t.succeeded then Wire.tag 2 0 ++ varintEnc 1 else []) ++
      t.responses.flatMap (respOpRec 3) ++ t.uf := by
  rw [txnRespEnc_eq, txnRespRecs, Wire.encode, Wire.encFields_append, Wire.encFields_append,
    encFields_hdrOpt, encFields_boolF2, encFields_respOpsRecs]

theorem respOpRec_length (num : Nat) (h : num * 8 + 2 < 128) (c : RespOpC) :
    (respOpRec num c).length = msgLen (respOpSize c) :=
  msgRec_length num _ _ h (respOpEnc_length c)

/-! ## The decoding -/

/-- The current member's range content, or the empty one (the decoder decodes into the member it holds when
the record is of the same member, else into a new one). -/
def RespOpN.rangeOr {α : Type} (c : RespOpN α) : RangeRespC :=
  match c.resp with | some (.range r) => r | _ => rangeRespEmpty
def RespOpN.putOr {α : Type} (c : RespOpN α) : PutRespC :=
  match c.resp with | some (.put r) => r | _ => putRespEmpty
def RespOpN.delRangeOr {α : Type} (c : RespOpN α) : DelRangeRespC :=
  match c.resp with | some (.delRange r) => r | _ => delRangeRespEmpty
def RespOpN.txnOr (c : RespOpC) : TxnRespC :=
  match c.resp with | some (.txn t) => t | _ => txnRespEmpty

/-- **A known record merged into a `ResponseOp`** (`PbModelDecodeField`'s known case): the member's bytes
decoded, at depth `d` (`depth - 1`), into the member it holds if the same, else into an empty one, which
becomes the oneof's member; `txnDec` decodes a transaction's (at depth `d`). -/
def respOpApplyK (d : Nat) (txnDec : TxnRespC → List w8 → Option TxnRespC) (c : RespOpC) :
    Nat × Wire.FVal → Option RespOpC
  | (1, .len bs) => (rangeRespDecodeD d c.rangeOr bs).map fun r => { c with resp := some (.range r) }
  | (2, .len bs) => (putRespDecodeD d c.putOr bs).map fun r => { c with resp := some (.put r) }
  | (3, .len bs) => (delRangeRespDecodeD d c.delRangeOr bs).map fun r =>
      { c with resp := some (.delRange r) }
  | (4, .len bs) => (txnDec c.txnOr bs).map fun t => { c with resp := some (.txn t) }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def respOpFold (d : Nat) (txnDec : TxnRespC → List w8 → Option TxnRespC) (oc : Option RespOpC)
    (ks : List (Nat × Wire.FVal)) : Option RespOpC :=
  ks.foldl (fun oc p => oc.bind (respOpApplyK d txnDec · p)) oc

/-- **`bs` decoded into a `ResponseOp` holding `c`** (merging), its members at depth `d`. -/
def respOpDecodeW (d : Nat) (txnDec : TxnRespC → List w8 → Option TxnRespC) (c : RespOpC) (bs : List w8) :
    Option RespOpC :=
  (Wire.decode respOpSchema bs).bind fun p =>
    (respOpFold d txnDec (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

/-- A `TxnResponse` with its header, its flag, or an element appended. -/
def TxnRespC.setHeader (t : TxnRespC) (h : HdrC) : TxnRespC := .mk (some h) t.succeeded t.responses t.uf
def TxnRespC.setSucceeded (t : TxnRespC) (s : Bool) : TxnRespC := .mk t.header s t.responses t.uf
def TxnRespC.addResponse (t : TxnRespC) (x : RespOpC) : TxnRespC := .mk t.header t.succeeded (t.responses ++ [x]) t.uf
def TxnRespC.setUf (t : TxnRespC) (u : List w8) : TxnRespC := .mk t.header t.succeeded t.responses u

@[simp] theorem TxnRespC.setHeader_uf (t : TxnRespC) (x) : (t.setHeader x).uf = t.uf := rfl
@[simp] theorem TxnRespC.setSucceeded_uf (t : TxnRespC) (x) : (t.setSucceeded x).uf = t.uf := rfl
@[simp] theorem TxnRespC.addResponse_uf (t : TxnRespC) (x) : (t.addResponse x).uf = t.uf := rfl
@[simp] theorem TxnRespC.setUf_uf (t : TxnRespC) (u) : (t.setUf u).uf = u := rfl
@[simp] theorem TxnRespC.setUf_header (t : TxnRespC) (u) : (t.setUf u).header = t.header := rfl
@[simp] theorem TxnRespC.setUf_succeeded (t : TxnRespC) (u) : (t.setUf u).succeeded = t.succeeded := rfl
@[simp] theorem TxnRespC.setUf_responses (t : TxnRespC) (u) : (t.setUf u).responses = t.responses := rfl
@[simp] theorem TxnRespC.setHeader_setUf (t : TxnRespC) (x u) : (t.setHeader x).setUf u = (t.setUf u).setHeader x := rfl
@[simp] theorem TxnRespC.setSucceeded_setUf (t : TxnRespC) (x u) :
    (t.setSucceeded x).setUf u = (t.setUf u).setSucceeded x := rfl
@[simp] theorem TxnRespC.addResponse_setUf (t : TxnRespC) (x u) :
    (t.addResponse x).setUf u = (t.setUf u).addResponse x := rfl
@[simp] theorem TxnRespC.setUf_setUf (t : TxnRespC) (u v) : (t.setUf u).setUf v = t.setUf v := rfl
@[simp] theorem TxnRespC.setUf_self (t : TxnRespC) : t.setUf t.uf = t := by cases t; rfl

/-- **A known record merged into a `TxnResponse`**: the header's bytes decoded, at depth `d`, into the header
(empty if unset); the flag; a new element decoded, at depth `d`, from the record's bytes and appended (`opDec`
decodes a `ResponseOp`'s, at depth `d`). -/
def txnRespApplyK (d : Nat) (opDec : RespOpC → List w8 → Option RespOpC) (t : TxnRespC) :
    Nat × Wire.FVal → Option TxnRespC
  | (1, .len bs) => (atDepth d (hdrDecodeInto (t.header.getD hdrEmpty) bs)).map t.setHeader
  | (2, .varint n) => some (t.setSucceeded (decide (n ≠ 0)))
  | (3, .len bs) => (opDec respOpEmpty bs).map t.addResponse
  | _ => some t

def txnRespFold (d : Nat) (opDec : RespOpC → List w8 → Option RespOpC) (ot : Option TxnRespC)
    (ks : List (Nat × Wire.FVal)) : Option TxnRespC :=
  ks.foldl (fun ot p => ot.bind (txnRespApplyK d opDec · p)) ot

/-- **`bs` decoded into a `TxnResponse` holding `t`** (merging), its sub-messages at depth `d`. -/
def txnRespDecodeW (d : Nat) (opDec : RespOpC → List w8 → Option RespOpC) (t : TxnRespC) (bs : List w8) :
    Option TxnRespC :=
  (Wire.decode txnRespSchema bs).bind fun p =>
    (txnRespFold d opDec (some t) p.1).map fun t' => t'.setUf (t.uf ++ p.2)

mutual
/-- **`PbModelDecode(b, d)` of a `ResponseOp` holding `c`**: `none` at depth 0 or where it errs. -/
def respOpDecodeD : Nat → RespOpC → List w8 → Option RespOpC
  | 0, _, _ => none
  | d + 1, c, bs => respOpDecodeW d (txnRespDecodeD d) c bs
/-- **`PbModelDecode(b, d)` of a `TxnResponse` holding `t`.** -/
def txnRespDecodeD : Nat → TxnRespC → List w8 → Option TxnRespC
  | 0, _, _ => none
  | d + 1, t, bs => txnRespDecodeW d (respOpDecodeD d) t bs
end

/-- **`proto.Unmarshal` into a `ResponseOp`.** -/
def respOpDecodeC (bs : List w8) : Option RespOpC := respOpDecodeD pbRecursionLimit respOpEmpty bs

/-- **`proto.Unmarshal` into a `TxnResponse`.** -/
def txnRespDecodeC (bs : List w8) : Option TxnRespC := txnRespDecodeD pbRecursionLimit txnRespEmpty bs

/-- One record's value (`ResponseOp.PbModelDecodeField` at depth `d + 1`). -/
def respOpStep (d : Nat) (c : RespOpC) (num wt : Nat) (bs : List w8) : Option (RespOpC × List w8) :=
  if Wire.known respOpSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (respOpApplyK d (txnRespDecodeD d) c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

/-- One record's value (`TxnResponse.PbModelDecodeField` at depth `d + 1`). -/
def txnRespStep (d : Nat) (t : TxnRespC) (num wt : Nat) (bs : List w8) : Option (TxnRespC × List w8) :=
  if Wire.known txnRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (txnRespApplyK d (respOpDecodeD d) t (num, v)).map fun t' => (t', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      (t.setUf (t.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length)), r)

/-! ### The decoders' loops -/

theorem respOpFold_none (d txnDec) (ks : List (Nat × Wire.FVal)) : respOpFold d txnDec none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [respOpFold] using ih

theorem txnRespFold_none (d opDec) (ks : List (Nat × Wire.FVal)) : txnRespFold d opDec none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [txnRespFold] using ih

theorem respOpApplyK_uf {d txnDec} {c c' : RespOpC} {p : Nat × Wire.FVal} (h : respOpApplyK d txnDec c p = some c') :
    c'.uf = c.uf := by
  unfold respOpApplyK at h
  split at h <;> first | (cases h; rfl) | (simp at h; obtain ⟨a, -, rfl⟩ := h; rfl)

theorem txnRespApplyK_uf {d opDec} {t t' : TxnRespC} {p : Nat × Wire.FVal} (h : txnRespApplyK d opDec t p = some t') :
    t'.uf = t.uf := by
  unfold txnRespApplyK at h
  split at h <;> first | (cases h; rfl) | (simp at h; obtain ⟨a, -, rfl⟩ := h; rfl)

theorem respOpApplyK_setuf (d txnDec) (c : RespOpC) (u : List w8) (p : Nat × Wire.FVal) :
    respOpApplyK d txnDec { c with uf := u } p = (respOpApplyK d txnDec c p).map fun c' => { c' with uf := u } := by
  unfold respOpApplyK
  split <;> simp [RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr, Option.map_map,
    Function.comp_def]

theorem txnRespApplyK_setuf (d opDec) (t : TxnRespC) (u : List w8) (p : Nat × Wire.FVal) :
    txnRespApplyK d opDec (t.setUf u) p = (txnRespApplyK d opDec t p).map fun t' => t'.setUf u := by
  unfold txnRespApplyK
  split <;> simp [Option.map_map, Function.comp_def]

theorem respOpFold_setuf (d txnDec) (ks : List (Nat × Wire.FVal)) : ∀ (c : RespOpC) (u : List w8),
    respOpFold d txnDec (some { c with uf := u }) ks =
      (respOpFold d txnDec (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [respOpFold, List.foldl_cons, Option.bind_some]
    rw [respOpApplyK_setuf]
    cases h : respOpApplyK d txnDec c p with
    | none =>
      have h0 := respOpFold_none d txnDec ks
      simp only [respOpFold] at h0
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [respOpFold] at this
      exact this

theorem txnRespFold_setuf (d opDec) (ks : List (Nat × Wire.FVal)) : ∀ (t : TxnRespC) (u : List w8),
    txnRespFold d opDec (some (t.setUf u)) ks = (txnRespFold d opDec (some t) ks).map fun t' => t'.setUf u := by
  induction ks with
  | nil => intro t u; rfl
  | cons p ks ih =>
    intro t u
    simp only [txnRespFold, List.foldl_cons, Option.bind_some]
    rw [txnRespApplyK_setuf]
    cases h : txnRespApplyK d opDec t p with
    | none =>
      have h0 := txnRespFold_none d opDec ks
      simp only [txnRespFold] at h0
      simp [h0]
    | some t1 =>
      simp only [Option.map_some]
      have := ih t1 u
      simp only [txnRespFold] at this
      exact this

theorem respOpFold_uf (d txnDec) (ks : List (Nat × Wire.FVal)) : ∀ (c c' : RespOpC),
    respOpFold d txnDec (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [respOpFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [respOpFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : respOpApplyK d txnDec c p with
    | none =>
      rw [h1] at h
      have := respOpFold_none d txnDec ks
      simp only [respOpFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, respOpApplyK_uf h1]

theorem txnRespFold_uf (d opDec) (ks : List (Nat × Wire.FVal)) : ∀ (t t' : TxnRespC),
    txnRespFold d opDec (some t) ks = some t' → t'.uf = t.uf := by
  induction ks with
  | nil => intro t t' h; simp [txnRespFold] at h; subst h; rfl
  | cons p ks ih =>
    intro t t' h
    simp only [txnRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : txnRespApplyK d opDec t p with
    | none =>
      rw [h1] at h
      have := txnRespFold_none d opDec ks
      simp only [txnRespFold] at this
      rw [this] at h; cases h
    | some t1 =>
      rw [h1] at h
      rw [ih t1 t' h, txnRespApplyK_uf h1]

theorem respOpDecodeW_nil (d txnDec) (c : RespOpC) : respOpDecodeW d txnDec c [] = some c := by
  simp [respOpDecodeW, Wire.decode_nil, respOpFold]

theorem txnRespDecodeW_nil (d opDec) (t : TxnRespC) : txnRespDecodeW d opDec t [] = some t := by
  simp [txnRespDecodeW, Wire.decode_nil, txnRespFold]

/-- **The `ResponseOp` decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem respOpDecodeD_step (d : Nat) (c : RespOpC) (bs : List w8) (hne : bs ≠ []) :
    respOpDecodeD (d + 1) c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match respOpStep d c num wt r with
          | none => none
          | some (c', r') => respOpDecodeD (d + 1) c' r' := by
  simp only [respOpDecodeD]
  unfold respOpDecodeW
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold respOpStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : respOpApplyK d (txnRespDecodeD d) c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode respOpSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, respOpFold, List.foldl_cons, ha]
            have := respOpFold_none d (txnRespDecodeD d) p.1
            simp only [respOpFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode respOpSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, respOpFold, List.foldl_cons, ha]
            have hu := respOpApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (respOpApplyK d (txnRespDecodeD d) · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode respOpSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [respOpFold_setuf d (txnRespDecodeD d) p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : respOpFold d (txnRespDecodeD d) (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-- **The `TxnResponse` decoder's loop body**, on a non-empty input. -/
theorem txnRespDecodeD_step (d : Nat) (t : TxnRespC) (bs : List w8) (hne : bs ≠ []) :
    txnRespDecodeD (d + 1) t bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match txnRespStep d t num wt r with
          | none => none
          | some (t', r') => txnRespDecodeD (d + 1) t' r' := by
  simp only [txnRespDecodeD]
  unfold txnRespDecodeW
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some q0 =>
    obtain ⟨num, wt, r⟩ := q0
    simp only
    split
    · rfl
    unfold txnRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : txnRespApplyK d (respOpDecodeD d) t (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode txnRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, txnRespFold, List.foldl_cons, ha]
            have := txnRespFold_none d (respOpDecodeD d) p.1
            simp only [txnRespFold] at this
            simp [this]
        | some t1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode txnRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, txnRespFold, List.foldl_cons, ha]
            have hu := txnRespApplyK_uf ha
            cases hf : List.foldl (fun ot p => ot.bind (txnRespApplyK d (respOpDecodeD d) · p)) (some t1) p.1 with
            | none => rfl
            | some t2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode txnRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [txnRespFold_setuf d (respOpDecodeD d) p.1 t (t.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : txnRespFold d (respOpDecodeD d) (some t) p.1 with
          | none => rfl
          | some t2 =>
            simp only [Option.map_some, TxnRespC.setUf_setUf, TxnRespC.setUf_uf, List.append_assoc]

theorem respOpDecodeD_nil (d : Nat) (c : RespOpC) : respOpDecodeD (d + 1) c [] = some c := by
  simp only [respOpDecodeD]; exact respOpDecodeW_nil _ _ c

theorem txnRespDecodeD_nil (d : Nat) (t : TxnRespC) : txnRespDecodeD (d + 1) t [] = some t := by
  simp only [txnRespDecodeD]; exact txnRespDecodeW_nil _ _ t

/-! ## The levels and their unknown fields -/

/-- The header's level, if set. -/
def hdrOptLevels (h : Option HdrC) : List (FieldSchema × List w8) :=
  match h with | none => [] | some h => [(respHeaderSchema, h.uf)]

mutual
/-- **Each level of a `ResponseOp`, its schema and unknown fields**: its own, its member's levels. -/
def respOpLevels : RespOpC → List (FieldSchema × List w8)
  | ⟨none, uf⟩ => [(respOpSchema, uf)]
  | ⟨some (.range r), uf⟩ => (respOpSchema, uf) :: rangeRespLevels r
  | ⟨some (.put r), uf⟩ => (respOpSchema, uf) :: putRespLevels r
  | ⟨some (.delRange r), uf⟩ => (respOpSchema, uf) :: delRangeRespLevels r
  | ⟨some (.txn t), uf⟩ => (respOpSchema, uf) :: txnRespLevels t
/-- **Each level of a `TxnResponse`**: its own, its header's, each operation's levels. -/
def txnRespLevels : TxnRespC → List (FieldSchema × List w8)
  | .mk h _ rs uf => (txnRespSchema, uf) :: hdrOptLevels h ++ respOpsLevels rs
def respOpsLevels : List RespOpC → List (FieldSchema × List w8)
  | [] => []
  | c :: cs => respOpLevels c ++ respOpsLevels cs
end

/-- **The unknown fields of every level of a `ResponseOp` are as the decoder leaves them.** -/
def respOpUfOk (c : RespOpC) : Prop := ∀ p ∈ respOpLevels c, ufWire p.1 p.2

/-- **The unknown fields of every level of a `TxnResponse` are as the decoder leaves them.** -/
def txnRespUfOk (t : TxnRespC) : Prop := ∀ p ∈ txnRespLevels t, ufWire p.1 p.2

theorem respOpsLevels_mem {cs : List RespOpC} {p : FieldSchema × List w8} :
    p ∈ respOpsLevels cs ↔ ∃ c ∈ cs, p ∈ respOpLevels c := by
  induction cs with
  | nil => simp [respOpsLevels]
  | cons c cs ih => simp [respOpsLevels, ih]

/-- The member's levels. -/
def respOpULevels : Option RespOpU → List (FieldSchema × List w8)
  | none => []
  | some (.range r) => rangeRespLevels r
  | some (.put r) => putRespLevels r
  | some (.delRange r) => delRangeRespLevels r
  | some (.txn t) => txnRespLevels t

theorem respOpLevels_eq (c : RespOpC) : respOpLevels c = (respOpSchema, c.uf) :: respOpULevels c.resp := by
  rcases c with ⟨_ | (r | r | r | t), uf⟩ <;> rfl

theorem txnRespLevels_eq (t : TxnRespC) : txnRespLevels t = (txnRespSchema, t.uf) ::
    (hdrOptLevels t.header ++ respOpsLevels t.responses) := by
  cases t; simp [txnRespLevels]

/-- A member's levels valid. -/
def respOpUUfOk (o : Option RespOpU) : Prop := ∀ p ∈ respOpULevels o, ufWire p.1 p.2

theorem respOpUfOk_iff (c : RespOpC) : respOpUfOk c ↔ ufWire respOpSchema c.uf ∧ respOpUUfOk c.resp := by
  simp [respOpUfOk, respOpUUfOk, respOpLevels_eq]

theorem hdrOptLevels_mem {h : Option HdrC} {p : FieldSchema × List w8} :
    p ∈ hdrOptLevels h ↔ ∃ x, h = some x ∧ p = (respHeaderSchema, x.uf) := by
  cases h <;> simp [hdrOptLevels, eq_comm]

theorem txnRespUfOk_iff (t : TxnRespC) : txnRespUfOk t ↔ ufWire txnRespSchema t.uf ∧
    (∀ h, t.header = some h → ufWire respHeaderSchema h.uf) ∧ (∀ c ∈ t.responses, respOpUfOk c) := by
  simp only [txnRespUfOk, txnRespLevels_eq, List.mem_cons, List.mem_append, hdrOptLevels_mem, respOpsLevels_mem,
    respOpUfOk]
  constructor
  · intro h
    refine ⟨h _ (Or.inl rfl), ?_, ?_⟩
    · intro x hx; exact h _ (Or.inr (Or.inl ⟨x, hx, rfl⟩))
    · intro c hc p hp; exact h _ (Or.inr (Or.inr ⟨c, hc, hp⟩))
  · rintro ⟨h0, h1, h2⟩ p hp
    rcases hp with rfl | (⟨x, hx, rfl⟩ | ⟨c, hc, hp⟩)
    · exact h0
    · exact h1 x hx
    · exact h2 c hc p hp

theorem respOpUUfOk_txn (t : TxnRespC) : respOpUUfOk (some (.txn t)) ↔ txnRespUfOk t := Iff.rfl

theorem respOpUUfOk_range (r : RangeRespC) : respOpUUfOk (some (.range r)) ↔ rangeRespUfValid r := by
  rcases r with ⟨_ | h, ks, mo, x, u⟩ <;> simp [respOpUUfOk, respOpULevels, rangeRespLevels, rangeRespUfValid]
theorem respOpUUfOk_put (r : PutRespC) : respOpUUfOk (some (.put r)) ↔ putRespUfValid r := by
  rcases r with ⟨_ | h, _ | k, u⟩ <;> simp [respOpUUfOk, respOpULevels, putRespLevels, putRespUfValid]
theorem respOpUUfOk_delRange (r : DelRangeRespC) : respOpUUfOk (some (.delRange r)) ↔ delRangeRespUfValid r := by
  rcases r with ⟨_ | h, x, ks, u⟩ <;> simp [respOpUUfOk, respOpULevels, delRangeRespLevels, delRangeRespUfValid]

/-! ## The round trip -/

theorem respOp_recOk (num : Nat) (bs : List w8) (h1 : 1 ≤ num ∧ num ≤ 4) (h : bs.length < 2 ^ 64) :
    Wire.RecOk respOpSchema (num, .len bs) := by
  refine ⟨h1.1, by simp; omega, ?_, h⟩
  have : num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [Wire.known, respOpSchema, Wire.FVal.wt]

theorem txnResp_recOk (num : Nat) (bs : List w8) (h1 : num = 1 ∨ num = 3) (h : bs.length < 2 ^ 64) :
    Wire.RecOk txnRespSchema (num, .len bs) := by
  refine ⟨by omega, by simp; omega, ?_, h⟩
  rcases h1 with rfl | rfl <;> simp [Wire.known, txnRespSchema, Wire.FVal.wt]

theorem txnRespFold_append (d opDec) (ot : Option TxnRespC) (a b : List (Nat × Wire.FVal)) :
    txnRespFold d opDec ot (a ++ b) = txnRespFold d opDec (txnRespFold d opDec ot a) b := by
  simp [txnRespFold, List.foldl_append]

theorem txnRespFold_ops (d opDec) (cs : List RespOpC)
    (hk : ∀ c ∈ cs, opDec respOpEmpty (respOpEnc c) = some c) :
    ∀ t : TxnRespC, txnRespFold d opDec (some t) (respOpsRecs 3 cs) =
      some (.mk t.header t.succeeded (t.responses ++ cs) t.uf) := by
  induction cs with
  | nil => intro t; simp [txnRespFold, respOpsRecs]; exact TxnRespC.eta t
  | cons c cs ih =>
    intro t
    have h1 := hk c (List.mem_cons_self ..)
    have := ih (fun c' hc' => hk c' (List.mem_cons_of_mem _ hc')) (t.addResponse c)
    simp only [txnRespFold, respOpsRecs, List.foldl_cons, Option.bind_some, txnRespApplyK, h1,
      Option.map_some] at this ⊢
    rw [this]
    simp [TxnRespC.addResponse]

/-- **The round trip, at every nesting the decoder's depth allows** (by induction on the size). -/
theorem resp_decode_enc_aux : ∀ N : Nat,
    (∀ c : RespOpC, respOpSize c < N → respOpUfOk c → respOpSize c < 2 ^ 63 → ∀ d, respOpDepth c ≤ d →
      respOpDecodeD d respOpEmpty (respOpEnc c) = some c) ∧
    (∀ t : TxnRespC, txnRespSize t < N → txnRespUfOk t → txnRespSize t < 2 ^ 63 → ∀ d, txnRespDepth t ≤ d →
      txnRespDecodeD d txnRespEmpty (txnRespEnc t) = some t) := by
  intro N
  induction N with
  | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨ihc, iht⟩ := ih
    refine ⟨?_, ?_⟩
    · intro c hc hu hs d hd
      have hu' := (respOpUfOk_iff c).1 hu
      obtain ⟨o, uf⟩ := c
      obtain ⟨hu0, hu1⟩ := hu'
      simp only at hu0 hu1
      rcases o with _ | (r | r | r | t)
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp [respOpDepth] at hd; omega⟩
        have hdec : Wire.decode respOpSchema (respOpEnc ⟨none, uf⟩) = some ([], uf) :=
          Wire.decode_encode (ks := []) (fun p hp => by simp at hp) hu0
        simp only [respOpDecodeD, respOpDecodeW, hdec, Option.bind_some]
        simp [respOpFold, respOpEmpty]
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp [respOpDepth] at hd; omega⟩
        have hd' : rangeRespDepth r ≤ d' := by simp [respOpDepth] at hd; omega
        have hr : rangeRespSize r < 2 ^ 63 := by
          have := msgLen_gt (rangeRespSize r); simp only [respOpSize] at hs; omega
        have hl : (rangeRespEnc r).length < 2 ^ 64 := by rw [rangeRespEnc_length]; omega
        have hdec : Wire.decode respOpSchema (respOpEnc ⟨some (.range r), uf⟩) =
            some ([(1, .len (rangeRespEnc r))], uf) :=
          Wire.decode_encode (ks := [(1, .len (rangeRespEnc r))]) (fun p hp => by
            simp only [List.mem_singleton] at hp; subst hp; exact respOp_recOk 1 _ (by omega) hl) hu0
        simp only [respOpDecodeD, respOpDecodeW, hdec, Option.bind_some]
        have e := rangeRespDecodeD_enc d' r ((respOpUUfOk_range r).1 hu1) hr hd'
        simp [respOpFold, respOpApplyK, RespOpN.rangeOr, respOpEmpty, e]
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp [respOpDepth] at hd; omega⟩
        have hd' : putRespDepth r ≤ d' := by simp [respOpDepth] at hd; omega
        have hr : putRespSize r < 2 ^ 63 := by
          have := msgLen_gt (putRespSize r); simp only [respOpSize] at hs; omega
        have hl : (putRespEnc r).length < 2 ^ 64 := by rw [putRespEnc_length]; omega
        have hdec : Wire.decode respOpSchema (respOpEnc ⟨some (.put r), uf⟩) =
            some ([(2, .len (putRespEnc r))], uf) :=
          Wire.decode_encode (ks := [(2, .len (putRespEnc r))]) (fun p hp => by
            simp only [List.mem_singleton] at hp; subst hp; exact respOp_recOk 2 _ (by omega) hl) hu0
        simp only [respOpDecodeD, respOpDecodeW, hdec, Option.bind_some]
        have e := putRespDecodeD_enc d' r ((respOpUUfOk_put r).1 hu1) hr hd'
        simp [respOpFold, respOpApplyK, RespOpN.putOr, respOpEmpty, e]
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp [respOpDepth] at hd; omega⟩
        have hd' : delRangeRespDepth r ≤ d' := by simp [respOpDepth] at hd; omega
        have hr : delRangeRespSize r < 2 ^ 63 := by
          have := msgLen_gt (delRangeRespSize r); simp only [respOpSize] at hs; omega
        have hl : (delRangeRespEnc r).length < 2 ^ 64 := by rw [delRangeRespEnc_length]; omega
        have hdec : Wire.decode respOpSchema (respOpEnc ⟨some (.delRange r), uf⟩) =
            some ([(3, .len (delRangeRespEnc r))], uf) :=
          Wire.decode_encode (ks := [(3, .len (delRangeRespEnc r))]) (fun p hp => by
            simp only [List.mem_singleton] at hp; subst hp; exact respOp_recOk 3 _ (by omega) hl) hu0
        simp only [respOpDecodeD, respOpDecodeW, hdec, Option.bind_some]
        have e := delRangeRespDecodeD_enc d' r ((respOpUUfOk_delRange r).1 hu1) hr hd'
        simp [respOpFold, respOpApplyK, RespOpN.delRangeOr, respOpEmpty, e]
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp [respOpDepth] at hd; omega⟩
        have hdt : txnRespDepth t ≤ d' := by simp [respOpDepth] at hd; omega
        have hlt : txnRespSize t < N := by
          have := msgLen_gt (txnRespSize t); simp only [respOpSize] at hc; omega
        have hr : txnRespSize t < 2 ^ 63 := by
          have := msgLen_gt (txnRespSize t); simp only [respOpSize] at hs; omega
        have hl : (txnRespEnc t).length < 2 ^ 64 := by rw [txnRespEnc_length]; omega
        have hdec : Wire.decode respOpSchema (respOpEnc ⟨some (.txn t), uf⟩) =
            some ([(4, .len (txnRespEnc t))], uf) :=
          Wire.decode_encode (ks := [(4, .len (txnRespEnc t))]) (fun p hp => by
            simp only [List.mem_singleton] at hp; subst hp; exact respOp_recOk 4 _ (by omega) hl) hu0
        simp only [respOpDecodeD, respOpDecodeW, hdec, Option.bind_some]
        have e := iht t hlt ((respOpUUfOk_txn t).1 hu1) hr d' hdt
        simp [respOpFold, respOpApplyK, RespOpN.txnOr, respOpEmpty, e]
    · intro t ht hu hs d hd
      obtain ⟨hu0, hu1, hu2⟩ := (txnRespUfOk_iff t).1 hu
      rcases t with ⟨h, s, rs, uf⟩
      simp only [TxnRespC.header_mk, TxnRespC.responses_mk, TxnRespC.uf_mk] at hu0 hu1 hu2
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp [txnRespDepth] at hd; omega⟩
      simp only [txnRespDepth] at hd
      simp only [txnRespSize] at ht hs
      have hops : ∀ c ∈ rs, respOpDecodeD d' respOpEmpty (respOpEnc c) = some c := by
        intro c hc
        have h1 := respOpsSize_mem_le hc
        have h2 := msgLen_gt (respOpSize c)
        have h3 := respOpsDepth_mem_le hc
        exact ihc c (by omega) (hu2 c hc) (by omega) d' (by omega)
      -- the records
      have hrecs : ∀ p ∈ txnRespRecs (.mk h s rs uf), Wire.RecOk txnRespSchema p := by
        intro p hp
        simp only [txnRespRecs, TxnRespC.header_mk, TxnRespC.succeeded_mk, TxnRespC.responses_mk,
          List.mem_append, respOpsRecs_eq, List.mem_map] at hp
        rcases hp with (hp | hp) | ⟨c, hc, rfl⟩
        · cases h with
          | none => simp [Wire.optF] at hp
          | some h =>
            simp only [Wire.optF, List.mem_singleton] at hp
            subst hp
            refine txnResp_recOk 1 _ (Or.inl rfl) ?_
            rw [hdrEnc_length]
            simp only [hdrOptSize, Option.map_some, optLenSize] at ht hs
            omega
        · unfold boolF at hp
          split at hp
          · simp only [List.mem_singleton] at hp
            subst hp
            exact ⟨by simp, by simp, by simp [Wire.known, txnRespSchema, Wire.FVal.wt],
              by simp [Wire.FVal.Fits]⟩
          · simp at hp
        · have := respOpsSize_mem_le hc; have := msgLen_gt (respOpSize c)
          exact txnResp_recOk 3 _ (Or.inr rfl) (by rw [respOpEnc_length]; omega)
      have hdec : Wire.decode txnRespSchema (txnRespEnc (.mk h s rs uf)) =
          some (txnRespRecs (.mk h s rs uf), uf) := by
        rw [txnRespEnc_eq]; exact Wire.decode_encode hrecs hu0
      simp only [txnRespDecodeD, txnRespDecodeW, hdec, Option.bind_some]
      simp only [txnRespRecs, TxnRespC.header_mk, TxnRespC.succeeded_mk, TxnRespC.responses_mk,
        txnRespFold_append]
      have e1 : txnRespFold d' (respOpDecodeD d') (some txnRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
          some (.mk h false [] []) := by
        cases h with
        | none => rfl
        | some h =>
          have hd' : d' ≠ 0 := by simp at hd; omega
          have := hdrDecodeInto_enc h (hu1 h rfl)
          simp [txnRespFold, txnRespApplyK, atDepth, hd', txnRespEmpty, this, Wire.optF, TxnRespC.setHeader]
      have e2 : txnRespFold d' (respOpDecodeD d') (some (.mk h false [] [])) (boolF 2 s) =
          some (.mk h s [] []) := by
        unfold boolF
        cases s <;> simp [txnRespFold, txnRespApplyK, TxnRespC.setSucceeded]
      rw [e1, e2, txnRespFold_ops d' _ rs hops]
      simp [TxnRespC.setUf, txnRespEmpty]

/-- **`proto.Unmarshal` decodes a `ResponseOp`'s encoding back to it**, its nesting within the limit. -/
theorem respOpDecodeC_enc (c : RespOpC) (hu : respOpUfOk c) (hs : respOpSize c < 2 ^ 63)
    (hd : respOpDepth c ≤ pbRecursionLimit) : respOpDecodeC (respOpEnc c) = some c :=
  (resp_decode_enc_aux (respOpSize c + 1)).1 c (by omega) hu hs _ hd

/-- **`proto.Unmarshal` decodes a `TxnResponse`'s encoding back to it**, its nesting within the limit. -/
theorem txnRespDecodeC_enc (t : TxnRespC) (hu : txnRespUfOk t) (hs : txnRespSize t < 2 ^ 63)
    (hd : txnRespDepth t ≤ pbRecursionLimit) : txnRespDecodeC (txnRespEnc t) = some t :=
  (resp_decode_enc_aux (txnRespSize t + 1)).2 t (by omega) hu hs _ hd

/-! ## One record (`PbModelDecodeField`) -/

theorem known_respOp (num wt : Nat) :
    Wire.known respOpSchema num wt = true ↔ (num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 2 := by
  simp only [Wire.known, respOpSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem known_txnResp (num wt : Nat) :
    Wire.known txnRespSchema num wt = true ↔ ((num = 1 ∨ num = 3) ∧ wt = 2) ∨ (num = 2 ∧ wt = 0) := by
  simp only [Wire.known, txnRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem respOpStep_len (d : Nat) (c : RespOpC) (num : Nat) (hn : num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4)
    (bs : List w8) :
    respOpStep d c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (respOpApplyK d (txnRespDecodeD d) c (num, .len body)).map fun c' => (c', r) := by
  unfold respOpStep
  have : Wire.known respOpSchema num 2 = true := (known_respOp num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem respOpStep_unknown (d : Nat) (c : RespOpC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 2)) :
    respOpStep d c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold respOpStep
  have : Wire.known respOpSchema num wt = false := by
    cases hk : Wire.known respOpSchema num wt
    · rfl
    · exact absurd ((known_respOp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

theorem txnRespStep_len (d : Nat) (t : TxnRespC) (num : Nat) (hn : num = 1 ∨ num = 3) (bs : List w8) :
    txnRespStep d t num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (txnRespApplyK d (respOpDecodeD d) t (num, .len body)).map fun t' => (t', r) := by
  unfold txnRespStep
  have : Wire.known txnRespSchema num 2 = true := (known_txnResp num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem txnRespStep_var (d : Nat) (t : TxnRespC) (bs : List w8) :
    txnRespStep d t 2 0 bs =
      (Wire.readVarint bs).bind fun p => (txnRespApplyK d (respOpDecodeD d) t (2, .varint p.1)).map fun t' => (t', p.2) := by
  unfold txnRespStep
  have : Wire.known txnRespSchema 2 0 = true := (known_txnResp 2 0).2 (Or.inr ⟨rfl, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem txnRespStep_unknown (d : Nat) (t : TxnRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ (((num = 1 ∨ num = 3) ∧ wt = 2) ∨ (num = 2 ∧ wt = 0))) :
    txnRespStep d t num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        (t.setUf (t.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length)), r) := by
  unfold txnRespStep
  have : Wire.known txnRespSchema num wt = false := by
    cases hk : Wire.known txnRespSchema num wt
    · rfl
    · exact absurd ((known_txnResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

theorem respOpStep_drop {d : Nat} {c c' : RespOpC} {num wt : Nat} {bs r : List w8}
    (h : respOpStep d c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold respOpStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : respOpApplyK d (txnRespDecodeD d) c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem txnRespStep_drop {d : Nat} {t t' : TxnRespC} {num wt : Nat} {bs r : List w8}
    (h : txnRespStep d t num wt bs = some (t', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold txnRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : txnRespApplyK d (respOpDecodeD d) t (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

/-! ## The decoded content's size -/

theorem rangeRespSize_empty : rangeRespSize rangeRespEmpty = 0 := by decide
theorem putRespSize_empty : putRespSize putRespEmpty = 0 := by decide
theorem delRangeRespSize_empty : delRangeRespSize delRangeRespEmpty = 0 := by decide
theorem txnRespSize_empty : txnRespSize txnRespEmpty = 0 := rfl
theorem respOpSize_empty : respOpSize respOpEmpty = 0 := rfl

theorem respOp_rangeOr_le (c : RespOpC) : msgLen (rangeRespSize c.rangeOr) ≤ respOpUSize c.resp + 2 := by
  rcases c with ⟨_ | (r | r | r | t), uf⟩ <;>
    simp [RespOpN.rangeOr, respOpUSize, rangeRespSize_empty, msgLen_zero]
theorem respOp_putOr_le (c : RespOpC) : msgLen (putRespSize c.putOr) ≤ respOpUSize c.resp + 2 := by
  rcases c with ⟨_ | (r | r | r | t), uf⟩ <;>
    simp [RespOpN.putOr, respOpUSize, putRespSize_empty, msgLen_zero]
theorem respOp_delRangeOr_le (c : RespOpC) : msgLen (delRangeRespSize c.delRangeOr) ≤ respOpUSize c.resp + 2 := by
  rcases c with ⟨_ | (r | r | r | t), uf⟩ <;>
    simp [RespOpN.delRangeOr, respOpUSize, delRangeRespSize_empty, msgLen_zero]
theorem respOp_txnOr_le (c : RespOpC) : msgLen (txnRespSize c.txnOr) ≤ respOpUSize c.resp + 2 := by
  rcases c with ⟨_ | (r | r | r | t), uf⟩ <;>
    simp [RespOpN.txnOr, respOpUSize, txnRespSize_empty, msgLen_zero]

/-- One record's growth of a `ResponseOp`, its nested transactions' decoder bounded likewise. -/
theorem respOpStep_size (d : Nat)
    (ih : ∀ (bs : List w8) (t t' : TxnRespC), txnRespDecodeD d t bs = some t' →
      txnRespSize t' ≤ txnRespSize t + 2 * bs.length)
    {c c1 : RespOpC} {num wt : Nat} {r r1 : List w8} (h : respOpStep d c num wt r = some (c1, r1)) :
    respOpSize c1 + 2 * r1.length ≤ respOpSize c + 2 * (varintSize (num * 8 + wt) + r.length) := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    rw [respOpStep_len d c num hn] at h
    cases hl : Wire.readLen r with
    | none => simp [hl] at h
    | some p =>
      obtain ⟨body, r'⟩ := p
      simp only [hl] at h
      obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
      obtain ⟨hs, -⟩ := readVarint_size hv
      have hbl : (r0.take m).length = m := by simp; omega
      have hvm := varintSize_pos1 m
      rw [respOpSize_eq c]
      rcases hn with rfl | rfl | rfl | rfl
      · simp only [respOpApplyK] at h
        cases hd : rangeRespDecodeD d c.rangeOr (r0.take m) with
        | none => simp [hd] at h
        | some x =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := rangeRespDecodeInto_size _ _ _ _ (Nat.le_refl _) (rangeRespDecodeD_some hd)
          rw [hbl] at h1
          have h2 := msgLen_grow (rangeRespSize c.rangeOr) (rangeRespSize x) m (by omega)
          have h3 := respOp_rangeOr_le c
          simp only [respOpSize, List.length_drop]
          omega
      · simp only [respOpApplyK] at h
        cases hd : putRespDecodeD d c.putOr (r0.take m) with
        | none => simp [hd] at h
        | some x =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := putRespDecodeInto_size _ _ _ _ (Nat.le_refl _) (putRespDecodeD_some hd)
          rw [hbl] at h1
          have h2 := msgLen_grow (putRespSize c.putOr) (putRespSize x) m (by omega)
          have h3 := respOp_putOr_le c
          simp only [respOpSize, List.length_drop]
          omega
      · simp only [respOpApplyK] at h
        cases hd : delRangeRespDecodeD d c.delRangeOr (r0.take m) with
        | none => simp [hd] at h
        | some x =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := delRangeRespDecodeInto_size _ _ _ _ (Nat.le_refl _) (delRangeRespDecodeD_some hd)
          rw [hbl] at h1
          have h2 := msgLen_grow (delRangeRespSize c.delRangeOr) (delRangeRespSize x) m (by omega)
          have h3 := respOp_delRangeOr_le c
          simp only [respOpSize, List.length_drop]
          omega
      · simp only [respOpApplyK] at h
        cases hd : txnRespDecodeD d c.txnOr (r0.take m) with
        | none => simp [hd] at h
        | some x =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := ih _ _ _ hd
          rw [hbl] at h1
          have h2 := msgLen_grow _ _ m h1
          have h3 := respOp_txnOr_le c
          simp only [respOpSize, List.length_drop]
          omega
  · rw [respOpStep_unknown _ _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      rw [respOpSize_eq, respOpSize_eq]
      simp only [List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- One record's growth of a `TxnResponse`, its elements' decoder bounded likewise. -/
theorem txnRespStep_size (d : Nat)
    (ih : ∀ (bs : List w8) (c c' : RespOpC), respOpDecodeD d c bs = some c' →
      respOpSize c' ≤ respOpSize c + 2 * bs.length)
    {t t1 : TxnRespC} {num wt : Nat} {r r1 : List w8} (h : txnRespStep d t num wt r = some (t1, r1)) :
    txnRespSize t1 + 2 * r1.length ≤ txnRespSize t + 2 * (varintSize (num * 8 + wt) + r.length) := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : ((num = 1 ∨ num = 3) ∧ wt = 2) ∨ (num = 2 ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨rfl, rfl⟩
    · rw [txnRespStep_len d t num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        have hvm := varintSize_pos1 m
        rcases hn with rfl | rfl
        · simp only [txnRespApplyK, atDepth] at h
          split at h
          · simp at h
          cases hd : hdrDecodeInto (t.header.getD hdrEmpty) (r0.take m) with
          | none => simp [hd] at h
          | some x =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := hdrDecodeInto_size' hd
            rw [hbl] at h1
            have hE : hdrSize hdrEmpty = 0 := by simp [hdrSize, hdrEmpty, varSize]
            have h1' : hdrSize x ≤ (t.header.map hdrSize).getD 0 + m := by
              cases hh : t.header with
              | none =>
                rw [hh] at h1; simp only [Option.getD_none, hE] at h1
                simp only [Option.map_none, Option.getD_none]; omega
              | some h0 =>
                rw [hh] at h1; simp only [Option.getD_some] at h1
                simp only [Option.map_some, Option.getD_some]; omega
            have h2 := optLenSize_le _ _ m h1'
            rw [txnRespSize_eq, txnRespSize_eq]
            simp only [TxnRespC.setHeader, TxnRespC.header_mk, TxnRespC.succeeded_mk, TxnRespC.responses_mk,
              TxnRespC.uf_mk, hdrOptSize, Option.map_some, List.length_drop] at h2 ⊢
            omega
        · simp only [txnRespApplyK] at h
          cases hd : respOpDecodeD d respOpEmpty (r0.take m) with
          | none => simp [hd] at h
          | some x =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ih _ _ _ hd
            rw [hbl, respOpSize_empty] at h1
            have h2 := msgLen_grow 0 _ m (by omega)
            rw [txnRespSize_eq, txnRespSize_eq]
            simp only [TxnRespC.addResponse, TxnRespC.header_mk, TxnRespC.succeeded_mk, TxnRespC.responses_mk,
              TxnRespC.uf_mk, respOpsSize_append, respOpsSize, List.length_drop, msgLen_zero] at h2 ⊢
            omega
    · rw [txnRespStep_var d t r] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨n, r'⟩ := p
        simp only [hv, Option.bind_some, txnRespApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := Wire.readVarint_suffix hv
        rw [txnRespSize_eq, txnRespSize_eq]
        simp only [TxnRespC.setSucceeded, TxnRespC.header_mk, TxnRespC.succeeded_mk, TxnRespC.responses_mk,
          TxnRespC.uf_mk]
        have := txnBoolSize_le (decide (n ≠ 0)); have := txnBoolSize_le t.succeeded
        omega
  · rw [txnRespStep_unknown _ _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      rw [txnRespSize_eq, txnRespSize_eq]
      simp only [TxnRespC.setUf_header, TxnRespC.setUf_succeeded, TxnRespC.setUf_responses, TxnRespC.setUf_uf,
        List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem resp_decode_size_aux : ∀ d : Nat,
    (∀ (bs : List w8) (c c' : RespOpC), respOpDecodeD d c bs = some c' →
      respOpSize c' ≤ respOpSize c + 2 * bs.length) ∧
    (∀ (bs : List w8) (t t' : TxnRespC), txnRespDecodeD d t bs = some t' →
      txnRespSize t' ≤ txnRespSize t + 2 * bs.length) := by
  intro d
  induction d with
  | zero => exact ⟨fun _ _ _ h => by simp [respOpDecodeD] at h, fun _ _ _ h => by simp [txnRespDecodeD] at h⟩
  | succ d ih =>
    obtain ⟨ihc, iht⟩ := ih
    refine ⟨fun bs c c' h => ?_, fun bs t t' h => ?_⟩
    · have key : ∀ (n : Nat) (bs : List w8) (c c' : RespOpC), bs.length ≤ n → respOpDecodeD (d + 1) c bs = some c' →
          respOpSize c' ≤ respOpSize c + 2 * bs.length := by
        intro n
        induction n with
        | zero =>
          intro bs c c' hn h
          have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst this
          rw [respOpDecodeD_nil] at h
          cases h; simp
        | succ n ihn =>
          intro bs c c' hn h
          by_cases hne : bs = []
          · subst hne
            rw [respOpDecodeD_nil] at h
            cases h; simp
          rw [respOpDecodeD_step d c bs hne] at h
          cases ht : Wire.readTag (2 ^ 29) bs with
          | none => simp [ht] at h
          | some q =>
            obtain ⟨num, wt, r⟩ := q
            simp only [ht] at h
            split at h
            · cases h
            cases hst : respOpStep d c num wt r with
            | none => simp [hst] at h
            | some p =>
              obtain ⟨c1, r1⟩ := p
              simp only [hst] at h
              obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
              have htg := varintSize_val_le tg
              rw [htval] at htg
              have h1 : 1 ≤ tg.length := htv.1
              have hs1 := respOpStep_size d iht hst
              have hsuf := (respOpStep_drop hst).2
              have := ihn r1 c1 c' (by simp only [List.length_append] at hn; omega) h
              simp only [List.length_append]
              omega
      exact key bs.length bs c c' (Nat.le_refl _) h
    · have key : ∀ (n : Nat) (bs : List w8) (c c' : TxnRespC), bs.length ≤ n → txnRespDecodeD (d + 1) c bs = some c' →
          txnRespSize c' ≤ txnRespSize c + 2 * bs.length := by
        intro n
        induction n with
        | zero =>
          intro bs c c' hn h
          have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst this
          rw [txnRespDecodeD_nil] at h
          cases h; simp
        | succ n ihn =>
          intro bs c c' hn h
          by_cases hne : bs = []
          · subst hne
            rw [txnRespDecodeD_nil] at h
            cases h; simp
          rw [txnRespDecodeD_step d c bs hne] at h
          cases ht : Wire.readTag (2 ^ 29) bs with
          | none => simp [ht] at h
          | some q =>
            obtain ⟨num, wt, r⟩ := q
            simp only [ht] at h
            split at h
            · cases h
            cases hst : txnRespStep d c num wt r with
            | none => simp [hst] at h
            | some p =>
              obtain ⟨c1, r1⟩ := p
              simp only [hst] at h
              obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
              have htg := varintSize_val_le tg
              rw [htval] at htg
              have h1 : 1 ≤ tg.length := htv.1
              have hs1 := txnRespStep_size d ihc hst
              have hsuf := (txnRespStep_drop hst).2
              have := ihn r1 c1 c' (by simp only [List.length_append] at hn; omega) h
              simp only [List.length_append]
              omega
      exact key bs.length bs t t' (Nat.le_refl _) h

/-- **`proto.Unmarshal`'s `ResponseOp` is at most twice its bytes** (an enum's re-encoding: `Compare`'s). -/
theorem respOpDecodeC_size {bs : List w8} {c : RespOpC} (h : respOpDecodeC bs = some c) :
    respOpSize c ≤ 2 * bs.length := by
  have := (resp_decode_size_aux _).1 bs respOpEmpty c h
  rw [respOpSize_empty] at this; omega

theorem txnRespDecodeC_size {bs : List w8} {t : TxnRespC} (h : txnRespDecodeC bs = some t) :
    txnRespSize t ≤ 2 * bs.length := by
  have := (resp_decode_size_aux _).2 bs txnRespEmpty t h
  rw [txnRespSize_empty] at this; omega

/-! ## The decoded content's validity -/

theorem rangeRespDecodeInto_valid {c c' : RangeRespC} {bs : List w8} (hc : rangeRespUfValid c)
    (h : rangeRespDecodeInto c bs = some c') : rangeRespUfValid c' := by
  unfold rangeRespDecodeInto at h
  cases hd : Wire.decode rangeRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : rangeRespFold (some c) p.1 with
    | none => simp [hf] at h
    | some c2 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := rangeRespFold_valid p.1 c c2 ⟨hc.2.1, hc.2.2⟩ hf
      exact ⟨ufWire_append hc.1 (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])), hv.1, hv.2⟩

theorem rangeRespEmpty_valid : rangeRespUfValid rangeRespEmpty := ⟨.nil, by simp [rangeRespEmpty], by simp [rangeRespEmpty]⟩

theorem putRespDecodeInto_valid {c c' : PutRespC} {bs : List w8} (hc : putRespUfValid c)
    (h : putRespDecodeInto c bs = some c') : putRespUfValid c' := by
  unfold putRespDecodeInto at h
  cases hd : Wire.decode putRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : putRespFold (some c) p.1 with
    | none => simp [hf] at h
    | some c2 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := putRespFold_valid p.1 c c2 ⟨hc.2.1, hc.2.2⟩ hf
      exact ⟨ufWire_append hc.1 (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])), hv.1, hv.2⟩

theorem putRespEmpty_valid : putRespUfValid putRespEmpty := ⟨.nil, by simp [putRespEmpty], by simp [putRespEmpty]⟩

theorem delRangeRespDecodeInto_valid {c c' : DelRangeRespC} {bs : List w8} (hc : delRangeRespUfValid c)
    (h : delRangeRespDecodeInto c bs = some c') : delRangeRespUfValid c' := by
  unfold delRangeRespDecodeInto at h
  cases hd : Wire.decode delRangeRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : delRangeRespFold (some c) p.1 with
    | none => simp [hf] at h
    | some c2 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := delRangeRespFold_valid p.1 c c2 ⟨hc.2.1, hc.2.2⟩ hf
      exact ⟨ufWire_append hc.1 (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])), hv.1, hv.2⟩

theorem delRangeRespEmpty_valid : delRangeRespUfValid delRangeRespEmpty := ⟨.nil, by simp [delRangeRespEmpty], by simp [delRangeRespEmpty]⟩

theorem respOpApplyK_valid (d : Nat) (txnDec : TxnRespC → List w8 → Option TxnRespC)
    (ih : ∀ t bs t', txnDec t bs = some t' → txnRespUfOk t → txnRespUfOk t')
    {c c1 : RespOpC} {p : Nat × Wire.FVal} (hc : respOpUUfOk c.resp)
    (h : respOpApplyK d txnDec c p = some c1) : respOpUUfOk c1.resp := by
  unfold respOpApplyK at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine (respOpUUfOk_range x).2 (rangeRespDecodeInto_valid ?_ (rangeRespDecodeD_some hx))
    rcases c with ⟨_ | (r | r | r | t), uf⟩ <;> simp only [RespOpN.rangeOr] <;>
      first | exact rangeRespEmpty_valid | exact (respOpUUfOk_range r).1 hc
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine (respOpUUfOk_put x).2 (putRespDecodeInto_valid ?_ (putRespDecodeD_some hx))
    rcases c with ⟨_ | (r | r | r | t), uf⟩ <;> simp only [RespOpN.putOr] <;>
      first | exact putRespEmpty_valid | exact (respOpUUfOk_put r).1 hc
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine (respOpUUfOk_delRange x).2 (delRangeRespDecodeInto_valid ?_ (delRangeRespDecodeD_some hx))
    rcases c with ⟨_ | (r | r | r | t), uf⟩ <;> simp only [RespOpN.delRangeOr] <;>
      first | exact delRangeRespEmpty_valid | exact (respOpUUfOk_delRange r).1 hc
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine (respOpUUfOk_txn x).2 (ih _ _ _ hx ?_)
    rcases c with ⟨_ | (r | r | r | t), uf⟩ <;> simp only [RespOpN.txnOr]
    · intro p hp; simp [txnRespEmpty, txnRespLevels, respOpsLevels, hdrOptLevels] at hp; subst hp; exact .nil
    · intro p hp; simp [txnRespEmpty, txnRespLevels, respOpsLevels, hdrOptLevels] at hp; subst hp; exact .nil
    · intro p hp; simp [txnRespEmpty, txnRespLevels, respOpsLevels, hdrOptLevels] at hp; subst hp; exact .nil
    · intro p hp; simp [txnRespEmpty, txnRespLevels, respOpsLevels, hdrOptLevels] at hp; subst hp; exact .nil
    · exact (respOpUUfOk_txn t).1 hc
  · cases h; exact hc

/-- What a `TxnResponse`'s decoder keeps valid besides its own unknown fields. -/
def txnRespSubOk (t : TxnRespC) : Prop :=
  (∀ h, t.header = some h → ufWire respHeaderSchema h.uf) ∧ (∀ c ∈ t.responses, respOpUfOk c)

theorem txnRespApplyK_valid (d : Nat) (opDec : RespOpC → List w8 → Option RespOpC)
    (ih : ∀ c bs c', opDec c bs = some c' → respOpUfOk c → respOpUfOk c')
    {t t1 : TxnRespC} {p : Nat × Wire.FVal} (hc : txnRespSubOk t)
    (h : txnRespApplyK d opDec t p = some t1) : txnRespSubOk t1 := by
  have he : respOpUfOk respOpEmpty := by
    intro p hp; simp [respOpEmpty, respOpLevels] at hp; subst hp; exact .nil
  obtain ⟨h1, h2⟩ := hc
  unfold txnRespApplyK at h
  split at h
  · simp only [atDepth] at h; split at h; · simp at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine ⟨?_, h2⟩
    intro y hy
    simp only [TxnRespC.setHeader, TxnRespC.header_mk, Option.some.injEq] at hy
    subst hy
    refine hdrDecodeInto_uf ?_ hx
    cases hh : t.header with
    | none => exact .nil
    | some h0 => exact h1 h0 hh
  · cases h; exact ⟨h1, h2⟩
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine ⟨h1, ?_⟩
    intro c hc
    simp only [TxnRespC.addResponse, TxnRespC.responses_mk, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact h2 c hc
    · exact ih _ _ _ hx he
  · cases h; exact ⟨h1, h2⟩

theorem resp_decode_valid_aux : ∀ d : Nat,
    (∀ (c : RespOpC) (bs : List w8) (c' : RespOpC), respOpDecodeD d c bs = some c' → respOpUfOk c → respOpUfOk c') ∧
    (∀ (t : TxnRespC) (bs : List w8) (t' : TxnRespC), txnRespDecodeD d t bs = some t' → txnRespUfOk t →
      txnRespUfOk t') := by
  intro d
  induction d with
  | zero => exact ⟨fun _ _ _ h => by simp [respOpDecodeD] at h, fun _ _ _ h => by simp [txnRespDecodeD] at h⟩
  | succ d ih =>
    obtain ⟨ihc, iht⟩ := ih
    refine ⟨fun c bs c' h hc => ?_, fun t bs t' h ht => ?_⟩
    · simp only [respOpDecodeD, respOpDecodeW] at h
      cases hd : Wire.decode respOpSchema bs with
      | none => simp [hd] at h
      | some p =>
        simp only [hd, Option.bind_some] at h
        cases hf : respOpFold d (txnRespDecodeD d) (some c) p.1 with
        | none => simp [hf] at h
        | some c2 =>
          simp only [hf, Option.map_some, Option.some.injEq] at h
          subst h
          have hfold : ∀ (ks : List (Nat × Wire.FVal)) (a b : RespOpC), respOpUUfOk a.resp →
              respOpFold d (txnRespDecodeD d) (some a) ks = some b → respOpUUfOk b.resp := by
            intro ks
            induction ks with
            | nil => intro a b ha hb; simp [respOpFold] at hb; subst hb; exact ha
            | cons q ks ihk =>
              intro a b ha hb
              simp only [respOpFold, List.foldl_cons, Option.bind_some] at hb
              cases h1 : respOpApplyK d (txnRespDecodeD d) a q with
              | none =>
                rw [h1] at hb
                have := respOpFold_none d (txnRespDecodeD d) ks
                simp only [respOpFold] at this
                rw [this] at hb; cases hb
              | some a1 =>
                rw [h1] at hb
                exact ihk a1 b (respOpApplyK_valid d _ iht ha h1) hb
          have hc' := (respOpUfOk_iff c).1 hc
          refine (respOpUfOk_iff _).2 ⟨?_, hfold p.1 c c2 hc'.2 hf⟩
          exact ufWire_append hc'.1 (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))
    · simp only [txnRespDecodeD, txnRespDecodeW] at h
      cases hd : Wire.decode txnRespSchema bs with
      | none => simp [hd] at h
      | some p =>
        simp only [hd, Option.bind_some] at h
        cases hf : txnRespFold d (respOpDecodeD d) (some t) p.1 with
        | none => simp [hf] at h
        | some t2 =>
          simp only [hf, Option.map_some, Option.some.injEq] at h
          subst h
          have hfold : ∀ (ks : List (Nat × Wire.FVal)) (a b : TxnRespC), txnRespSubOk a →
              txnRespFold d (respOpDecodeD d) (some a) ks = some b → txnRespSubOk b := by
            intro ks
            induction ks with
            | nil => intro a b ha hb; simp [txnRespFold] at hb; subst hb; exact ha
            | cons q ks ihk =>
              intro a b ha hb
              simp only [txnRespFold, List.foldl_cons, Option.bind_some] at hb
              cases h1 : txnRespApplyK d (respOpDecodeD d) a q with
              | none =>
                rw [h1] at hb
                have := txnRespFold_none d (respOpDecodeD d) ks
                simp only [txnRespFold] at this
                rw [this] at hb; cases hb
              | some a1 =>
                rw [h1] at hb
                exact ihk a1 b (txnRespApplyK_valid d _ ihc ha h1) hb
          have ht' := (txnRespUfOk_iff t).1 ht
          have := hfold p.1 t t2 ht'.2 hf
          refine (txnRespUfOk_iff _).2 ⟨?_, ?_, ?_⟩
          · simp only [TxnRespC.setUf_uf]
            exact ufWire_append ht'.1 (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))
          · simpa using this.1
          · simpa using this.2

theorem respOpDecodeC_valid {bs : List w8} {c : RespOpC} (h : respOpDecodeC bs = some c) : respOpUfOk c :=
  (resp_decode_valid_aux _).1 _ _ _ h (by intro p hp; simp [respOpEmpty, respOpLevels] at hp; subst hp; exact .nil)

theorem txnRespDecodeC_valid {bs : List w8} {t : TxnRespC} (h : txnRespDecodeC bs = some t) : txnRespUfOk t :=
  (resp_decode_valid_aux _).2 _ _ _ h (by
    intro p hp; simp [txnRespEmpty, txnRespLevels, respOpsLevels, hdrOptLevels] at hp; subst hp; exact .nil)

end EtcdPb
end EtcdGrove
end Perennial
