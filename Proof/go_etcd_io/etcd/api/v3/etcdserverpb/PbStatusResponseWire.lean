/-
**The wire format of an `etcdserverpb.StatusResponse`** (#37 S4.3 batch I, 2026-12-04, pb37-h-s43r;
`PbMemberAddResponseWire.lean` with its second sub-message a `DowngradeInfo` (field 13), decoded into (merged:
`downgradeInfoDecodeInto (c.downgradeInfo.getD downgradeInfoEmpty)`), its repeated `Member` replaced by
`PbMemberWire.lean`'s field pieces: the `int64`/`uint64` scalars (`varF`), the `string`s (`lenF`, UTF-8-checked),
the `repeated string` (`bytesRepF`, each element UTF-8-checked) and the `bool` (`boolF`)).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1; string version = 2; int64 dbSize = 3; uint64 leader = 4; uint64 raftIndex = 5;
uint64 raftTerm = 6; uint64 raftAppliedIndex = 7; repeated string errors = 8; int64 dbSizeInUse = 9;
bool isLearner = 10; string storageVersion = 11; int64 dbSizeQuota = 12; DowngradeInfo downgradeInfo = 13;`

An `int64` is held as its `w64` bits (Go's `uint64(m.DbSize)` on the wire, `int64(v)` back: the same bits), as
`LeaseGrantResponse`'s. A content marshals iff its strings (`version`, `storageVersion`, every element of `errors`)
and its `DowngradeInfo`'s target version are UTF-8 (`statusRespStrValid`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeInfoWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

open models_lab.pbcodec (utf8Valid)

/-- **A `StatusResponse`'s wire content**: each sub-message's presence and content, the scalars, the strings'
bytes, the elements' bytes in order, and the unknown fields' bytes. -/
structure StatusRespC where
  header : Option HdrC
  version : List w8
  dbSize : w64
  leader : w64
  raftIndex : w64
  raftTerm : w64
  raftAppliedIndex : w64
  errors : List (List w8)
  dbSizeInUse : w64
  isLearner : Bool
  storageVersion : List w8
  dbSizeQuota : w64
  downgradeInfo : Option DowngradeInfoC
  uf : List w8

/-- **protobuf's size of a `StatusResponse`.** -/
def statusRespSize (c : StatusRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + EtcdPb.lenSize c.version + varSize c.dbSize + varSize c.leader + varSize c.raftIndex + varSize c.raftTerm + varSize c.raftAppliedIndex + bytesRepSize c.errors + varSize c.dbSizeInUse + (if c.isLearner then 2 else 0) + EtcdPb.lenSize c.storageVersion + varSize c.dbSizeQuota + optLenSize (c.downgradeInfo.map downgradeInfoSize) + c.uf.length

def statusRespRecs (c : StatusRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++
    lenF 2 c.version ++
    varF 3 (uint.nat c.dbSize) ++
    varF 4 (uint.nat c.leader) ++
    varF 5 (uint.nat c.raftIndex) ++
    varF 6 (uint.nat c.raftTerm) ++
    varF 7 (uint.nat c.raftAppliedIndex) ++
    bytesRepF 8 c.errors ++
    varF 9 (uint.nat c.dbSizeInUse) ++
    boolF 10 c.isLearner ++
    lenF 11 c.storageVersion ++
    varF 12 (uint.nat c.dbSizeQuota) ++
    Wire.optF 13 (fun m => .len (downgradeInfoEnc m)) c.downgradeInfo

/-- **The bytes protobuf-go writes for a `StatusResponse` holding `c`.** -/
def statusRespEnc (c : StatusRespC) : List w8 := Wire.encode (statusRespRecs c) c.uf

theorem statusRespEnc_length (c : StatusRespC) : (statusRespEnc c).length = statusRespSize c := by
  unfold statusRespEnc statusRespRecs statusRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_bytesRepF,
    flatMap_bytesRec_length 8 (by decide)]
  rw [lenF_length 2 (by decide), varF_length_w64 3 (by decide), varF_length_w64 4 (by decide), varF_length_w64 5 (by decide), varF_length_w64 6 (by decide), varF_length_w64 7 (by decide), varF_length_w64 9 (by decide), boolF_length 10 (by decide), lenF_length 11 (by decide), varF_length_w64 12 (by decide)]
  have hh : (Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header)).length =
      optLenSize (c.header.map hdrSize) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega
  have hd : (Wire.encFields (Wire.optF 13 (fun m => .len (downgradeInfoEnc m)) c.downgradeInfo)).length =
      optLenSize (c.downgradeInfo.map downgradeInfoSize) := by
    cases c.downgradeInfo <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, downgradeInfoEnc_length, varintSize] <;> omega
  rw [hh, hd]

/-- **`statusRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem statusRespEnc_unfold (c : StatusRespC) :
    statusRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
      (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
      (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
      (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++
      (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm)) ++
      (if c.raftAppliedIndex = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat c.raftAppliedIndex)) ++
      c.errors.flatMap (bytesRec 8) ++
      (if c.dbSizeInUse = 0 then [] else Wire.tag 9 0 ++ varintEnc (uint.nat c.dbSizeInUse)) ++
      (if c.isLearner then Wire.tag 10 0 ++ varintEnc 1 else []) ++
      (if c.storageVersion = [] then [] else Wire.tag 11 2 ++ (varintEnc c.storageVersion.length ++ c.storageVersion)) ++
      (if c.dbSizeQuota = 0 then [] else Wire.tag 12 0 ++ varintEnc (uint.nat c.dbSizeQuota)) ++
      (match c.downgradeInfo with
        | none => [] | some m => Wire.tag 13 2 ++ (varintEnc (downgradeInfoSize m) ++ downgradeInfoEnc m)) ++ c.uf := by
  have h1 : Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header) = (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrEnc_length]
  have h2 : Wire.encFields (lenF 2 c.version) = (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) := by
    unfold lenF
    by_cases hd : c.version = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  have h10 : Wire.encFields (boolF 10 c.isLearner) = (if c.isLearner then Wire.tag 10 0 ++ varintEnc 1 else []) := by
    unfold boolF
    cases c.isLearner <;> simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  have h11 : Wire.encFields (lenF 11 c.storageVersion) = (if c.storageVersion = [] then [] else Wire.tag 11 2 ++ (varintEnc c.storageVersion.length ++ c.storageVersion)) := by
    unfold lenF
    by_cases hd : c.storageVersion = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  have h13 : Wire.encFields (Wire.optF 13 (fun m => .len (downgradeInfoEnc m)) c.downgradeInfo) = (match c.downgradeInfo with
        | none => [] | some m => Wire.tag 13 2 ++ (varintEnc (downgradeInfoSize m) ++ downgradeInfoEnc m)) := by
    cases c.downgradeInfo <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, downgradeInfoEnc_length]
  unfold statusRespEnc statusRespRecs Wire.encode
  simp only [Wire.encFields_append, encFields_varF_w64, encFields_bytesRepF, h1, h2, h10, h11, h13]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known cases: a sub-message's bytes
decoded into it, allocated empty if nil; a scalar or string overwritten, an element appended; a string or
element only if valid UTF-8), or `none` where it errs. -/
def statusRespApplyK (c : StatusRespC) (p : Nat × Wire.FVal) : Option StatusRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .len bs) => if utf8Valid bs then some { c with version := bs } else none
  | (3, .varint n) => some { c with dbSize := BitVec.ofNat 64 n }
  | (4, .varint n) => some { c with leader := BitVec.ofNat 64 n }
  | (5, .varint n) => some { c with raftIndex := BitVec.ofNat 64 n }
  | (6, .varint n) => some { c with raftTerm := BitVec.ofNat 64 n }
  | (7, .varint n) => some { c with raftAppliedIndex := BitVec.ofNat 64 n }
  | (8, .len bs) => if utf8Valid bs then some { c with errors := c.errors ++ [bs] } else none
  | (9, .varint n) => some { c with dbSizeInUse := BitVec.ofNat 64 n }
  | (10, .varint n) => some { c with isLearner := decide (n ≠ 0) }
  | (11, .len bs) => if utf8Valid bs then some { c with storageVersion := bs } else none
  | (12, .varint n) => some { c with dbSizeQuota := BitVec.ofNat 64 n }
  | (13, .len bs) =>
    (downgradeInfoDecodeInto (c.downgradeInfo.getD downgradeInfoEmpty) bs).map fun m =>
      { c with downgradeInfo := some m }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def statusRespFold (oc : Option StatusRespC) (ks : List (Nat × Wire.FVal)) : Option StatusRespC :=
  ks.foldl (fun oc p => oc.bind (statusRespApplyK · p)) oc

/-- **`bs` decoded into a `StatusResponse` holding `c`** (merging), or `none` where it errs. -/
def statusRespDecodeInto (c : StatusRespC) (bs : List w8) : Option StatusRespC :=
  (Wire.decode statusRespSchema bs).bind fun p =>
    (statusRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def statusRespEmpty : StatusRespC := ⟨none, [], 0, 0, 0, 0, 0, [], 0, false, [], 0, none, []⟩

/-- **`proto.Unmarshal` into a `StatusResponse`.** -/
def statusRespDecodeC (bs : List w8) : Option StatusRespC := statusRespDecodeInto statusRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def statusRespStep (c : StatusRespC) (num wt : Nat) (bs : List w8) : Option (StatusRespC × List w8) :=
  if Wire.known statusRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (statusRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem statusRespFold_none (ks : List (Nat × Wire.FVal)) : statusRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [statusRespFold] using ih

theorem statusRespApplyK_uf {c c' : StatusRespC} {p : Nat × Wire.FVal} (h : statusRespApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold statusRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  all_goals first
    | (simp at h; obtain ⟨a, -, rfl⟩ := h; rfl)
    | ((try split at h) <;> (first | (cases h; rfl) | cases h))

theorem statusRespApplyK_setuf (c : StatusRespC) (u : List w8) (p : Nat × Wire.FVal) :
    statusRespApplyK { c with uf := u } p = (statusRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold statusRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · split <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · split <;> rfl
  · rfl
  · rfl
  · split <;> rfl
  · rfl
  · cases downgradeInfoDecodeInto _ _ <;> rfl
  · rfl

theorem statusRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : StatusRespC) (u : List w8),
    statusRespFold (some { c with uf := u }) ks = (statusRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [statusRespFold, List.foldl_cons, Option.bind_some]
    rw [statusRespApplyK_setuf]
    cases h : statusRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (statusRespApplyK · p)) none ks = none := statusRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [statusRespFold] at this
      exact this

theorem statusRespFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : StatusRespC),
    statusRespFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [statusRespFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [statusRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : statusRespApplyK c p with
    | none =>
      rw [h1] at h
      have := statusRespFold_none ks
      simp only [statusRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, statusRespApplyK_uf h1]

theorem statusRespDecodeInto_nil (c : StatusRespC) : statusRespDecodeInto c [] = some c := by
  simp [statusRespDecodeInto, Wire.decode_nil, statusRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem statusRespDecodeInto_step (c : StatusRespC) (bs : List w8) (hne : bs ≠ []) :
    statusRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match statusRespStep c num wt r with
          | none => none
          | some (c', r') => statusRespDecodeInto c' r' := by
  unfold statusRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold statusRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : statusRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode statusRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, statusRespFold, List.foldl_cons, ha]
            have := statusRespFold_none p.1
            simp only [statusRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode statusRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, statusRespFold, List.foldl_cons, ha]
            have hu := statusRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (statusRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode statusRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [statusRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : statusRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def statusRespUfValid (c : StatusRespC) : Prop :=
  ufWire statusRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧
    (∀ m, c.downgradeInfo = some m → ufWire downgradeInfoSchema m.uf)

/-- **The strings are valid UTF-8** (`version`, `storageVersion`, every element of `errors`, and the
`DowngradeInfo`'s target version if present): a content marshals iff they are. -/
def statusRespStrValid (c : StatusRespC) : Prop :=
  utf8Valid c.version = true ∧ (∀ s ∈ c.errors, utf8Valid s = true) ∧ utf8Valid c.storageVersion = true ∧
    (∀ m, c.downgradeInfo = some m → downgradeInfoStrOk m)

theorem statusRespRecs_ok (c : StatusRespC) (hs : statusRespSize c < 2 ^ 63) :
    ∀ p ∈ statusRespRecs c, Wire.RecOk statusRespSchema p := by
  intro p hp
  rcases c with ⟨oh, v2, x3, x4, x5, x6, x7, ks, x9, b10, v11, x12, od, u⟩
  simp only [statusRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with ((((((((((((hp | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp)
  · cases oh with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, statusRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [statusRespSize, Option.map_some, optLenSize] at hs
      omega
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize v2
      simp only [statusRespSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, statusRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, statusRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, statusRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, statusRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, statusRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, statusRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · simp only [bytesRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, statusRespSchema, Wire.FVal.wt], ?_⟩
    show k.length < 2 ^ 64
    have := bytesRepSize_mem_le ks k hk
    simp only [statusRespSize] at hs
    unfold bytesRecSize at this
    omega
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, statusRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold boolF at hp
    split at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, statusRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]⟩
    · simp at hp
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize v11
      simp only [statusRespSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, statusRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, statusRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · cases od with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, statusRespSchema, Wire.FVal.wt], ?_⟩
      show (downgradeInfoEnc h).length < 2 ^ 64
      rw [downgradeInfoEnc_length]
      simp only [statusRespSize, Option.map_some, optLenSize] at hs
      omega

theorem statusRespFold_append (oc : Option StatusRespC) (a b : List (Nat × Wire.FVal)) :
    statusRespFold oc (a ++ b) = statusRespFold (statusRespFold oc a) b := by
  simp [statusRespFold, List.foldl_append]

/-- The `errors` elements' records, each valid UTF-8, appended in order. -/
theorem statusRespFold_bytesRep8 (ks : List (List w8)) (he : ∀ s ∈ ks, utf8Valid s = true) :
    ∀ c : StatusRespC, statusRespFold (some c) (bytesRepF 8 ks) = some { c with errors := c.errors ++ ks } := by
  induction ks with
  | nil => intro c; simp [statusRespFold, bytesRepF]
  | cons k ks ih =>
    intro c
    have hk : utf8Valid k = true := he k (List.mem_cons_self ..)
    have := ih (fun s hs => he s (List.mem_cons_of_mem _ hs)) { c with errors := c.errors ++ [k] }
    simp only [statusRespFold, bytesRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      statusRespApplyK, hk, ↓reduceIte] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `StatusResponse`'s encoding back to it.** -/
theorem statusRespDecodeC_enc (c : StatusRespC) (hu : statusRespUfValid c)
    (he : statusRespStrValid c) (hs : statusRespSize c < 2 ^ 63) :
    statusRespDecodeC (statusRespEnc c) = some c := by
  obtain ⟨hu0, hu1, hud⟩ := hu
  obtain ⟨he2, he8, he11, hed⟩ := he
  rw [statusRespDecodeC, statusRespDecodeInto, statusRespEnc,
    Wire.decode_encode (statusRespRecs_ok c hs) hu0]
  have hdb : ∀ m, c.downgradeInfo = some m → downgradeInfoSize m < 2 ^ 63 := by
    intro m hm
    simp only [statusRespSize, hm, Option.map_some, optLenSize] at hs
    omega
  rcases c with ⟨oh, v2, x3, x4, x5, x6, x7, ks, x9, b10, v11, x12, od, u⟩
  simp only at he2 he8 he11 hed hu1 hud hdb
  simp only [Option.bind_some, statusRespRecs, statusRespFold_append]
  have e1 : statusRespFold (some statusRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) oh) =
      some { statusRespEmpty with header := oh } := by
    cases oh with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [statusRespFold, statusRespApplyK, statusRespEmpty, this, Wire.optF]
  have e2 : ∀ c0 : StatusRespC, statusRespFold (some c0) (lenF 2 v2) =
      some { c0 with version := if v2 = [] then c0.version else v2 } := by
    intro c0
    unfold lenF
    by_cases hd : v2 = []
    · subst hd; simp [statusRespFold]
    · simp only [hd, ite_false, statusRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        statusRespApplyK, he2, ite_true]
  have e3 : ∀ c0 : StatusRespC, statusRespFold (some c0) (varF 3 (uint.nat x3)) =
      some { c0 with dbSize := if x3 = 0 then c0.dbSize else x3 } := by
    intro c0
    unfold varF
    by_cases hx : x3 = 0
    · subst hx; simp [statusRespFold]
    · have : ¬ uint.nat x3 = 0 := fun e => hx ((uint_nat_eq_zero x3).1 e)
      simp only [this, hx, ite_false, statusRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        statusRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e4 : ∀ c0 : StatusRespC, statusRespFold (some c0) (varF 4 (uint.nat x4)) =
      some { c0 with leader := if x4 = 0 then c0.leader else x4 } := by
    intro c0
    unfold varF
    by_cases hx : x4 = 0
    · subst hx; simp [statusRespFold]
    · have : ¬ uint.nat x4 = 0 := fun e => hx ((uint_nat_eq_zero x4).1 e)
      simp only [this, hx, ite_false, statusRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        statusRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e5 : ∀ c0 : StatusRespC, statusRespFold (some c0) (varF 5 (uint.nat x5)) =
      some { c0 with raftIndex := if x5 = 0 then c0.raftIndex else x5 } := by
    intro c0
    unfold varF
    by_cases hx : x5 = 0
    · subst hx; simp [statusRespFold]
    · have : ¬ uint.nat x5 = 0 := fun e => hx ((uint_nat_eq_zero x5).1 e)
      simp only [this, hx, ite_false, statusRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        statusRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e6 : ∀ c0 : StatusRespC, statusRespFold (some c0) (varF 6 (uint.nat x6)) =
      some { c0 with raftTerm := if x6 = 0 then c0.raftTerm else x6 } := by
    intro c0
    unfold varF
    by_cases hx : x6 = 0
    · subst hx; simp [statusRespFold]
    · have : ¬ uint.nat x6 = 0 := fun e => hx ((uint_nat_eq_zero x6).1 e)
      simp only [this, hx, ite_false, statusRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        statusRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e7 : ∀ c0 : StatusRespC, statusRespFold (some c0) (varF 7 (uint.nat x7)) =
      some { c0 with raftAppliedIndex := if x7 = 0 then c0.raftAppliedIndex else x7 } := by
    intro c0
    unfold varF
    by_cases hx : x7 = 0
    · subst hx; simp [statusRespFold]
    · have : ¬ uint.nat x7 = 0 := fun e => hx ((uint_nat_eq_zero x7).1 e)
      simp only [this, hx, ite_false, statusRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        statusRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e9 : ∀ c0 : StatusRespC, statusRespFold (some c0) (varF 9 (uint.nat x9)) =
      some { c0 with dbSizeInUse := if x9 = 0 then c0.dbSizeInUse else x9 } := by
    intro c0
    unfold varF
    by_cases hx : x9 = 0
    · subst hx; simp [statusRespFold]
    · have : ¬ uint.nat x9 = 0 := fun e => hx ((uint_nat_eq_zero x9).1 e)
      simp only [this, hx, ite_false, statusRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        statusRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e10 : ∀ c0 : StatusRespC, statusRespFold (some c0) (boolF 10 b10) =
      some { c0 with isLearner := if b10 then true else c0.isLearner } := by
    intro c0
    unfold boolF
    cases b10 <;> simp [statusRespFold, statusRespApplyK]
  have e11 : ∀ c0 : StatusRespC, statusRespFold (some c0) (lenF 11 v11) =
      some { c0 with storageVersion := if v11 = [] then c0.storageVersion else v11 } := by
    intro c0
    unfold lenF
    by_cases hd : v11 = []
    · subst hd; simp [statusRespFold]
    · simp only [hd, ite_false, statusRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        statusRespApplyK, he11, ite_true]
  have e12 : ∀ c0 : StatusRespC, statusRespFold (some c0) (varF 12 (uint.nat x12)) =
      some { c0 with dbSizeQuota := if x12 = 0 then c0.dbSizeQuota else x12 } := by
    intro c0
    unfold varF
    by_cases hx : x12 = 0
    · subst hx; simp [statusRespFold]
    · have : ¬ uint.nat x12 = 0 := fun e => hx ((uint_nat_eq_zero x12).1 e)
      simp only [this, hx, ite_false, statusRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        statusRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e13 : ∀ c0 : StatusRespC, c0.downgradeInfo = none →
      statusRespFold (some c0) (Wire.optF 13 (fun m => .len (downgradeInfoEnc m)) od) =
        some { c0 with downgradeInfo := od } := by
    intro c0 h0
    cases od with
    | none =>
      rcases c0 with ⟨oh, v2, x3, x4, x5, x6, x7, ks, x9, b10, v11, x12, od0, u⟩
      simp only at h0
      subst h0
      rfl
    | some m =>
      have := downgradeInfoDecodeC_enc m (hud m rfl) (hed m rfl) (hdb m rfl)
      simp only [downgradeInfoDecodeC] at this
      simp [statusRespFold, statusRespApplyK, h0, this, Wire.optF]
  rw [e1, e2, e3, e4, e5, e6, e7, statusRespFold_bytesRep8 ks he8, e9, e10, e11, e12, e13 _ rfl]
  have hn2 := memberIteNil v2
  have hn11 := memberIteNil v11
  cases b10 <;> simp only [Option.map_some, statusRespEmpty, List.nil_append, memberIte0, hn2, hn11,
    Bool.false_eq_true, ite_false, ite_true]

theorem statusRespStep_drop {c c' : StatusRespC} {num wt : Nat} {bs r : List w8}
    (h : statusRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold statusRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : statusRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_statusResp (num wt : Nat) :
    Wire.known statusRespSchema num wt = true ↔ (((num = 1 ∨ num = 2 ∨ num = 8 ∨ num = 11 ∨ num = 13) ∧ wt = 2) ∨ ((num = 3 ∨ num = 4 ∨ num = 5 ∨ num = 6 ∨ num = 7 ∨ num = 9 ∨ num = 10 ∨ num = 12) ∧ wt = 0)) := by
  simp only [Wire.known, statusRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem statusRespStep_len (c : StatusRespC) (num : Nat) (hn : num = 1 ∨ num = 2 ∨ num = 8 ∨ num = 11 ∨ num = 13) (bs : List w8) :
    statusRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (statusRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold statusRespStep
  have : Wire.known statusRespSchema num 2 = true := (known_statusResp num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem statusRespStep_var (c : StatusRespC) (num : Nat) (hn : num = 3 ∨ num = 4 ∨ num = 5 ∨ num = 6 ∨ num = 7 ∨ num = 9 ∨ num = 10 ∨ num = 12) (bs : List w8) :
    statusRespStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (statusRespApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold statusRespStep
  have : Wire.known statusRespSchema num 0 = true := (known_statusResp num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem statusRespStep_unknown (c : StatusRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ (((num = 1 ∨ num = 2 ∨ num = 8 ∨ num = 11 ∨ num = 13) ∧ wt = 2) ∨ ((num = 3 ∨ num = 4 ∨ num = 5 ∨ num = 6 ∨ num = 7 ∨ num = 9 ∨ num = 10 ∨ num = 12) ∧ wt = 0))) :
    statusRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold statusRespStep
  have : Wire.known statusRespSchema num wt = false := by
    cases hk : Wire.known statusRespSchema num wt
    · rfl
    · exact absurd ((known_statusResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem statusRespStep_size {c c1 : StatusRespC} {num wt : Nat} {r r1 : List w8}
    (h : statusRespStep c num wt r = some (c1, r1)) :
    statusRespSize c1 + r1.length ≤ statusRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (((num = 1 ∨ num = 2 ∨ num = 8 ∨ num = 11 ∨ num = 13) ∧ wt = 2) ∨ ((num = 3 ∨ num = 4 ∨ num = 5 ∨ num = 6 ∨ num = 7 ∨ num = 9 ∨ num = 10 ∨ num = 12) ∧ wt = 0))
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [statusRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl | rfl | rfl | rfl
        · simp only [statusRespApplyK] at h
          cases hd : hdrDecodeInto (c.header.getD hdrEmpty) (r0.take m) with
          | none => simp [hd] at h
          | some h' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := hdrDecodeInto_size' hd
            rw [hbl] at h1
            have hE : hdrSize hdrEmpty = 0 := by simp [hdrSize, hdrEmpty, varSize]
            have h1' : hdrSize h' ≤ (c.header.map hdrSize).getD 0 + m := by
              cases hh : c.header with
              | none =>
                rw [hh] at h1; simp only [Option.getD_none, hE] at h1
                simp only [Option.map_none, Option.getD_none]; omega
              | some h0 =>
                rw [hh] at h1; simp only [Option.getD_some] at h1
                simp only [Option.map_some, Option.getD_some]; omega
            have h2 := optLenSize_le _ _ m h1'
            simp only [statusRespSize, Option.map_some, List.length_drop]
            omega
        · simp only [statusRespApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [statusRespSize, List.length_drop]
            omega
          · simp at h
        · simp only [statusRespApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [statusRespSize, bytesRepSize_append, bytesRecSize, hbl, List.length_drop]
            omega
          · simp at h
        · simp only [statusRespApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [statusRespSize, List.length_drop]
            omega
          · simp at h
        · simp only [statusRespApplyK] at h
          cases hd : downgradeInfoDecodeInto (c.downgradeInfo.getD downgradeInfoEmpty) (r0.take m) with
          | none => simp [hd] at h
          | some h' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := downgradeInfoDecodeInto_size' hd
            rw [hbl] at h1
            have hE := downgradeInfoSize_empty
            have h1' : downgradeInfoSize h' ≤ (c.downgradeInfo.map downgradeInfoSize).getD 0 + m := by
              cases hh : c.downgradeInfo with
              | none =>
                rw [hh] at h1; simp only [Option.getD_none, hE] at h1
                simp only [Option.map_none, Option.getD_none]; omega
              | some h0 =>
                rw [hh] at h1; simp only [Option.getD_some] at h1
                simp only [Option.map_some, Option.getD_some]; omega
            have h2 := optLenSize_le _ _ m h1'
            simp only [statusRespSize, Option.map_some, List.length_drop]
            omega
    · rw [statusRespStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        have hpx := varintSize_pos1 x
        rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [statusRespApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;> simp only [statusRespSize] <;> (repeat' split) <;> omega
  · rw [statusRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [statusRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem statusRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : StatusRespC), bs.length ≤ n →
    statusRespDecodeInto c bs = some c' → statusRespSize c' ≤ statusRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [statusRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [statusRespDecodeInto_nil] at h
      cases h; simp
    rw [statusRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : statusRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := statusRespStep_size hst
        have hsuf := (statusRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `StatusResponse` is no bigger than its bytes.** -/
theorem statusRespDecodeC_size {bs : List w8} {c : StatusRespC} (h : statusRespDecodeC bs = some c) :
    statusRespSize c ≤ bs.length := by
  have := statusRespDecodeInto_size bs.length bs statusRespEmpty c (Nat.le_refl _) h
  simpa [statusRespSize, statusRespEmpty, optLenSize, varSize, bytesRepSize, EtcdPb.lenSize] using this

/-- The sub-messages' unknown fields are valid, and the strings UTF-8. -/
def statusRespSubValid (c : StatusRespC) : Prop :=
  (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧
    (∀ m, c.downgradeInfo = some m → ufWire downgradeInfoSchema m.uf ∧ downgradeInfoStrOk m) ∧
    utf8Valid c.version = true ∧ (∀ s ∈ c.errors, utf8Valid s = true) ∧ utf8Valid c.storageVersion = true

theorem statusRespApplyK_valid {c c1 : StatusRespC} {p : Nat × Wire.FVal} (hc : statusRespSubValid c)
    (h : statusRespApplyK c p = some c1) : statusRespSubValid c1 := by
  obtain ⟨hu1, hud, h2, h8, h11⟩ := hc
  unfold statusRespApplyK at h
  split at h
  · simp at h
    obtain ⟨h', hd, rfl⟩ := h
    refine ⟨?_, hud, h2, h8, h11⟩
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine hdrDecodeInto_uf ?_ hd
    cases hh : c.header with
    | none => exact .nil
    | some h0 => exact hu1 h0 hh
  · split at h
    · cases h; exact ⟨hu1, hud, by assumption, h8, h11⟩
    · cases h
  · cases h; exact ⟨hu1, hud, h2, h8, h11⟩
  · cases h; exact ⟨hu1, hud, h2, h8, h11⟩
  · cases h; exact ⟨hu1, hud, h2, h8, h11⟩
  · cases h; exact ⟨hu1, hud, h2, h8, h11⟩
  · cases h; exact ⟨hu1, hud, h2, h8, h11⟩
  · split at h
    · cases h
      refine ⟨hu1, hud, h2, ?_, h11⟩
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact h8 s hs
      · rw [List.mem_singleton.1 hs]; assumption
    · cases h
  · cases h; exact ⟨hu1, hud, h2, h8, h11⟩
  · cases h; exact ⟨hu1, hud, h2, h8, h11⟩
  · split at h
    · cases h; exact ⟨hu1, hud, h2, h8, by assumption⟩
    · cases h
  · cases h; exact ⟨hu1, hud, h2, h8, h11⟩
  · simp at h
    obtain ⟨m', hd, rfl⟩ := h
    refine ⟨hu1, ?_, h2, h8, h11⟩
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    cases hh : c.downgradeInfo with
    | none =>
      rw [hh] at hd
      exact ⟨downgradeInfoDecodeInto_uf .nil hd, downgradeInfoDecodeInto_valid downgradeInfoStrOk_empty hd⟩
    | some m0 =>
      rw [hh] at hd
      exact ⟨downgradeInfoDecodeInto_uf (hud m0 hh).1 hd, downgradeInfoDecodeInto_valid (hud m0 hh).2 hd⟩
  · cases h; exact ⟨hu1, hud, h2, h8, h11⟩

theorem statusRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : StatusRespC), statusRespSubValid c →
    statusRespFold (some c) ks = some c' → statusRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [statusRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [statusRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : statusRespApplyK c p with
    | none =>
      rw [h1] at h
      have := statusRespFold_none ks
      simp only [statusRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (statusRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
strings are UTF-8. -/
theorem statusRespDecodeC_valid {bs : List w8} {c : StatusRespC} (h : statusRespDecodeC bs = some c) :
    statusRespUfValid c ∧ statusRespStrValid c := by
  unfold statusRespDecodeC statusRespDecodeInto at h
  cases hd : Wire.decode statusRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : statusRespFold (some statusRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := statusRespFold_valid p.1 statusRespEmpty c'
        (by simp [statusRespSubValid, statusRespEmpty, utf8Valid]) hf
      refine ⟨⟨?_, hv.1, fun m hm => (hv.2.1 m hm).1⟩, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2, fun m hm => (hv.2.1 m hm).2⟩
      simpa [statusRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
