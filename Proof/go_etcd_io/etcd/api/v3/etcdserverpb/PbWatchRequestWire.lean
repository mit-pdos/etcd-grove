/-
**The wire format of an `etcdserverpb.WatchRequest`** (#37 S4.3 batch G, 2026-12-04): a oneof of three message
members, as `RequestOp`'s (`PbTxnRequestWire.lean`, batch E) without the recursion: no member nests a
`WatchRequest`, so the content is a plain inductive and every function on it is defined directly.

`api/etcdserverpb/rpc.proto` (proto3):

    message WatchRequest {
      oneof request_union { WatchCreateRequest create_request = 1;  WatchCancelRequest cancel_request = 2;
                            WatchProgressRequest progress_request = 3; }
    }

- **The content** (`WatchReqC`): the oneof's member, if set, with that member's content (`WatchReqU`), and the
  unknown fields (batch C's oneof shape: the set member written whatever its value).
- **The decoder** (`watchReqDecodeD d`): the generated `PbModelDecode(b, depth)` fails at depth 0 and decodes a
  member at `depth - 1` (into the member the oneof holds when the record is of the same member, else into an
  empty one), so the decoder is depth-indexed as `RequestOp`'s (`atDepth`), and `proto.Unmarshal` is it at
  `pbRecursionLimit`. A `WatchRequest`'s nesting is two, so the round trip needs no premise on it.
- **The filters' bound** (`watchReqFLen`): `WatchCreateRequest`'s decoder needs its filters' count and its input
  together below `2^63` (`watchCreateReqFLen`); a `WatchRequest`'s is its create member's, and a record adds at
  most as many filters as it has bytes (`watchReqStep_flen`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchCreateRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchCancelRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchProgressRequestWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-! ## The content -/

/-- **The member of `WatchRequest`'s oneof `request_union` that is set**, with its content. -/
inductive WatchReqU where
  | create (r : WatchCreateReqC)
  | cancel (r : WatchCancelReqC)
  | progress (r : WatchProgressReqC)

/-- **A `WatchRequest`'s wire content**: its oneof's member, and its unknown fields. -/
structure WatchReqC where
  req : Option WatchReqU
  uf : List w8

/-- The empty `WatchRequest` (`WatchRequest{}`). -/
def watchReqEmpty : WatchReqC := ⟨none, []⟩

/-- The member's size (`WatchRequest.PbModelSize`'s `switch`). -/
def watchReqUSize : Option WatchReqU → Nat
  | none => 0
  | some (.create r) => msgLen (watchCreateReqSize r)
  | some (.cancel r) => msgLen (watchCancelReqSize r)
  | some (.progress r) => msgLen (watchProgressReqSize r)

/-- **protobuf's size of a `WatchRequest`.** -/
def watchReqSize (c : WatchReqC) : Nat := watchReqUSize c.req + c.uf.length

/-- The oneof's records. -/
def watchReqURecs : Option WatchReqU → List (Nat × Wire.FVal)
  | none => []
  | some (.create r) => [(1, .len (watchCreateReqEnc r))]
  | some (.cancel r) => [(2, .len (watchCancelReqEnc r))]
  | some (.progress r) => [(3, .len (watchProgressReqEnc r))]

/-- **The bytes protobuf-go writes for a `WatchRequest` holding `c`.** -/
def watchReqEnc (c : WatchReqC) : List w8 := Wire.encode (watchReqURecs c.req) c.uf

/-- **`watchReqEnc` as the generated `PbModelAppend` writes it**: the member's record. -/
def watchReqUEnc : Option WatchReqU → List w8
  | none => []
  | some (.create r) => msgRec 1 (watchCreateReqSize r) (watchCreateReqEnc r)
  | some (.cancel r) => msgRec 2 (watchCancelReqSize r) (watchCancelReqEnc r)
  | some (.progress r) => msgRec 3 (watchProgressReqSize r) (watchProgressReqEnc r)

theorem watchReqEnc_unfold (c : WatchReqC) : watchReqEnc c = watchReqUEnc c.req ++ c.uf := by
  rcases c with ⟨_ | (r | r | r), uf⟩ <;>
    simp [watchReqEnc, watchReqURecs, watchReqUEnc, Wire.encode, Wire.encFields, Wire.record, Wire.FVal.wt,
      Wire.FVal.payload, msgRec, watchCreateReqEnc_length, watchCancelReqEnc_length, watchProgressReqEnc_length]

theorem watchReqUEnc_length (o : Option WatchReqU) : (watchReqUEnc o).length = watchReqUSize o := by
  rcases o with _ | (r | r | r)
  · rfl
  · exact msgRec_length 1 _ _ (by decide) (watchCreateReqEnc_length r)
  · exact msgRec_length 2 _ _ (by decide) (watchCancelReqEnc_length r)
  · exact msgRec_length 3 _ _ (by decide) (watchProgressReqEnc_length r)

theorem watchReqEnc_length (c : WatchReqC) : (watchReqEnc c).length = watchReqSize c := by
  rw [watchReqEnc_unfold, List.length_append, watchReqUEnc_length]; rfl

/-! ## The decoding -/

/-- The current member's create content, or the empty one (the decoder decodes into the member it holds when
the record is of the same member, else into a new one). -/
def WatchReqC.createOr (c : WatchReqC) : WatchCreateReqC :=
  match c.req with | some (.create r) => r | _ => watchCreateReqEmpty
def WatchReqC.cancelOr (c : WatchReqC) : WatchCancelReqC :=
  match c.req with | some (.cancel r) => r | _ => watchCancelReqEmpty
def WatchReqC.progressOr (c : WatchReqC) : WatchProgressReqC :=
  match c.req with | some (.progress r) => r | _ => watchProgressReqEmpty

/-- **A known record merged into a `WatchRequest`** (`PbModelDecodeField`'s known case): the member's bytes
decoded, at depth `d` (`depth - 1`), into the member it holds if the same, else into an empty one, which
becomes the oneof's member. -/
def watchReqApplyK (d : Nat) (c : WatchReqC) : Nat × Wire.FVal → Option WatchReqC
  | (1, .len bs) => (atDepth d (watchCreateReqDecodeInto c.createOr bs)).map fun r =>
      { c with req := some (.create r) }
  | (2, .len bs) => (atDepth d (watchCancelReqDecodeInto c.cancelOr bs)).map fun r =>
      { c with req := some (.cancel r) }
  | (3, .len bs) => (atDepth d (watchProgressReqDecodeInto c.progressOr bs)).map fun r =>
      { c with req := some (.progress r) }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def watchReqFold (d : Nat) (oc : Option WatchReqC) (ks : List (Nat × Wire.FVal)) : Option WatchReqC :=
  ks.foldl (fun oc p => oc.bind (watchReqApplyK d · p)) oc

/-- **`bs` decoded into a `WatchRequest` holding `c`** (merging), its members at depth `d`. -/
def watchReqDecodeW (d : Nat) (c : WatchReqC) (bs : List w8) : Option WatchReqC :=
  (Wire.decode watchReqSchema bs).bind fun p =>
    (watchReqFold d (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

/-- **`PbModelDecode(b, d)` of a `WatchRequest` holding `c`**: `none` at depth 0 or where it errs. -/
def watchReqDecodeD : Nat → WatchReqC → List w8 → Option WatchReqC
  | 0, _, _ => none
  | d + 1, c, bs => watchReqDecodeW d c bs

/-- **`proto.Unmarshal` into a `WatchRequest`.** -/
def watchReqDecodeC (bs : List w8) : Option WatchReqC := watchReqDecodeD pbRecursionLimit watchReqEmpty bs

/-- One record's value (`WatchRequest.PbModelDecodeField` at depth `d + 1`). -/
def watchReqStep (d : Nat) (c : WatchReqC) (num wt : Nat) (bs : List w8) : Option (WatchReqC × List w8) :=
  if Wire.known watchReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (watchReqApplyK d c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

/-! ### The decoder's loop -/

theorem watchReqFold_none (d : Nat) (ks : List (Nat × Wire.FVal)) : watchReqFold d none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [watchReqFold] using ih

theorem watchReqApplyK_uf {d : Nat} {c c' : WatchReqC} {p : Nat × Wire.FVal}
    (h : watchReqApplyK d c p = some c') : c'.uf = c.uf := by
  unfold watchReqApplyK at h
  split at h <;> first | (cases h; rfl) | (simp at h; obtain ⟨a, -, rfl⟩ := h; rfl)

theorem watchReqApplyK_setuf (d : Nat) (c : WatchReqC) (u : List w8) (p : Nat × Wire.FVal) :
    watchReqApplyK d { c with uf := u } p = (watchReqApplyK d c p).map fun c' => { c' with uf := u } := by
  unfold watchReqApplyK
  split <;> simp [WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr, Option.map_map,
    Function.comp_def]

theorem watchReqFold_setuf (d : Nat) (ks : List (Nat × Wire.FVal)) : ∀ (c : WatchReqC) (u : List w8),
    watchReqFold d (some { c with uf := u }) ks =
      (watchReqFold d (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [watchReqFold, List.foldl_cons, Option.bind_some]
    rw [watchReqApplyK_setuf]
    cases h : watchReqApplyK d c p with
    | none =>
      have h0 := watchReqFold_none d ks
      simp only [watchReqFold] at h0
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [watchReqFold] at this
      exact this

theorem watchReqDecodeW_nil (d : Nat) (c : WatchReqC) : watchReqDecodeW d c [] = some c := by
  simp [watchReqDecodeW, Wire.decode_nil, watchReqFold]

theorem watchReqDecodeD_nil (d : Nat) (c : WatchReqC) : watchReqDecodeD (d + 1) c [] = some c := by
  simp only [watchReqDecodeD]; exact watchReqDecodeW_nil _ c

/-- **The decoder's loop body**, on a non-empty input. -/
theorem watchReqDecodeD_step (d : Nat) (c : WatchReqC) (bs : List w8) (hne : bs ≠ []) :
    watchReqDecodeD (d + 1) c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match watchReqStep d c num wt r with
          | none => none
          | some (c', r') => watchReqDecodeD (d + 1) c' r' := by
  simp only [watchReqDecodeD]
  unfold watchReqDecodeW
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold watchReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : watchReqApplyK d c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode watchReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, watchReqFold, List.foldl_cons, ha]
            have := watchReqFold_none d p.1
            simp only [watchReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode watchReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, watchReqFold, List.foldl_cons, ha]
            have hu := watchReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (watchReqApplyK d · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode watchReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [watchReqFold_setuf d p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : watchReqFold d (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The levels and their unknown fields -/

/-- **Each level of a `WatchRequest`, its schema and unknown fields**: its own, its member's. -/
def watchReqULevels : Option WatchReqU → List (FieldSchema × List w8)
  | none => []
  | some (.create r) => [(watchCreateReqSchema, r.uf)]
  | some (.cancel r) => [(watchCancelReqSchema, r.uf)]
  | some (.progress r) => [(watchProgressReqSchema, r.uf)]

def watchReqLevels (c : WatchReqC) : List (FieldSchema × List w8) :=
  (watchReqSchema, c.uf) :: watchReqULevels c.req

/-- **The unknown fields of every level of a `WatchRequest` are as the decoder leaves them.** -/
def watchReqUfOk (c : WatchReqC) : Prop := ∀ p ∈ watchReqLevels c, ufWire p.1 p.2

def watchReqUUfOk (o : Option WatchReqU) : Prop := ∀ p ∈ watchReqULevels o, ufWire p.1 p.2

theorem watchReqUfOk_iff (c : WatchReqC) : watchReqUfOk c ↔ ufWire watchReqSchema c.uf ∧ watchReqUUfOk c.req := by
  simp [watchReqUfOk, watchReqUUfOk, watchReqLevels]

theorem watchReqUUfOk_none : watchReqUUfOk none := by
  intro p hp; simp [watchReqULevels] at hp
theorem watchReqUUfOk_create (r : WatchCreateReqC) :
    watchReqUUfOk (some (.create r)) ↔ ufWire watchCreateReqSchema r.uf := by
  simp [watchReqUUfOk, watchReqULevels]
theorem watchReqUUfOk_cancel (r : WatchCancelReqC) :
    watchReqUUfOk (some (.cancel r)) ↔ ufWire watchCancelReqSchema r.uf := by
  simp [watchReqUUfOk, watchReqULevels]
theorem watchReqUUfOk_progress (r : WatchProgressReqC) :
    watchReqUUfOk (some (.progress r)) ↔ ufWire watchProgressReqSchema r.uf := by
  simp [watchReqUUfOk, watchReqULevels]

/-! ## The round trip -/

theorem watchReq_recOk (num : Nat) (bs : List w8) (h1 : 1 ≤ num ∧ num ≤ 3) (h : bs.length < 2 ^ 64) :
    Wire.RecOk watchReqSchema (num, .len bs) := by
  refine ⟨h1.1, by simp; omega, ?_, h⟩
  have : num = 1 ∨ num = 2 ∨ num = 3 := by omega
  rcases this with rfl | rfl | rfl <;> simp [Wire.known, watchReqSchema, Wire.FVal.wt]

/-- **`PbModelDecode` at any positive depth decodes a `WatchRequest`'s encoding back to it.** -/
theorem watchReqDecodeD_enc (c : WatchReqC) (hu : watchReqUfOk c) (hs : watchReqSize c < 2 ^ 63) (d : Nat)
    (hd : 2 ≤ d) : watchReqDecodeD d watchReqEmpty (watchReqEnc c) = some c := by
  have hu' := (watchReqUfOk_iff c).1 hu
  obtain ⟨o, uf⟩ := c
  obtain ⟨hu0, hu1⟩ := hu'
  simp only at hu0 hu1
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hd' : d' ≠ 0 := by omega
  rcases o with _ | (r | r | r)
  · have hdec : Wire.decode watchReqSchema (watchReqEnc ⟨none, uf⟩) = some ([], uf) :=
      Wire.decode_encode (ks := []) (fun p hp => by simp at hp) hu0
    simp only [watchReqDecodeD, watchReqDecodeW, hdec, Option.bind_some]
    simp [watchReqFold, watchReqEmpty]
  · have hr : watchCreateReqSize r < 2 ^ 63 := by
      have := msgLen_gt (watchCreateReqSize r); simp only [watchReqSize, watchReqUSize] at hs; omega
    have hl : (watchCreateReqEnc r).length < 2 ^ 64 := by rw [watchCreateReqEnc_length]; omega
    have hdec : Wire.decode watchReqSchema (watchReqEnc ⟨some (.create r), uf⟩) =
        some ([(1, .len (watchCreateReqEnc r))], uf) :=
      Wire.decode_encode (ks := [(1, .len (watchCreateReqEnc r))]) (fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp; exact watchReq_recOk 1 _ (by omega) hl) hu0
    simp only [watchReqDecodeD, watchReqDecodeW, hdec, Option.bind_some]
    have e := watchCreateReqDecodeC_enc r ((watchReqUUfOk_create r).1 hu1) hr
    simp only [watchCreateReqDecodeC] at e
    simp [watchReqFold, watchReqApplyK, atDepth, hd', WatchReqC.createOr, watchReqEmpty, e]
  · have hr : watchCancelReqSize r < 2 ^ 63 := by
      have := msgLen_gt (watchCancelReqSize r); simp only [watchReqSize, watchReqUSize] at hs; omega
    have hl : (watchCancelReqEnc r).length < 2 ^ 64 := by rw [watchCancelReqEnc_length]; omega
    have hdec : Wire.decode watchReqSchema (watchReqEnc ⟨some (.cancel r), uf⟩) =
        some ([(2, .len (watchCancelReqEnc r))], uf) :=
      Wire.decode_encode (ks := [(2, .len (watchCancelReqEnc r))]) (fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp; exact watchReq_recOk 2 _ (by omega) hl) hu0
    simp only [watchReqDecodeD, watchReqDecodeW, hdec, Option.bind_some]
    have e := watchCancelReqDecodeC_enc r ((watchReqUUfOk_cancel r).1 hu1)
    simp only [watchCancelReqDecodeC] at e
    simp [watchReqFold, watchReqApplyK, atDepth, hd', WatchReqC.cancelOr, watchReqEmpty, e]
  · have hr : watchProgressReqSize r < 2 ^ 63 := by
      have := msgLen_gt (watchProgressReqSize r); simp only [watchReqSize, watchReqUSize] at hs; omega
    have hl : (watchProgressReqEnc r).length < 2 ^ 64 := by rw [watchProgressReqEnc_length]; omega
    have hdec : Wire.decode watchReqSchema (watchReqEnc ⟨some (.progress r), uf⟩) =
        some ([(3, .len (watchProgressReqEnc r))], uf) :=
      Wire.decode_encode (ks := [(3, .len (watchProgressReqEnc r))]) (fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp; exact watchReq_recOk 3 _ (by omega) hl) hu0
    simp only [watchReqDecodeD, watchReqDecodeW, hdec, Option.bind_some]
    have e := watchProgressReqDecodeC_enc r ((watchReqUUfOk_progress r).1 hu1)
    simp only [watchProgressReqDecodeC] at e
    simp [watchReqFold, watchReqApplyK, atDepth, hd', WatchReqC.progressOr, watchReqEmpty, e]

/-- **`proto.Unmarshal` decodes a `WatchRequest`'s encoding back to it.** -/
theorem watchReqDecodeC_enc (c : WatchReqC) (hu : watchReqUfOk c) (hs : watchReqSize c < 2 ^ 63) :
    watchReqDecodeC (watchReqEnc c) = some c :=
  watchReqDecodeD_enc c hu hs _ (by simp [pbRecursionLimit])

/-! ## One record (`PbModelDecodeField`) -/

theorem known_watchReq (num wt : Nat) :
    Wire.known watchReqSchema num wt = true ↔ (num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2 := by
  simp only [Wire.known, watchReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem watchReqStep_len (d : Nat) (c : WatchReqC) (num : Nat) (hn : num = 1 ∨ num = 2 ∨ num = 3)
    (bs : List w8) :
    watchReqStep d c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (watchReqApplyK d c (num, .len body)).map fun c' => (c', r) := by
  unfold watchReqStep
  have : Wire.known watchReqSchema num 2 = true := (known_watchReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem watchReqStep_unknown (d : Nat) (c : WatchReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2)) :
    watchReqStep d c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold watchReqStep
  have : Wire.known watchReqSchema num wt = false := by
    cases hk : Wire.known watchReqSchema num wt
    · rfl
    · exact absurd ((known_watchReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

theorem watchReqStep_drop {d : Nat} {c c' : WatchReqC} {num wt : Nat} {bs r : List w8}
    (h : watchReqStep d c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold watchReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : watchReqApplyK d c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

/-! ## The filters' bound -/

/-- **The create member's filters' count** (the specs' bound on it and the input:
`watchReqFLen c + bs.length < 2^63`, `WatchCreateRequest`'s `watchCreateReqFLen`). -/
def watchReqFLen (c : WatchReqC) : Nat := watchCreateReqFLen c.createOr

/-- **Decoding into a `WatchCreateRequest` adds at most as many filters as it has bytes.** -/
theorem watchCreateReqDecodeInto_flen : ∀ (n : Nat) (bs : List w8) (c c' : WatchCreateReqC), bs.length ≤ n →
    watchCreateReqDecodeInto c bs = some c' → watchCreateReqFLen c' ≤ watchCreateReqFLen c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [watchCreateReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [watchCreateReqDecodeInto_nil] at h
      cases h; simp
    rw [watchCreateReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : watchCreateReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, -⟩ := Wire.readTag_inv ht
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := watchCreateReqStep_flen hst
        have hsuf := (watchCreateReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

theorem watchReqFLen_create (c : WatchReqC) (r : WatchCreateReqC) :
    watchReqFLen { c with req := some (.create r) } = watchCreateReqFLen r := rfl
theorem watchReqFLen_cancel (c : WatchReqC) (r : WatchCancelReqC) :
    watchReqFLen { c with req := some (.cancel r) } = 0 := rfl
theorem watchReqFLen_progress (c : WatchReqC) (r : WatchProgressReqC) :
    watchReqFLen { c with req := some (.progress r) } = 0 := rfl

/-- **A record adds at most as many filters as it has bytes.** -/
theorem watchReqStep_flen {d : Nat} {c c1 : WatchReqC} {num wt : Nat} {r r1 : List w8}
    (h : watchReqStep d c num wt r = some (c1, r1)) :
    watchReqFLen c1 + r1.length ≤ watchReqFLen c + r.length := by
  by_cases hk : (num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    rw [watchReqStep_len d c num hn] at h
    cases hl : Wire.readLen r with
    | none => simp [hl] at h
    | some p =>
      obtain ⟨body, r'⟩ := p
      simp only [hl] at h
      obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
      have := Wire.readVarint_suffix hv
      have hbl : (r0.take m).length = m := by simp; omega
      rcases hn with rfl | rfl | rfl
      · simp only [watchReqApplyK, atDepth] at h
        split at h
        · simp at h
        cases hd : watchCreateReqDecodeInto c.createOr (r0.take m) with
        | none => simp [hd] at h
        | some x =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := watchCreateReqDecodeInto_flen _ _ _ _ (Nat.le_refl _) hd
          rw [hbl] at h1
          rw [watchReqFLen_create]
          simp only [watchReqFLen, List.length_drop] at h1 ⊢
          omega
      · simp only [watchReqApplyK, atDepth] at h
        split at h
        · simp at h
        cases hd : watchCancelReqDecodeInto c.cancelOr (r0.take m) with
        | none => simp [hd] at h
        | some x =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [watchReqFLen_cancel]
          simp only [List.length_drop]
          omega
      · simp only [watchReqApplyK, atDepth] at h
        split at h
        · simp at h
        cases hd : watchProgressReqDecodeInto c.progressOr (r0.take m) with
        | none => simp [hd] at h
        | some x =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [watchReqFLen_progress]
          simp only [List.length_drop]
          omega
  · rw [watchReqStep_unknown _ _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [watchReqFLen, WatchReqC.createOr]
      omega

/-- **A create member's decode within the bound**: the member decoded into (the current one, or an empty one),
its filters and a record's body together below `2^63` (`WatchCreateRequest.PbModelDecode`'s premise). -/
theorem watchReqDec_flen {c : WatchReqC} {bs body r : List w8} (h : watchReqFLen c + bs.length < 2 ^ 63)
    (hr : Wire.readLen bs = some (body, r)) (x : WatchCreateReqC) (hx : x = c.createOr) :
    watchCreateReqFLen x + body.length < 2 ^ 63 := by
  obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hr
  have := Wire.readVarint_suffix hv
  subst hx
  simp only [watchReqFLen, List.length_take] at h ⊢
  omega

/-! ## The decoded content's size -/

theorem watchReqSize_empty : watchReqSize watchReqEmpty = 0 := rfl
theorem watchCancelReqSize_empty : watchCancelReqSize watchCancelReqEmpty = 0 := by
  simp [watchCancelReqSize, watchCancelReqEmpty]
theorem watchProgressReqSize_empty : watchProgressReqSize watchProgressReqEmpty = 0 := rfl

theorem watchReq_createOr_le (c : WatchReqC) : msgLen (watchCreateReqSize c.createOr) ≤ watchReqUSize c.req + 2 := by
  rcases c with ⟨_ | (r | r | r), uf⟩ <;>
    simp [WatchReqC.createOr, watchReqUSize, watchCreateReqSize_empty, msgLen_zero]
theorem watchReq_cancelOr_le (c : WatchReqC) : msgLen (watchCancelReqSize c.cancelOr) ≤ watchReqUSize c.req + 2 := by
  rcases c with ⟨_ | (r | r | r), uf⟩ <;>
    simp [WatchReqC.cancelOr, watchReqUSize, watchCancelReqSize_empty, msgLen_zero]
theorem watchReq_progressOr_le (c : WatchReqC) :
    msgLen (watchProgressReqSize c.progressOr) ≤ watchReqUSize c.req + 2 := by
  rcases c with ⟨_ | (r | r | r), uf⟩ <;>
    simp [WatchReqC.progressOr, watchReqUSize, watchProgressReqSize_empty, msgLen_zero]

/-- One record's growth of a `WatchRequest`. -/
theorem watchReqStep_size (d : Nat)
    {c c1 : WatchReqC} {num wt : Nat} {r r1 : List w8} (h : watchReqStep d c num wt r = some (c1, r1)) :
    watchReqSize c1 + 2 * r1.length ≤ watchReqSize c + 2 * (varintSize (num * 8 + wt) + r.length) := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    rw [watchReqStep_len d c num hn] at h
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
      · simp only [watchReqApplyK, atDepth] at h
        split at h
        · simp at h
        cases hd : watchCreateReqDecodeInto c.createOr (r0.take m) with
        | none => simp [hd] at h
        | some x =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := watchCreateReqDecodeInto_size _ _ _ _ (Nat.le_refl _) hd
          rw [hbl] at h1
          have h2 := msgLen_grow _ _ m h1
          have h3 := watchReq_createOr_le c
          simp only [watchReqSize, watchReqUSize, List.length_drop] at h2 h3 ⊢
          omega
      · simp only [watchReqApplyK, atDepth] at h
        split at h
        · simp at h
        cases hd : watchCancelReqDecodeInto c.cancelOr (r0.take m) with
        | none => simp [hd] at h
        | some x =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := watchCancelReqDecodeInto_size _ _ _ _ (Nat.le_refl _) hd
          rw [hbl] at h1
          have h2 := msgLen_grow (watchCancelReqSize c.cancelOr) (watchCancelReqSize x) m (by omega)
          have h3 := watchReq_cancelOr_le c
          simp only [watchReqSize, watchReqUSize, List.length_drop] at h2 h3 ⊢
          omega
      · simp only [watchReqApplyK, atDepth] at h
        split at h
        · simp at h
        cases hd : watchProgressReqDecodeInto c.progressOr (r0.take m) with
        | none => simp [hd] at h
        | some x =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := watchProgressReqDecodeInto_size _ _ _ _ (Nat.le_refl _) hd
          rw [hbl] at h1
          have h2 := msgLen_grow (watchProgressReqSize c.progressOr) (watchProgressReqSize x) m (by omega)
          have h3 := watchReq_progressOr_le c
          simp only [watchReqSize, watchReqUSize, List.length_drop] at h2 h3 ⊢
          omega
  · rw [watchReqStep_unknown _ _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [watchReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem watchReqDecodeD_size (d : Nat) : ∀ (n : Nat) (bs : List w8) (c c' : WatchReqC), bs.length ≤ n →
    watchReqDecodeD d c bs = some c' → watchReqSize c' ≤ watchReqSize c + 2 * bs.length := by
  cases d with
  | zero => intro _ _ _ _ _ h; simp [watchReqDecodeD] at h
  | succ d =>
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [watchReqDecodeD_nil] at h
    cases h; simp
  | succ n ihn =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [watchReqDecodeD_nil] at h
      cases h; simp
    rw [watchReqDecodeD_step d c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : watchReqStep d c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hs1 := watchReqStep_size d hst
        have hsuf := (watchReqStep_drop hst).2
        have := ihn r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `WatchRequest` is at most twice its bytes** (`WatchCreateRequest`'s enums). -/
theorem watchReqDecodeC_size {bs : List w8} {c : WatchReqC} (h : watchReqDecodeC bs = some c) :
    watchReqSize c ≤ 2 * bs.length := by
  have := watchReqDecodeD_size _ bs.length bs watchReqEmpty c (Nat.le_refl _) h
  rw [watchReqSize_empty] at this; omega

/-! ## The decoded content's validity -/

theorem watchCancelReqDecodeInto_ufOk {c c' : WatchCancelReqC} {bs : List w8}
    (hc : ufWire watchCancelReqSchema c.uf)
    (h : watchCancelReqDecodeInto c bs = some c') : ufWire watchCancelReqSchema c'.uf := by
  unfold watchCancelReqDecodeInto at h
  cases hd : Wire.decode watchCancelReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    exact ufWire_append hc (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))

theorem watchProgressReqDecodeInto_ufOk {c c' : WatchProgressReqC} {bs : List w8}
    (hc : ufWire watchProgressReqSchema c.uf)
    (h : watchProgressReqDecodeInto c bs = some c') : ufWire watchProgressReqSchema c'.uf := by
  unfold watchProgressReqDecodeInto at h
  cases hd : Wire.decode watchProgressReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    exact ufWire_append hc (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))

theorem watchReqApplyK_valid (d : Nat) {c c1 : WatchReqC} {p : Nat × Wire.FVal} (hc : watchReqUUfOk c.req)
    (h : watchReqApplyK d c p = some c1) : watchReqUUfOk c1.req := by
  unfold watchReqApplyK at h
  split at h
  · simp only [atDepth] at h; split at h; · simp at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine (watchReqUUfOk_create x).2 (watchCreateReqDecodeInto_uf ?_ hx)
    rcases c with ⟨_ | (r | r | r), uf⟩ <;> simp [WatchReqC.createOr, watchCreateReqEmpty] at hc ⊢
    · exact .nil
    · exact (watchReqUUfOk_create r).1 hc
    all_goals exact .nil
  · simp only [atDepth] at h; split at h; · simp at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine (watchReqUUfOk_cancel x).2 (watchCancelReqDecodeInto_ufOk ?_ hx)
    rcases c with ⟨_ | (r | r | r), uf⟩ <;> simp [WatchReqC.cancelOr, watchCancelReqEmpty] at hc ⊢
    · exact .nil
    · exact .nil
    · exact (watchReqUUfOk_cancel r).1 hc
    · exact .nil
  · simp only [atDepth] at h; split at h; · simp at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine (watchReqUUfOk_progress x).2 (watchProgressReqDecodeInto_ufOk ?_ hx)
    rcases c with ⟨_ | (r | r | r), uf⟩ <;> simp [WatchReqC.progressOr, watchProgressReqEmpty] at hc ⊢
    · exact .nil
    · exact .nil
    · exact .nil
    · exact (watchReqUUfOk_progress r).1 hc
  · cases h; exact hc

theorem watchReqDecodeD_valid (d : Nat) (c : WatchReqC) (bs : List w8) (c' : WatchReqC)
    (h : watchReqDecodeD d c bs = some c') (hc : watchReqUfOk c) : watchReqUfOk c' := by
  cases d with
  | zero => simp [watchReqDecodeD] at h
  | succ d =>
  simp only [watchReqDecodeD, watchReqDecodeW] at h
  cases hd : Wire.decode watchReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : watchReqFold d (some c) p.1 with
    | none => simp [hf] at h
    | some c2 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hfold : ∀ (ks : List (Nat × Wire.FVal)) (a b : WatchReqC), watchReqUUfOk a.req →
          watchReqFold d (some a) ks = some b → watchReqUUfOk b.req := by
        intro ks
        induction ks with
        | nil => intro a b ha hb; simp [watchReqFold] at hb; subst hb; exact ha
        | cons q ks ihk =>
          intro a b ha hb
          simp only [watchReqFold, List.foldl_cons, Option.bind_some] at hb
          cases h1 : watchReqApplyK d a q with
          | none =>
            rw [h1] at hb
            have := watchReqFold_none d ks
            simp only [watchReqFold] at this
            rw [this] at hb; cases hb
          | some a1 =>
            rw [h1] at hb
            exact ihk a1 b (watchReqApplyK_valid d ha h1) hb
      have hc' := (watchReqUfOk_iff c).1 hc
      refine (watchReqUfOk_iff _).2 ⟨?_, hfold p.1 c c2 hc'.2 hf⟩
      exact ufWire_append hc'.1 (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))

theorem watchReqDecodeC_valid {bs : List w8} {c : WatchReqC} (h : watchReqDecodeC bs = some c) : watchReqUfOk c :=
  watchReqDecodeD_valid _ _ _ _ h (by
    intro p hp; simp [watchReqEmpty, watchReqLevels, watchReqULevels] at hp; subst hp; exact .nil)

end EtcdPb
end EtcdGrove
end Perennial
