/-
**The encoder side of `raftpb.ConfChangeSingle`'s, `ConfChange`'s and `ConfChangeV2`'s generated
methods** (#37 stage S3d, `PbModelSize`, `PbModelAppend`, `PbModelMergeFrom`, `PbModelClone`): the
vocabulary of their specs beyond the decoder's (`PbConfChangeDec.lean`), as `Entry`'s (`PbEntryEnc.lean`).

- `ccsPtsC l dq c` (`cc1PtsC`, `cc2PtsC`): a message at `l` holding exactly the content `c` (each
  field's presence, the unknown fields), its fields at `dq`; the scalars' cells and `Context`'s bytes
  frozen (`optCell`, `bytesC`), a `ConfChangeV2`'s changes frozen at their contents. At `DFrac.discard`,
  the frozen message. Unlike `ccPtsCC` (`PbContentOwn.lean`, `cellRO`), presence is kept: the encoding
  depends on it.
- `ccsSize`, `cc1Size`, `cc2Size`: `PbModelSize`'s formula (protobuf-go's `sizePointer`), field by field;
  `ccsEncC`, `cc1EncC`, `cc2EncC`: the encoding (`Wire.encode` of the set fields in number order, a
  change as a length-delimited record of its own encoding, then the unknown fields), of that length
  (`ccsEncC_length`, ...); `…EncC_unfold`: the encoding as the generated `PbModelAppend` writes it.
- `ccsMergeC c src` (`cc1MergeC`, `cc2MergeC`): protobuf-go's `mergePointer` of `src` into `c` (each
  field set in `src` overwrites, `Context` a fresh non-nil copy, a `ConfChangeV2`'s changes appended,
  each merged into a fresh change, `src`'s unknown fields appended); `…MergeC_empty`: merged into the
  empty message (a clone), it is `src`.
-/
module

public import Proof.go_etcd_io.raft.v3.PbConfChangeDec
public import Proof.go_etcd_io.raft.v3.PbContentOwn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

/-! ## The pure side -/

section pure
variable [GooseExts]


/-- A `bytes` field's size, `none` absent. -/
def optLenSize : Option (List w8) → Nat
  | none => 0
  | some bs => 1 + varintSize bs.length + bs.length

/-- **`ConfChangeSingle.PbModelSize`'s value**: `type`, `node_id`, the unknown fields. -/
def ccsSize (c : CCSC) : Nat :=
  optVarintSize (c.type.map enumVarint) + optVarintSize (c.nodeId.map fun v => (uint.Z v).toNat) +
  c.uf.length

/-- **`ConfChange.PbModelSize`'s value**: `id`, `type`, `node_id`, `context`, the unknown fields. -/
def cc1Size (c : CC1C) : Nat :=
  optVarintSize (c.id.map fun v => (uint.Z v).toNat) + optVarintSize (c.type.map enumVarint) +
  optVarintSize (c.nodeId.map fun v => (uint.Z v).toNat) + optLenSize c.context + c.uf.length

/-- **`ConfChangeV2.PbModelSize`'s value**: `transition`, each change as a length-delimited record,
`context`, the unknown fields. -/
def cc2Size (c : CC2C) : Nat :=
  optVarintSize (c.transition.map enumVarint) +
  (c.changes.map fun ch => 1 + varintSize (ccsSize ch) + ccsSize ch).sum +
  optLenSize c.context + c.uf.length

/-- A `ConfChangeSingle`'s records: `type` 1, `node_id` 2, each iff present. -/
def ccsRecs (c : CCSC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun t => .varint (enumVarint t)) c.type ++ Wire.optF 2 (fun v => .varint v.toNat) c.nodeId

/-- **A `ConfChangeSingle`'s encoding.** -/
def ccsEncC (c : CCSC) : List w8 := Wire.encode (ccsRecs c) c.uf

/-- **A `ConfChange`'s encoding** (`cc1EncRaw`, `PbWireRaft.lean`). -/
def cc1EncC (c : CC1C) : List w8 := cc1EncRaw c.id c.type c.nodeId c.context c.uf

/-- A `ConfChangeV2`'s records: `transition` 1, each change a record 2 of its encoding, `context` 3. -/
def cc2Recs (c : CC2C) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun t => .varint (enumVarint t)) c.transition ++
    c.changes.map (fun ch => (2, .len (ccsEncC ch))) ++ Wire.optF 3 .len c.context

/-- **A `ConfChangeV2`'s encoding.** -/
def cc2EncC (c : CC2C) : List w8 := Wire.encode (cc2Recs c) c.uf

/-- An `int32` enum's varint as `PbModelSize`/`PbModelAppend` compute it (sign-extended to 64 bits). -/
theorem enumNat_eq (t : w32) : (uint.Z (W64 (sint.Z t))).toNat = enumVarint t := by
  simp [enumVarint]

theorem toNat_eq (v : w64) : (uint.Z v).toNat = v.toNat := by
  simp

theorem varint_record_length (num n : Nat) (h : num * 8 < 128) :
    (Wire.record num (.varint n)).length = 1 + varintSize n := by
  simp only [Wire.record, Wire.FVal.wt, Wire.FVal.payload, List.length_append]
  rw [Wire.tag_length_small _ _ (by omega)]
  rfl

theorem len_record_length (num : Nat) (bs : List w8) (h : num * 8 + 2 < 128) :
    (Wire.record num (.len bs)).length = 1 + varintSize bs.length + bs.length := by
  simp only [Wire.record, Wire.FVal.wt, Wire.FVal.payload, List.length_append]
  rw [Wire.tag_length_small _ _ (by omega)]
  simp [varintSize]
  omega

/-- **A `ConfChangeSingle`'s encoding has `PbModelSize`'s length.** -/
theorem ccsEncC_length (c : CCSC) : (ccsEncC c).length = ccsSize c := by
  rcases c with ⟨ty, nd, uf⟩
  simp only [ccsEncC, ccsSize, ccsRecs, Wire.encode_length, Wire.encFields_append]
  cases ty <;> cases nd <;>
    simp [Wire.optF, Wire.encFields, optVarintSize, varint_record_length]

/-- **A `ConfChange`'s encoding has `PbModelSize`'s length.** -/
theorem cc1EncC_length (c : CC1C) : (cc1EncC c).length = cc1Size c := by
  rcases c with ⟨id, ty, nd, ctx, uf⟩
  simp only [cc1EncC, cc1EncRaw, cc1Size, cc1Recs, Wire.encode_length, Wire.encFields_append]
  cases id <;> cases ty <;> cases nd <;> cases ctx <;>
    simp [Wire.optF, Wire.encFields, optVarintSize, optLenSize, varint_record_length,
      len_record_length] <;> omega

theorem encFields_changes (chs : List CCSC) :
    (Wire.encFields (chs.map fun ch => (2, Wire.FVal.len (ccsEncC ch)))).length =
      (chs.map fun ch => 1 + varintSize (ccsSize ch) + ccsSize ch).sum := by
  induction chs with
  | nil => rfl
  | cons ch chs ih =>
    simp only [List.map_cons, Wire.encFields, List.length_append, List.sum_cons, ih]
    rw [len_record_length _ _ (by omega), ccsEncC_length]

/-- **A `ConfChangeV2`'s encoding has `PbModelSize`'s length.** -/
theorem cc2EncC_length (c : CC2C) : (cc2EncC c).length = cc2Size c := by
  rcases c with ⟨tr, chs, ctx, uf⟩
  simp only [cc2EncC, cc2Size, cc2Recs, Wire.encode_length, Wire.encFields_append,
    List.length_append, encFields_changes]
  cases tr <;> cases ctx <;>
    simp [Wire.optF, Wire.encFields, optVarintSize, optLenSize, varint_record_length,
      len_record_length]

/-- **`ccsEncC` field by field**, as `PbModelAppend` writes it. -/
theorem ccsEncC_unfold (c : CCSC) :
    ccsEncC c =
      (match c.type with | none => [] | some t => Wire.tag 1 0 ++ varintEnc (enumVarint t)) ++
      (match c.nodeId with | none => [] | some v => Wire.tag 2 0 ++ varintEnc v.toNat) ++ c.uf := by
  rcases c with ⟨ty, nd, uf⟩
  cases ty <;> cases nd <;>
    simp [ccsEncC, ccsRecs, Wire.encode, Wire.encFields, Wire.optF, Wire.record, Wire.FVal.wt,
      Wire.FVal.payload]

/-- **`cc1EncC` field by field**, as `PbModelAppend` writes it. -/
theorem cc1EncC_unfold (c : CC1C) :
    cc1EncC c =
      (match c.id with | none => [] | some v => Wire.tag 1 0 ++ varintEnc v.toNat) ++
      (match c.type with | none => [] | some t => Wire.tag 2 0 ++ varintEnc (enumVarint t)) ++
      (match c.nodeId with | none => [] | some v => Wire.tag 3 0 ++ varintEnc v.toNat) ++
      (match c.context with
        | none => [] | some d => Wire.tag 4 2 ++ (varintEnc d.length ++ d)) ++ c.uf := by
  rcases c with ⟨id, ty, nd, ctx, uf⟩
  cases id <;> cases ty <;> cases nd <;> cases ctx <;>
    simp [cc1EncC, cc1EncRaw, cc1Recs, Wire.encode, Wire.encFields, Wire.optF, Wire.record,
      Wire.FVal.wt, Wire.FVal.payload]

/-- The changes' records, as `ConfChangeV2.PbModelAppend` writes them: each its tag, its length, its
encoding. -/
def ccsChangesEnc (chs : List CCSC) : List w8 :=
  (chs.map fun ch => Wire.tag 2 2 ++ varintEnc (ccsEncC ch).length ++ ccsEncC ch).flatten

theorem ccsChangesEnc_snoc (chs : List CCSC) (ch : CCSC) :
    ccsChangesEnc (chs ++ [ch]) =
      ccsChangesEnc chs ++ (Wire.tag 2 2 ++ varintEnc (ccsEncC ch).length ++ ccsEncC ch) := by
  simp [ccsChangesEnc]

/-- **`cc2EncC` field by field**, as `PbModelAppend` writes it. -/
theorem cc2EncC_unfold (c : CC2C) :
    cc2EncC c =
      (match c.transition with | none => [] | some t => Wire.tag 1 0 ++ varintEnc (enumVarint t)) ++
      ccsChangesEnc c.changes ++
      (match c.context with
        | none => [] | some d => Wire.tag 3 2 ++ (varintEnc d.length ++ d)) ++ c.uf := by
  rcases c with ⟨tr, chs, ctx, uf⟩
  have hch : ∀ chs : List CCSC,
      Wire.encFields (chs.map fun ch => (2, Wire.FVal.len (ccsEncC ch))) = ccsChangesEnc chs := by
    intro chs
    induction chs with
    | nil => rfl
    | cons ch chs ih =>
      simp only [List.map_cons, Wire.encFields, ih, ccsChangesEnc, List.flatten_cons]
      simp [Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  simp only [cc2EncC, cc2Recs, Wire.encode, Wire.encFields_append, hch]
  cases tr <;> cases ctx <;>
    simp [Wire.encFields, Wire.optF, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

/-- **A change holding `src` merged into one holding `c`.** -/
def ccsMergeC (c src : CCSC) : CCSC :=
  ⟨src.type.or c.type, src.nodeId.or c.nodeId, c.uf ++ src.uf⟩

/-- **A `ConfChange` holding `src` merged into one holding `c`.** -/
def cc1MergeC (c src : CC1C) : CC1C :=
  ⟨src.id.or c.id, src.type.or c.type, src.nodeId.or c.nodeId, src.context.or c.context,
    c.uf ++ src.uf⟩

/-- **A `ConfChangeV2` holding `src` merged into one holding `c`**: each source change merged into a
fresh change and appended. -/
def cc2MergeC (c src : CC2C) : CC2C :=
  ⟨src.transition.or c.transition, c.changes ++ src.changes.map (ccsMergeC ccsEmpty),
    src.context.or c.context, c.uf ++ src.uf⟩

theorem ccsMergeC_empty (src : CCSC) : ccsMergeC ccsEmpty src = src := by
  rcases src with ⟨t, n, u⟩
  simp [ccsMergeC, ccsEmpty, Option.or_none]

theorem cc1MergeC_empty (src : CC1C) : cc1MergeC cc1Empty src = src := by
  rcases src with ⟨i, t, n, x, u⟩
  simp [cc1MergeC, cc1Empty, Option.or_none]

theorem cc2MergeC_empty (src : CC2C) : cc2MergeC cc2Empty src = src := by
  rcases src with ⟨t, chs, x, u⟩
  simp only [cc2MergeC, cc2Empty, Option.or_none, List.nil_append]
  congr 1
  conv => rhs; rw [← List.map_id chs]
  apply List.map_congr_left
  intro ch _
  exact ccsMergeC_empty ch

/-- A `ConfChangeV2`'s changes all hold unknown fields as the decoder leaves them. -/
def cc2ChUf (c : CC2C) : Prop := ∀ ch ∈ c.changes, ufWire ccsSchema ch.uf

theorem cc2ApplyK_chUf {cd : Nat} {c c' : CC2C} {pr : Nat × Wire.FVal}
    (h : cc2ApplyK cd c pr = some c') (hc : cc2ChUf c) : cc2ChUf c' := by
  unfold cc2ApplyK at h
  split at h
  · split at h
    · split at h
      · simp at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨ch, hch, rfl⟩ := h
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hc x hx
        · exact ccsDecodeC_uf hch
    · simp at h; subst h; exact hc
  · simp at h; subst h; exact hc

theorem foldlM_cc2ApplyK_chUf (cd : Nat) (ks : List (Nat × Wire.FVal)) : ∀ (c c' : CC2C),
    ks.foldlM (cc2ApplyK cd) c = some c' → cc2ChUf c → cc2ChUf c' := by
  induction ks with
  | nil => intro c c' h hc; simp at h; subst h; exact hc
  | cons q ks ih =>
    intro c c' h hc
    rw [List.foldlM_cons] at h
    cases h1 : cc2ApplyK cd c q with
    | none => simp [h1] at h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' h (cc2ApplyK_chUf h1 hc)

/-- **The changes `proto.Unmarshal` decodes into a `ConfChangeV2`** hold their unknown fields as the
decoder leaves them. -/
theorem cc2DecodeC_chUf {bs : List w8} {c : CC2C} (h : cc2DecodeC bs = some c) : cc2ChUf c := by
  unfold cc2DecodeC cc2DecodeInto at h
  cases hd : Wire.decode cc2Schema bs with
  | none => simp [hd] at h
  | some q =>
    simp only [hd, Option.bind_some] at h
    cases hf : q.1.foldlM (cc2ApplyK 9999) cc2Empty with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      exact foldlM_cc2ApplyK_chUf 9999 q.1 cc2Empty c' hf (by intro x hx; cases hx)

end pure

/-! ## The messages at their contents -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **A `*ConfChangeSingle` at `dq` holding exactly `c`** (see the file header). -/
def ccsPtsC (l : Loc) (dq : DFrac) (c : CCSC) : IProp GF :=
  iprop(∃ (pt pn : Loc),
    ⌜l ≠ null⌝ ∗
    l.[raftpb.ConfChangeSingle, go!"Type"] ↦{dq} pt ∗ optCell pt c.type ∗
    l.[raftpb.ConfChangeSingle, go!"NodeId"] ↦{dq} pn ∗ optCell pn c.nodeId ∗
    pbMsg raftpb.ConfChangeSingle l c.uf)

/-- **A `*ConfChange` at `dq` holding exactly `c`** (see the file header). -/
def cc1PtsC (l : Loc) (dq : DFrac) (c : CC1C) : IProp GF :=
  iprop(∃ (pi pt pn : Loc) (cs : GoSlice),
    ⌜l ≠ null⌝ ∗
    l.[raftpb.ConfChange, go!"Id"] ↦{dq} pi ∗ optCell pi c.id ∗
    l.[raftpb.ConfChange, go!"Type"] ↦{dq} pt ∗ optCell pt c.type ∗
    l.[raftpb.ConfChange, go!"NodeId"] ↦{dq} pn ∗ optCell pn c.nodeId ∗
    l.[raftpb.ConfChange, go!"Context"] ↦{dq} cs ∗ bytesC cs c.context ∗
    pbMsg raftpb.ConfChange l c.uf)

/-- **A `*ConfChangeV2` at `dq` holding exactly `c`**, its changes frozen (see the file header). -/
def cc2PtsC (l : Loc) (dq : DFrac) (c : CC2C) : IProp GF :=
  iprop(∃ (pt : Loc) (sc : GoSlice) (ls : List Loc) (cs : GoSlice),
    ⌜l ≠ null⌝ ∗
    l.[raftpb.ConfChangeV2, go!"Transition"] ↦{dq} pt ∗ optCell pt c.transition ∗
    l.[raftpb.ConfChangeV2, go!"Changes"] ↦{dq} sc ∗ sc ↦*{dq} ls ∗
      ([∗list] q;ch ∈ ls;c.changes, ccsPtsC q DFrac.discard ch) ∗
    l.[raftpb.ConfChangeV2, go!"Context"] ↦{dq} cs ∗ bytesC cs c.context ∗
    pbMsg raftpb.ConfChangeV2 l c.uf)

theorem cc1PtsC_ne_null (l : Loc) (dq : DFrac) (c : CC1C) :
    cc1PtsC (GF := GF) l dq c ⊢ ⌜l ≠ null⌝ := by
  unfold cc1PtsC
  iintro ⟨%pi, %pt, %pn, %cs, %Hnn, -⟩
  ipureintro; exact Hnn

instance ccsPtsC_persistent (l : Loc) (c : CCSC) :
    Persistent (ccsPtsC (GF := GF) l DFrac.discard c) := by
  unfold ccsPtsC; infer_instance

/-- Folding `ccsPtsC` back from its fields (the methods' proofs open it). -/
theorem ccsPtsC_fold (l : Loc) (dq : DFrac) (c : CCSC) (pt pn : Loc) (hl : l ≠ null) :
    (l.[raftpb.ConfChangeSingle, go!"Type"] ↦{dq} pt : IProp GF) -∗ optCell pt c.type -∗
    l.[raftpb.ConfChangeSingle, go!"NodeId"] ↦{dq} pn -∗ optCell pn c.nodeId -∗
    pbMsg raftpb.ConfChangeSingle l c.uf -∗ ccsPtsC l dq c := by
  iintro HT HTc HN HNc Hpb
  unfold ccsPtsC
  iexists pt, pn
  iframe
  ipureintro; exact hl

/-- **A change's size cache is fresh, for good** (persistent): the flag of its `pbMsg` invariant set to
its size (`pbFresh`). Left by an uncached `PbModelSize` of the frozen change. -/
def ccsFresh (l : Loc) (c : CCSC) : IProp GF :=
  pbFresh raftpb.ConfChangeSingle l c.uf (ccsSize c)

instance ccsFresh_persistent (l : Loc) (c : CCSC) : Persistent (ccsFresh (GF := GF) l c) := by
  unfold ccsFresh; infer_instance

theorem ccsSize_eq (c : CCSC) : ccsSize c = ccsSizeR c.type c.nodeId c.uf := rfl

/-- A change's two field cells at `dq` (what its size proof holds when it stores the cache). -/
def ccsFieldsAt (l : Loc) (dq : DFrac) (pt pn : Loc) (t : Option w32) (nd : Option w64) : IProp GF :=
  iprop(l.[raftpb.ConfChangeSingle, go!"Type"] ↦{dq} pt ∗ optCell pt t ∗
    l.[raftpb.ConfChangeSingle, go!"NodeId"] ↦{dq} pn ∗ optCell pn nd)

theorem ccsFieldsAt_mk (l : Loc) (dq : DFrac) (pt pn : Loc) (t : Option w32) (nd : Option w64) :
    (l.[raftpb.ConfChangeSingle, go!"Type"] ↦{dq} pt : IProp GF) -∗ optCell pt t -∗
      l.[raftpb.ConfChangeSingle, go!"NodeId"] ↦{dq} pn -∗ optCell pn nd -∗
      ccsFieldsAt l dq pt pn t nd := by
  iintro HT HTc HN HNc
  unfold ccsFieldsAt
  iframe

/-- **The fields at any fraction agree with every carrier of the change** (`pbCacheSt_store`'s `hag`). -/
theorem ccsFieldsAt_agree (l : Loc) (dq : DFrac) (pt pn : Loc) (t : Option w32) (nd : Option w64)
    (uf : List w8) :
    ccsFieldsAt (GF := GF) l dq pt pn t nd ⊢
      ∀ n, pbCells raftpb.ConfChangeSingle l uf n -∗ ⌜n = ccsSizeR t nd uf⌝ ∗ ccsFieldsAt l dq pt pn t nd := by
  simp only [pbCells_ccs]
  unfold ccsFieldsAt
  iintro ⟨HT, #HTc, HN, #HNc⟩ %n Hc
  icases Hc with ⟨%t', %nd', Hc, %Hn⟩
  ihave ⟨HT, HN, %Ha⟩ := ccsCells_agree_dq l t' t nd' nd dq pt pn $$ Hc HT HTc HN HNc
  obtain ⟨e1, e2⟩ := Ha
  subst e1 e2
  iframe HT HN HTc HNc
  ipureintro; exact Hn.symm

/-- **Frozen fields are a carrier of the change** (`pbCacheSt_store`'s `hset`). -/
theorem ccsFieldsAt_cells (l : Loc) (pt pn : Loc) (t : Option w32) (nd : Option w64) (uf : List w8) :
    ccsFieldsAt (GF := GF) l DFrac.discard pt pn t nd ⊢
      pbCells raftpb.ConfChangeSingle l uf (ccsSizeR t nd uf) ∗ ccsFieldsAt l DFrac.discard pt pn t nd := by
  rw [pbCells_ccs]
  unfold ccsFieldsAt
  iintro ⟨#HT, #HTc, #HN, #HNc⟩
  iframe HT HTc HN HNc
  iexists t, nd
  isplitl
  · unfold ccsCells
    iexists pt, pn
    iframe HT HTc HN HNc
  · ipureintro; rfl

/-- Folding `cc1PtsC` back from its fields. -/
theorem cc1PtsC_fold (l : Loc) (dq : DFrac) (c : CC1C) (pi pt pn : Loc) (cs : GoSlice)
    (hl : l ≠ null) :
    (l.[raftpb.ConfChange, go!"Id"] ↦{dq} pi : IProp GF) -∗ optCell pi c.id -∗
    l.[raftpb.ConfChange, go!"Type"] ↦{dq} pt -∗ optCell pt c.type -∗
    l.[raftpb.ConfChange, go!"NodeId"] ↦{dq} pn -∗ optCell pn c.nodeId -∗
    l.[raftpb.ConfChange, go!"Context"] ↦{dq} cs -∗ bytesC cs c.context -∗
    pbMsg raftpb.ConfChange l c.uf -∗ cc1PtsC l dq c := by
  iintro HI HIc HT HTc HN HNc HC HCc Hpb
  unfold cc1PtsC
  iexists pi, pt, pn, cs
  iframe
  ipureintro; exact hl

/-- Folding `cc2PtsC` back from its fields. -/
theorem cc2PtsC_fold (l : Loc) (dq : DFrac) (c : CC2C) (pt : Loc) (sc : GoSlice) (ls : List Loc)
    (cs : GoSlice) (hl : l ≠ null) :
    (l.[raftpb.ConfChangeV2, go!"Transition"] ↦{dq} pt : IProp GF) -∗ optCell pt c.transition -∗
    l.[raftpb.ConfChangeV2, go!"Changes"] ↦{dq} sc -∗ sc ↦*{dq} ls -∗
    ([∗list] q;ch ∈ ls;c.changes, ccsPtsC q DFrac.discard ch) -∗
    l.[raftpb.ConfChangeV2, go!"Context"] ↦{dq} cs -∗ bytesC cs c.context -∗
    pbMsg raftpb.ConfChangeV2 l c.uf -∗ cc2PtsC l dq c := by
  iintro HT HTc HS Hs Hch HC HCc Hpb
  unfold cc2PtsC
  iexists pt, sc, ls, cs
  iframe
  ipureintro; exact hl

end defs

/-! ## The decoded conf changes, frozen as today's forms (`proto.Unmarshal`'s posts) -/

section freeze
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem pbSchemaOf_confChange : pbSchemaOf raftpb.ConfChange.ty = ccSchema := by
  unfold pbSchemaOf raftpb.Entry.ty raftpb.Message.ty raftpb.Snapshot.ty raftpb.SnapshotMetadata.ty
    raftpb.ConfState.ty raftpb.HardState.ty raftpb.ConfChange.ty
  simp

theorem pbSchemaOf_confChangeSingle : pbSchemaOf raftpb.ConfChangeSingle.ty = ccsSchema := by
  unfold pbSchemaOf raftpb.Entry.ty raftpb.Message.ty raftpb.Snapshot.ty raftpb.SnapshotMetadata.ty
    raftpb.ConfState.ty raftpb.HardState.ty raftpb.ConfChange.ty raftpb.ConfChangeSingle.ty
  simp

theorem pbSchemaOf_confChangeV2 : pbSchemaOf raftpb.ConfChangeV2.ty = cc2Schema := by
  unfold pbSchemaOf raftpb.Entry.ty raftpb.Message.ty raftpb.Snapshot.ty raftpb.SnapshotMetadata.ty
    raftpb.ConfState.ty raftpb.HardState.ty raftpb.ConfChange.ty raftpb.ConfChangeSingle.ty
    raftpb.ConfChangeV2.ty
  simp

/-- What a `ConfChange` holding `c` reads as (its getters: an absent field as zero). -/
def cc1Model (c : CC1C) : ConfChangeM := ⟨c.type.getD 0, c.nodeId.getD 0, c.context.getD [], c.id.getD 0⟩

/-- What a `ConfChangeSingle` holding `c` reads as. -/
def ccsModel (c : CCSC) : ConfChangeSingleM := ⟨c.type.getD 0, c.nodeId.getD 0⟩

/-- What a `ConfChangeV2` holding `c` reads as. -/
def cc2Model (c : CC2C) : ConfChangeV2M :=
  ⟨c.transition.getD 0, c.changes.map ccsModel, c.context.getD []⟩

/-- **A decoded `ConfChange`, frozen**: today's `ownConfChange` at its getters' values (cells and
`Context` persisted, the hidden fields into `pbMsg`). -/
theorem cc1DecSt_own (l : Loc) (c : CC1C) (hu : ufWire ccSchema c.uf) (E : CoPset) :
    cc1DecSt (GF := GF) l c ⊢ |={E}=> ownConfChange l (DFrac.own 1) (cc1Model c) := by
  unfold cc1DecSt ownConfChange
  iintro ⟨%v, Hl, Hi, Ht, Hn, Hd, Hu, -⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨HS, HT, HN, HC, HI, HU, HSC, -⟩
  ihave Hpb : |={E}=> pbMsg raftpb.ConfChange l c.uf $$ [HS HSC HU Hu]
  · iapply (pbMsg_alloc _ _ _ _ _ _ _ (by
      rw [show PbGoType.goTy raftpb.ConfChange = raftpb.ConfChange.ty from rfl, pbSchemaOf_confChange]
      exact hu))
    iframe
  imod Hpb with #Hpb
  imod PbDec.cellOwn_freeze _ _ $$ Ht with #Ht
  imod PbDec.cellOwn_freeze _ _ $$ Hn with #Hn
  imod PbDec.cellOwn_freeze _ _ $$ Hi with #Hi
  imod PbDec.bytesOwn_freeze _ _ $$ Hd with #Hd
  ihave #Ht' := optCell_cellRO _ _ $$ Ht
  ihave #Hn' := optCell_cellRO _ _ $$ Hn
  ihave #Hi' := optCell_cellRO _ _ $$ Hi
  ihave #Hd' := bytesC_ro _ _ $$ Hd
  imodintro
  iexists v.Type', v.NodeId', v.Id', v.Context', c.uf
  simp only [cc1Model]
  iframe
  iframe Ht' Hn' Hi' Hd' Hpb
  ipureintro; exact Hnn

/-- **A decoded `ConfChangeSingle`, frozen**: today's read-only `ccsRO` at its getters' values. -/
theorem ccsDecSt_ro (l : Loc) (c : CCSC) (hu : ufWire ccsSchema c.uf) (E : CoPset) :
    ccsDecSt (GF := GF) l c ⊢ |={E}=> ccsRO l (ccsModel c) := by
  unfold ccsDecSt ccsRO ccsPts
  iintro ⟨%v, Hl, Ht, Hn, Hu, -⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨HS, HT, HN, HU, HSC, -⟩
  ihave Hpb : |={E}=> pbMsg raftpb.ConfChangeSingle l c.uf $$ [HS HSC HU Hu]
  · iapply (pbMsg_alloc _ _ _ _ _ _ _ (by
      rw [show PbGoType.goTy raftpb.ConfChangeSingle = raftpb.ConfChangeSingle.ty from rfl,
        pbSchemaOf_confChangeSingle]
      exact hu))
    iframe
  imod Hpb with #Hpb
  imod PbDec.cellOwn_freeze _ _ $$ Ht with #Ht
  imod PbDec.cellOwn_freeze _ _ $$ Hn with #Hn
  ihave #Ht' := optCell_cellRO _ _ $$ Ht
  ihave #Hn' := optCell_cellRO _ _ $$ Hn
  imod (typedPointsto_dfractional (GF := GF) _ v.Type').dfractional_persist _ $$ HT with #HT
  imod (typedPointsto_dfractional (GF := GF) _ v.NodeId').dfractional_persist _ $$ HN with #HN
  imodintro
  iexists v.Type', v.NodeId', c.uf
  simp only [ccsModel]
  iframe HT HN Ht' Hn' Hpb
  ipureintro; exact Hnn

theorem ccsDecSts_ro (E : CoPset) : ∀ (ls : List Loc) (cs : List CCSC),
    (∀ c ∈ cs, ufWire ccsSchema c.uf) →
    ([∗list] q;ch ∈ ls;cs, ccsDecSt (GF := GF) q ch) ⊢
      |={E}=> [∗list] q;c ∈ ls;cs.map ccsModel, ccsRO q c
  | [], [], _ => by
    iintro -; imodintro
    simp only [List.map_nil]
    iapply BigSepL2.bigSepL2_nil.2; iempintro
  | [], _ :: _, _ => false_elim
  | _ :: _, [], _ => false_elim
  | q :: qs, ch :: chs, hu => by
    iintro ⟨H, Hr⟩
    imod ccsDecSt_ro q ch (hu ch (List.mem_cons_self ..)) E $$ H with #H
    imod ccsDecSts_ro E qs chs (fun c hc => hu c (List.mem_cons_of_mem _ hc)) $$ Hr with Hr
    imodintro
    simp only [List.map_cons]
    iframe Hr
    iexact H

/-- **A decoded `ConfChangeV2`, frozen**: today's `ownConfChangeV2` at its getters' values (its changes
frozen as `ccsRO`, the changes slice owned, `Context` and the cells persisted, the hidden fields into
`pbMsg`). -/
theorem cc2DecSt_own (l : Loc) (c : CC2C) (hu : ufWire cc2Schema c.uf) (hch : cc2ChUf c) (E : CoPset) :
    cc2DecSt (GF := GF) l c ⊢ |={E}=> ownConfChangeV2 l (DFrac.own 1) (cc2Model c) := by
  unfold cc2DecSt ownConfChangeV2
  iintro ⟨%v, %ls, Hl, Ht, Hch, -, Hchs, Hd, Hu, -⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨HS, HT, HCh, HC, HU, HSC, -⟩
  ihave Hpb : |={E}=> pbMsg raftpb.ConfChangeV2 l c.uf $$ [HS HSC HU Hu]
  · iapply (pbMsg_alloc _ _ _ _ _ _ _ (by
      rw [show PbGoType.goTy raftpb.ConfChangeV2 = raftpb.ConfChangeV2.ty from rfl,
        pbSchemaOf_confChangeV2]
      exact hu))
    iframe
  imod Hpb with #Hpb
  imod PbDec.cellOwn_freeze _ _ $$ Ht with #Ht
  imod PbDec.bytesOwn_freeze _ _ $$ Hd with #Hd
  imod ccsDecSts_ro E ls c.changes hch $$ Hchs with #Hchs
  ihave #Ht' := optCell_cellRO _ _ $$ Ht
  ihave #Hd' := bytesC_ro _ _ $$ Hd
  imodintro
  iexists v.Transition', v.Changes', ls, v.Context', c.uf
  simp only [cc2Model]
  iframe
  iframe Ht' Hchs Hd' Hpb
  ipureintro; exact Hnn

/-- **Today's conf change content form at a presence** (`ccPtsCC`'s `cellRO` cells and `Context` bytes
read at some presence: `cellRO_optCell`, `ownSlice_bytesC`). -/
theorem ccPtsCC_cc1PtsC (p : Loc) (dq : DFrac) (m : ConfChangeM) (uf : List w8) :
    ccPtsCC (GF := GF) (interface.mkOk (go.GoType.PointerType raftpb.ConfChange.ty) #p) dq (.v1 m uf) ⊢
      ∃ c : CC1C, cc1PtsC p dq c ∗ ⌜cc1Model c = m ∧ c.uf = uf⌝ := by
  simp only [ccPtsCC]
  iintro ⟨%p', %pt, %pn, %pi, %cs, %Hc, HT, #cT, HN, #cN, HI, #cI, HC, #Hcs, #Hpb⟩
  obtain ⟨he, Hnn⟩ := Hc
  have hp : p' = p := by
    have h2 : (#p' : val) = #p := by simpa [interface.mkOk] using he.symm
    exact GoGlobalContext.intoVal_inj_loc h2
  subst hp
  ihave ⟨%oT, #oT', %hT⟩ := cellRO_optCell pt m.type $$ cT
  ihave ⟨%oN, #oN', %hN⟩ := cellRO_optCell pn m.nodeId $$ cN
  ihave ⟨%oI, #oI', %hI⟩ := cellRO_optCell pi m.id $$ cI
  ihave ⟨%oC, #oC', %hC⟩ := ownSlice_bytesC cs m.context $$ Hcs
  iexists ⟨oI, oT, oN, oC, uf⟩
  isplitl
  · iapply (cc1PtsC_fold p' dq ⟨oI, oT, oN, oC, uf⟩ pi pt pn cs Hnn) $$ HI oI' HT oT' HN oN' HC oC' Hpb
  ipureintro
  refine ⟨?_, rfl⟩
  obtain ⟨a, b, d, e⟩ := m
  simp only [cc1Model] at *
  rw [← hT, ← hN, ← hI, ← hC]; rfl

/-- **A `ConfChange` at a presence is today's content form** at its getters' values. -/
theorem cc1PtsC_ccPtsCC (p : Loc) (dq : DFrac) (c : CC1C) :
    cc1PtsC (GF := GF) p dq c ⊢
      ccPtsCC (interface.mkOk (go.GoType.PointerType raftpb.ConfChange.ty) #p) dq (.v1 (cc1Model c) c.uf) := by
  unfold cc1PtsC
  iintro ⟨%pi, %pt, %pn, %cs, %Hnn, HI, #HIc, HT, #HTc, HN, #HNc, HC, #HCc, #Hpb⟩
  ihave #cT := optCell_cellRO pt c.type $$ HTc
  ihave #cN := optCell_cellRO pn c.nodeId $$ HNc
  ihave #cI := optCell_cellRO pi c.id $$ HIc
  ihave #cC := bytesC_ro cs c.context $$ HCc
  simp only [ccPtsCC, cc1Model]
  iexists p, pt, pn, pi, cs
  iframe
  iframe cT cN cI cC Hpb
  ipureintro; exact ⟨rfl, Hnn⟩

/-- A `ConfChange`'s unknown fields are as the decoder leaves them, and its `Context` a slice's. -/
theorem cc1PtsC_wf (p : Loc) (dq : DFrac) (c : CC1C) :
    cc1PtsC (GF := GF) p dq c ⊢ ⌜ufWire ccSchema c.uf ∧ ∀ x, c.context = some x → x.length < 2 ^ 64⌝ := by
  unfold cc1PtsC
  iintro ⟨%pi, %pt, %pn, %cs, %Hnn, -, -, -, -, -, -, -, #HCc, #Hpb⟩
  ihave %Hu := pbMsg_ufWire _ _ _ $$ Hpb
  ihave #Hd := bytesC_ro cs c.context $$ HCc
  ihave %Hl := ownSlice_len _ _ _ $$ Hd
  ipureintro
  refine ⟨by rw [show PbGoType.goTy raftpb.ConfChange = raftpb.ConfChange.ty from rfl,
    pbSchemaOf_confChange] at Hu; exact Hu, ?_⟩
  intro x hx
  rw [hx] at Hl
  simp only [Option.getD_some] at Hl
  have := Hl.1
  have h2 : sint.nat cs.len < 2 ^ 63 := by word
  omega

end freeze

section pure2
variable [GooseExts]

/-- **A `ConfChange`'s encoding is at most `ccLenMax`** (every field counted present). -/
theorem cc1EncC_le (c : CC1C) : (cc1EncC c).length ≤ ccLenMax (.v1 (cc1Model c) c.uf) := by
  rw [cc1EncC_length]
  rcases c with ⟨id, ty, nd, ctx, uf⟩
  have h0 : varintSize 0 = 1 := by simp [varintSize, varintEnc]
  have hu : ∀ x : w64, (uint.Z x).toNat = x.toNat := fun x => by simp
  have hn : ∀ x : w64, uint.nat x = x.toNat := fun x => by simp
  simp only [cc1Size, ccLenMax, cc1Model, fieldVarintSize, enumWire, lenSize, enumNat_eq]
  cases id <;> cases ty <;> cases nd <;> cases ctx <;>
    simp [optVarintSize, optLenSize, h0, hu, hn] <;> omega

end pure2

end EtcdGrove
end Perennial
