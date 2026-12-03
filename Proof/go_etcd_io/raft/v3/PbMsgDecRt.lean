/-
**The content-level round trips of raft's message decoders** (#37 S5, 2026-12-03): an encoding decodes back to
exactly its content, at every level of `raftpb.Message`, when the unknown fields are as the decoder leaves them
(`ufWire`) and the nested encodings fit (`Wire.decode_encode`, through `PbDecRaw.lean`'s folds of the records):

- `csDecodeInto_csEncC`: a `ConfState` (`csEncC`), in `PbConfStateRt.lean`;
- `smDecodeInto_metaEncC`, `snapDecodeInto_snapEncC`: a `SnapshotMetadata` (`metaEncC`), a `Snapshot`
  (`snapEncC`), decoded into the empty one at a depth that reaches the conf state;
- `msgDecodeInto_msgEncC`, `msgDecodeC_msgEncC`: a `Message` without responses (`msgEncC`, what
  `MsgMarshals` allows), its entries by `entDecodeC_enc`.

What `PbCodecOk`'s `PbModelUnmarshal` conjunct at `pbMessageC` needs (rafthttp's `PbMessageCodecOk.lean`). Pure.
-/
module

public import Proof.go_etcd_io.raft.v3.PbDecRaw
public import Proof.go_etcd_io.raft.v3.PbConfStateRt
public import Proof.go_etcd_io.raft.v3.PbEntryDecSize
public import Proof.go_etcd_io.raft.v3.PbMsgEnc

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3 PbDec

section pure
variable [GooseExts]

/-! ## `SnapshotMetadata` and `Snapshot` -/

/-- **A metadata's encoding decodes back to exactly it** (its conf state by `csDecodeInto_csEncC`), at a
depth that reaches the conf state. -/
theorem smDecodeInto_metaEncC (cd : Nat) (hcd : cd ≠ 0) (m : SnapMetaC)
    (hu : ∀ q ∈ metaLevels (some m), ufWire q.1 q.2) (hl : metaSize m < 2 ^ 64) :
    smDecodeInto cd smEmpty (metaEncC m) = some m := by
  have hu0 : ufWire metaSchema m.uf := hu (metaSchema, m.uf) (by simp [metaLevels])
  have hc : ∀ b, m.confState.map csEncC = some b → b.length < 2 ^ 64 := by
    intro b hb
    rcases hcs : m.confState with _ | cs
    · simp [hcs] at hb
    · simp only [hcs, Option.map_some, Option.some.injEq] at hb
      subst hb
      rw [csEncC_length]
      rcases m with ⟨cs', ix, tm, uf⟩
      simp only at hcs; subst hcs
      simp only [metaSize, lenSize] at hl
      omega
  rw [smDecodeInto, metaEncC, metaEncRaw, Wire.decode_encode (metaRecs_ok _ _ _ hc) hu0]
  rcases m with ⟨cs, ix, tm, uf⟩
  cases cs with
  | none =>
    cases ix <;> cases tm <;>
      simp [metaRecs, Wire.optF, smApplyK, smEmpty, Wire.lastVarint]
  | some w =>
    have hw : ufWire csSchema w.uf := hu (csSchema, w.uf) (by simp [metaLevels, csLevels])
    have hd : csDecodeInto csEmpty (csEncC w) = some w := csDecodeInto_csEncC w hw
    cases ix <;> cases tm <;>
      simp [metaRecs, Wire.optF, smApplyK, smEmpty, Wire.lastVarint, hd, hcd]

/-- **A snapshot's encoding decodes back to exactly it** (its metadata by `smDecodeInto_metaEncC`), at a
depth that reaches the conf state. -/
theorem snapDecodeInto_snapEncC (cd : Nat) (hcd : 2 ≤ cd) (s : SnapC)
    (hu : ∀ q ∈ snapLevels (some s), ufWire q.1 q.2) (hl : snapSize s < 2 ^ 64) :
    snapDecodeInto cd snapEmpty (snapEncC s) = some s := by
  have hu0 : ufWire snapSchema s.uf := hu (snapSchema, s.uf) (by simp [snapLevels])
  rcases s with ⟨dt, md, uf⟩
  have hd : ∀ b, dt = some b → b.length < 2 ^ 64 := by
    intro b hb; subst hb
    simp only [snapSize, optBytesSize, lenSize] at hl
    omega
  have hm : ∀ b, md.map metaEncC = some b → b.length < 2 ^ 64 := by
    intro b hb
    rcases hmd : md with _ | m
    · simp [hmd] at hb
    · simp only [hmd, Option.map_some, Option.some.injEq] at hb
      subst hb
      rw [metaEncC_length]
      simp only [snapSize, hmd, lenSize] at hl
      omega
  rw [snapDecodeInto, snapEncC, snapEncRaw, Wire.decode_encode (snapRecs_ok _ _ hd hm) hu0]
  simp only
  cases md with
  | none =>
    cases dt <;> simp [snapRecs, Wire.optF, snapApplyK, snapEmpty, Wire.lastLen]
  | some m =>
    have hmu : ∀ q ∈ metaLevels (some m), ufWire q.1 q.2 := by
      intro q hq; exact hu q (by simp only [snapLevels, List.mem_cons]; exact Or.inr hq)
    have hms : metaSize m < 2 ^ 64 := by
      simp only [snapSize, lenSize] at hl
      omega
    have hdm : smDecodeInto (cd - 1) smEmpty (metaEncC m) = some m :=
      smDecodeInto_metaEncC (cd - 1) (by omega) m hmu hms
    have hcd0 : cd ≠ 0 := by omega
    cases dt <;> simp [snapRecs, Wire.optF, snapApplyK, snapEmpty, Wire.lastLen, hdm, hcd0]

/-! ## `Message` -/

theorem entsFold_entryEncC (cd : Nat) (hcd : cd ≠ 0) : ∀ (es : List EntryC),
    (∀ e ∈ es, ufWire entrySchema e.uf ∧ entrySize e < 2 ^ 64) →
    entsFold cd (es.map entryEncC) = some es
  | [] => fun _ => rfl
  | e :: es => by
    intro h
    have he := h e (by simp)
    have hd : ∀ d, e.data = some d → d.length < 2 ^ 64 := by
      intro d hd
      have := he.2
      simp only [entrySize, hd] at this
      omega
    rw [List.map_cons, entsFold_cons]
    simp only [hcd, ite_false, entDecodeC_enc e he.1 hd, Option.bind_some,
      entsFold_entryEncC cd hcd es (fun x hx => h x (by simp [hx])), Option.map_some]

theorem lastVarint_opt64 (o : Option w64) :
    (((o.map fun v => Wire.FVal.varint v.toNat).toList.filterMap FVal.asVarint).getLast?.map
      (BitVec.ofNat 64)) = o := by
  cases o <;> simp [FVal.asVarint]

theorem lastVarint_optEnum (o : Option w32) :
    (((o.map fun t => Wire.FVal.varint (enumVarint t)).toList.filterMap FVal.asVarint).getLast?.map
      (BitVec.ofNat 32)) = o := by
  cases o <;> simp [FVal.asVarint, ofNat_enumVarint]

theorem lastVarint_optBool (o : Option Bool) :
    (((o.map fun b => Wire.FVal.varint (boolVarint b)).toList.filterMap FVal.asVarint).getLast?.map
      (· != 0)) = o := by
  cases o <;> simp [FVal.asVarint, boolVarint_ne]

theorem filterMap_asLen_opt (o : Option (List w8)) :
    (o.map Wire.FVal.len).toList.filterMap FVal.asLen = o.toList := by
  cases o <;> simp [FVal.asLen]

/-- **A message's encoding decodes back to exactly it**, without responses (`MsgMarshals`), at a depth
that reaches the conf state: its entries by `entDecodeC_enc`, its snapshot by `snapDecodeInto_snapEncC`. -/
theorem msgDecodeInto_msgEncC (cd : Nat) (hcd : 3 ≤ cd) (f : MsgFC)
    (hu : ∀ q ∈ f.levels, ufWire q.1 q.2) (hl : f.size < 2 ^ 64) :
    msgDecodeInto cd msgEmpty (msgEncC (.mk f [])) = some (.mk f []) := by
  have hu0 : ufWire msgSchema f.uf := hu (msgSchema, f.uf) (by simp [MsgFC.levels])
  have hents : ∀ e ∈ f.entries, ufWire entrySchema e.uf ∧ entrySize e < 2 ^ 64 := by
    intro e he
    refine ⟨hu (entrySchema, e.uf) (by
      simp only [MsgFC.levels, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨e, he, rfl⟩)), ?_⟩
    have h1 : lenSize (entrySize e) ≤ (f.entries.map fun e => lenSize (entrySize e)).sum :=
      nat_le_sum_of_mem (List.mem_map_of_mem (f := fun e => lenSize (entrySize e)) he)
    simp only [MsgFC.size, lenSize] at hl h1
    omega
  have he : ∀ b ∈ f.entries.map entryEncC, b.length < 2 ^ 64 := by
    intro b hb
    obtain ⟨e, hm, rfl⟩ := List.mem_map.1 hb
    rw [entryEncC_length]; exact (hents e hm).2
  have hs : ∀ b, f.snapshot.map snapEncC = some b → b.length < 2 ^ 64 := by
    intro b hb
    rcases hsn : f.snapshot with _ | s
    · simp [hsn] at hb
    · simp only [hsn, Option.map_some, Option.some.injEq] at hb
      subst hb
      rw [snapEncC_length]
      simp only [MsgFC.size, hsn, lenSize] at hl
      omega
  have hc : ∀ b, f.context = some b → b.length < 2 ^ 64 := by
    intro b hb
    simp only [MsgFC.size, hb, optBytesSize, lenSize] at hl
    omega
  have hes : entsFold cd (f.entries.map entryEncC) = some f.entries :=
    entsFold_entryEncC cd (by omega) f.entries hents
  have hsn : subFold (snapDecodeInto (cd - 1)) snapEmpty cd (f.snapshot.map snapEncC).toList none =
      some f.snapshot := by
    rcases hsn : f.snapshot with _ | s
    · rfl
    · have hsu : ∀ q ∈ snapLevels (some s), ufWire q.1 q.2 := by
        intro q hq
        exact hu q (by
          simp only [MsgFC.levels, List.mem_cons, List.mem_append, hsn]
          exact Or.inr hq)
      have hss : snapSize s < 2 ^ 64 := by
        simp only [MsgFC.size, hsn, lenSize] at hl
        omega
      have hd := snapDecodeInto_snapEncC (cd - 1) (by omega) s hsu hss
      simp only [Option.map_some, Option.toList_some]
      rw [subFold_cons _ _ _ _ _ _ (by omega)]
      simp [hd, subFold]
  rw [msgDecodeInto_eq]
  unfold msgDecodeWith
  simp only [msgEncC, respsEncC, msgEncRaw]
  rw [Wire.decode_encode (msgRecs_ok _ _ _ _ _ _ _ _ _ _ _ _ _ [] he hs hc (by simp)) hu0]
  simp only [Option.bind_some]
  rw [foldlM_msgApplyKW_eq]
  obtain ⟨h1, h2, h3, h4, h5, h6, h8, h10, h11, h12, h13, -, -⟩ :=
    foldl_msgScal (msgRecs f.type f.to f.frm f.term f.logTerm f.index (f.entries.map entryEncC) f.commit
      (f.snapshot.map snapEncC) f.reject f.rejectHint f.context f.vote []) msgFEmpty
  simp only [allLen_fvals, lastVarint_fvals, lastLen_fvals, msgRecs, fvals_append, fvals_map,
    fvals_optF] at h1 h2 h3 h4 h5 h6 h8 h10 h11 h12 h13 ⊢
  simp only [Nat.reduceEqDiff, ite_true, ite_false, List.append_nil, List.nil_append,
    filterMap_asLen_map, filterMap_asLen_opt, lastVarint_opt64, lastVarint_optEnum, lastVarint_optBool]
    at h1 h2 h3 h4 h5 h6 h8 h10 h11 h12 h13 ⊢
  simp only [msgEmpty, MsgT.f_mk, MsgT.resps_mk, List.nil_append]
  rw [hes]
  simp only [Option.bind_some]
  rw [show (msgFEmpty.snapshot) = none from rfl, hsn]
  simp only [Option.bind_some]
  rw [show respsFold (msgRec cd) cd [] = some [] from rfl]
  simp only [Option.map_some, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk, Option.some.injEq, MsgT.mk.injEq,
    and_true]
  rw [h1, h2, h3, h4, h5, h6, h8, h10, h11, h12, h13]
  rcases f with ⟨ty, tt, fr, te, lt, ix, es, co, vo, sn, rj, rh, cx, uf⟩
  cases cx <;> simp [msgFEmpty]

/-- **`proto.Unmarshal` decodes a message's encoding back to exactly it** (no responses, the unknown fields
valid at every level, its size below `2^64`). -/
theorem msgDecodeC_msgEncC (f : MsgFC) (hu : ∀ q ∈ f.levels, ufWire q.1 q.2) (hl : f.size < 2 ^ 64) :
    msgDecodeC (msgEncC (.mk f [])) = some (.mk f []) :=
  msgDecodeInto_msgEncC 9999 (by decide) f hu hl

end pure

end EtcdGrove
end Perennial
