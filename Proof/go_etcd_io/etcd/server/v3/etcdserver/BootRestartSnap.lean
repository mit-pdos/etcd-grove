/-
(bootstrap restart S5, 2026-12-03, eighth session; #34's restart plan, `notes/bootstrap-restart-s5.md`, steps 22-27)
**The restart's snapshot and entries, into `bootstrapRaft`'s WAL arm.**

The snapshot (steps 22-25, `bootstrap.go:107-115`): `bootstrapBackend` leaves `s.wal.snapshot` at its wire content
(`ownSnapCC`, its metadata at the files' base, the conf state cloned from the WAL record, maybe with unknown
fields); `bootstrap` reads the backend's conf state (`buildConfStateFromV3store`, a fresh `cs`) and stores `&cs`
into the metadata's `ConfState` field, dropping the old pointer. `snapCC_meta_open` opens the snapshot at its
metadata pointer, `smCC_setCS` at the metadata's `ConfState` field (each with the wand that closes it at the new
content), `csOptCC_of_ownCSM` turns the fresh conf state's cell (`csOwn_of_struct`) into the content form, and
`snapArg_of_cc` gives what `bootstrapRaft`'s WAL arm takes (`snapArg … (walSnapCS σ cs)`; the fresh conf state has
no unknown fields, `snapOptCC_snapOpt`).

The entries (step 27): `bootstrapWALFromSnapshot` returns the read's entries as the WAL's objects
(`walEntsIn walSrvP`: frozen contents whose wraps are the read's entries), `bootstrapRaft` takes them sized at their
unwrapped models (`entsPtsZ true`). `walReadAllOk_ents_mem`: the read's entries are entries of a `Save` record of the
history; `entryEncC_entBytes`: two contents with valid unknown fields and the same encoding have the same bytes
(protobuf's round trip, `Wire.decode_encode`); `entsPtsZ_of_walEntsIn`: so the read's objects are sized when every
`Save` record's entry is the wrap of a sized content **with valid unknown fields** (the files' fact `walEntsSized`, which
says the latter since G10, `notes/bootstrap-restart-s5.md`).
Lean-first; defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.OpenWalDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseRestartStor
public import Proof.go_etcd_io.etcd.server.v3.storage.WalHistLemmas
public import Proof.go_etcd_io.raft.v3.PbContentOwn
public import Proof.go_etcd_io.raft.v3.PbSized
public import Proof.go_etcd_io.raft.v3.PbWireRaft
public import Proof.go_etcd_io.raft.v3.PbEntryTypeCore
public import Proof.go_etcd_io.raft.v3.InvPbSnapSet

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- **The read's entries are entries of the history's `Save` records** (`walReadAt`'s fold starts with none). -/
theorem walReadAllOk_ents_mem {I : WalHist} {cut : Nat} {s : w64 × w64} {σr : StorContents}
    (h : WalEnc.walReadAllOk I cut s σr) :
    ∀ e ∈ σr.ents, ∃ (hs : HardStateM) (es : List EntryM), WalOpG.save hs es ∈ I ∧ e ∈ es := by
  obtain ⟨k, -, -, -, hat⟩ := h
  unfold WalEnc.walReadAt at hat
  intro e he
  rcases walFoldChkFrom_ents_sub hat e he with h0 | ⟨hs, es, h1, h2⟩
  · cases h0
  · refine ⟨hs, es, ?_, h2⟩
    have h3 := (List.mem_filter.1 h1).1
    exact List.mem_of_mem_drop (walLive_mem h3)

/-- **Two contents with valid unknown fields and the same encoding have the same bytes** (protobuf's round trip:
the same records and unknown fields, `Wire.decode_encode`; the same data, `entDecodeRaw_enc`). -/
theorem entryEncC_entBytes {c c' : EntryC} (hu : ufWire entrySchema c.uf) (hu' : ufWire entrySchema c'.uf)
    (hd : ∀ d, c.data = some d → d.length < 2 ^ 64) (hd' : ∀ d, c'.data = some d → d.length < 2 ^ 64)
    (he : entryEncC c = entryEncC c') : entBytes c = entBytes c' := by
  have h1 := Wire.decode_encode (entryRecs_ok c.type c.term c.index c.data hd) hu
  have h2 := Wire.decode_encode (entryRecs_ok c'.type c'.term c'.index c'.data hd') hu'
  have he' : Wire.encode (entryRecs c.type c.term c.index c.data) c.uf =
      Wire.encode (entryRecs c'.type c'.term c'.index c'.data) c'.uf := he
  rw [he', h2] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  have d1 := entDecodeRaw_enc c.type c.term c.index c.data c.uf hu hd
  have d2 := entDecodeRaw_enc c'.type c'.term c'.index c'.data c'.uf hu' hd'
  have hb : entryEncRaw c.type c.term c.index c.data c.uf = entryEncRaw c'.type c'.term c'.index c'.data c'.uf := he
  rw [hb, d2] at d1
  simp only [Option.some.injEq, Prod.mk.injEq] at d1
  unfold entBytes
  rw [d1.2.2.2, h1.2]

/-- A sized content's data is shorter than `2 ^ 64`. -/
theorem entSizeOk_data {c : EntryC} (h : entSizeOk c) : ∀ d, c.data = some d → d.length < 2 ^ 64 := by
  intro d hd
  unfold entSizeOk entBytes entBytesMax at h
  rw [hd] at h
  simp only [Option.getD_some] at h
  omega

/-- A content below `2 ^ 48` bytes has its data shorter than `2 ^ 64`. -/
theorem entrySize_data {c : EntryC} (h : entrySize c < 2 ^ 48) : ∀ d, c.data = some d → d.length < 2 ^ 64 := by
  intro d hd
  simp only [entrySize, hd] at h
  omega

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The snapshot at its metadata pointer** (see the file header): the field, the metadata, and the wand closing
the snapshot at a new metadata content. -/
theorem snapCC_meta_open (sp : Loc) (m : SnapMetaC) :
    ownSnapCC (GF := GF) sp (DFrac.own 1) ⟨none, some m, []⟩ ⊢
      ∃ pm : Loc, ⌜sp ≠ null⌝ ∗ sp.[raftpb.Snapshot, go!"Metadata"] ↦ pm ∗ smPtsCC pm (DFrac.own 1) m ∗
        (∀ m' : SnapMetaC, sp.[raftpb.Snapshot, go!"Metadata"] ↦ pm -∗ smPtsCC pm (DFrac.own 1) m' -∗
          ownSnapCC sp (DFrac.own 1) ⟨none, some m', []⟩) := by
  unfold ownSnapCC
  simp only [smOptCC]
  iintro ⟨%ds, %pm, %Hnn, HD, Hd, HM, Hm, #Hpb⟩
  iexists pm
  isplitr
  · ipureintro; exact Hnn
  isplitl [HM]
  · iexact HM
  isplitl [Hm]
  · iexact Hm
  iintro %m' HM Hm'
  iexists ds, pm
  isplitr
  · ipureintro; exact Hnn
  iframe HD Hd HM Hm' Hpb

/-- **The metadata at its `ConfState` field** (see the file header): the field, and the wand closing the metadata
at a new conf-state pointer and content (the old content dropped). -/
theorem smCC_setCS (pm : Loc) (m : SnapMetaC) :
    smPtsCC (GF := GF) pm (DFrac.own 1) m ⊢
      ∃ pc : Loc, ⌜pm ≠ null⌝ ∗ pm.[raftpb.SnapshotMetadata, go!"ConfState"] ↦ pc ∗
        (∀ pc' : Loc, ∀ co : Option CSC, pm.[raftpb.SnapshotMetadata, go!"ConfState"] ↦ pc' -∗
          csOptCC pc' (DFrac.own 1) co -∗ smPtsCC pm (DFrac.own 1) ⟨co, m.index, m.term, m.uf⟩) := by
  unfold smPtsCC
  iintro ⟨%pc, %pi, %pt, %Hnn, HC, -, HI, Hi, HT, Ht, #Hpb⟩
  iexists pc
  isplitr
  · ipureintro; exact Hnn
  isplitl [HC]
  · iexact HC
  iintro %pc' %co HC' Hc'
  iexists pc', pi, pt
  isplitr
  · ipureintro; exact Hnn
  iframe HC' Hc' HI Hi HT Ht Hpb

/-- **A fresh owned conf state at its content** (no unknown fields). -/
theorem csOptCC_of_ownCSM (p : Loc) (c : ConfStateM) :
    ownCSM (GF := GF) p (DFrac.own 1) c ⊢
      ∃ cc : CSC, csOptCC p (DFrac.own 1) (some cc) ∗ ⌜cc.model = c ∧ cc.uf = []⌝ := by
  iintro H
  icases csPts_csPtsCC p (DFrac.own 1) c false $$ H with ⟨%cc, Hcc, %hcc⟩
  iexists cc
  simp only [csOptCC]
  isplitl [Hcc]
  · ileft; iexact Hcc
  · ipureintro; exact hcc

/-- **The restart's snapshot is `bootstrapRaft`'s argument** (see the file header): at the files' base, its conf
state the fresh one, with no unknown fields. -/
theorem snapArg_of_cc (sp : Loc) (cc : CSC) (σ : StorContents) (hu : cc.uf = []) :
    ownSnapCC (GF := GF) sp (DFrac.own 1) ⟨none, some ⟨some cc, some σ.base.index', some σ.base.term', []⟩, []⟩ ⊢
      snapArg sp (DFrac.own 1) (walSnapCS σ cc.model) := by
  iintro H
  ihave H : snapOptCC (GF := GF) sp (DFrac.own 1)
      (some ⟨none, some ⟨some cc, some σ.base.index', some σ.base.term', []⟩, []⟩) $$ [H]
  · simp only [snapOptCC]; iexact H
  ihave H := snapOptCC_snapOpt sp (DFrac.own 1)
      (some ⟨none, some ⟨some cc, some σ.base.index', some σ.base.term', []⟩, []⟩)
      (by
        intro s hs m hm c hc
        simp only [Option.mem_def, Option.some.injEq] at hs
        subst hs
        simp only [Option.mem_def, Option.some.injEq] at hm
        subst hm
        simp only [Option.mem_def, Option.some.injEq] at hc
        subst hc
        exact hu) $$ H
  simp only [snapOpt, Option.map_some]
  iunfold snapArg
  ileft
  isplitr
  · ipureintro; rfl
  iExactEq H
  rfl

/-- **The read's objects, sized at their unwrapped models** (see the file header). -/
theorem walEntsIn_entRZ (esL : List Loc) (es : List EntryM)
    (hsz : ∀ e ∈ es, ∃ c : EntryC, e = walEntW c ∧ ufWire entrySchema c.uf ∧ entSizeOk c) :
    WalFs.walEntsIn (GF := GF) walSrvP esL es ⊢
      [∗list] l;e ∈ esL;(es.map walEntUnwrap), entRZ true l e := by
  unfold WalFs.walEntsIn
  refine (BigSepL2.bigSepL2_mono ?_).trans (BigSepL2.bigSepL2_map_right walEntUnwrap).2
  intro k l e _ hk
  have hem := List.mem_of_getElem? hk
  obtain ⟨c', hc', hu', hs'⟩ := hsz e hem
  show walEntInW l e ⊢ entRZ true l (walEntUnwrap e)
  unfold walEntInW entRZ
  iintro ⟨%c, #H, %hc⟩
  obtain ⟨he, hu, -, hlt⟩ := hc
  have henc : entryEncC c = entryEncC c' := congrArg EntryM.Data' (he.symm.trans hc')
  have hb := entryEncC_entBytes hu hu' (entrySize_data hlt) (entSizeOk_data hs') henc
  iexists c
  iframe H
  ipureintro
  refine ⟨?_, fun _ => ?_⟩
  · rw [he, walEntUnwrap_W hu hlt]
  · unfold entSizeOk; rw [hb]; exact hs'

/-- (4(b) P18-1) **The read's entries are well-formed and sized** when the history's `Save` records are
(`walEntsSized`): what `walEntsIn_entRZ` takes. -/
theorem walReadAllOk_entsSized {H : List (WalOpG WalEnt)} {cut : Nat} {s : w64 × w64} {σr : StorContents}
    (hW : walEntsSized H) (hrd : WalEnc.walReadAllOk (H.map WalOpG.toM) cut s σr) :
    ∀ e ∈ σr.ents, ∃ c : EntryC, e = walEntW c ∧ ufWire entrySchema c.uf ∧ entSizeOk c := by
  intro e he
  obtain ⟨hs, es, h1, h2⟩ := walReadAllOk_ents_mem hrd e he
  exact hW hs es h1 e h2

/-- **The read's entries for `bootstrapRaft`** (see the file header): the read-only slice of the WAL's objects, sized
at the files' entries, when the history's `Save` records are sized with valid unknown fields. -/
theorem entsPtsZ_of_walEntsIn (esl : GoSlice) (esL : List Loc) (H : List (WalOpG WalEnt)) (cut : Nat)
    (s : w64 × w64) (σr σ : StorContents) (hW : walEntsSized H)
    (hrd : WalEnc.walReadAllOk (H.map WalOpG.toM) cut s σr) (hents : σr.ents.map walEntUnwrap = σ.ents) :
    (esl ↦*□ esL ∗ WalFs.walEntsIn (GF := GF) walSrvP esL σr.ents : IProp GF) ⊢
      entsPtsZ true esl DFrac.discard σ.ents := by
  have hsz : ∀ e ∈ σr.ents, ∃ c : EntryC, e = walEntW c ∧ ufWire entrySchema c.uf ∧ entSizeOk c := by
    intro e he
    obtain ⟨hs, es, h1, h2⟩ := walReadAllOk_ents_mem hrd e he
    exact hW hs es h1 e h2
  iintro ⟨#Hsl, Hes⟩
  iunfold entsPtsZ
  iexists esL
  isplitr
  · iexact Hsl
  rw [← hents]
  iapply walEntsIn_entRZ esL σr.ents hsz $$ Hes

end defs

end EtcdGrove
end Perennial
