/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__ReadAll.lean` (W3/W5 of
`notes/wal-fsext-plan.md`). No `sorry` (the loop's EOF stop proved: `ReadAllEnd`, `ReadAllExit`).
-/
module

public import Proof.AbstractBullets
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.NameLoans
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllProbe
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__reopenAtRecord
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__ReadAll
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.ReadAllCallees
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.decoder__Decode
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.decoder__LastCRC
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.decoder__UpdateCRC
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.decoder__LastOffset
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__GetType
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__GetCrc
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__Validate
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__GetIndex
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__saveEntry
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__tail
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.appendEntry
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.dropStart
public import Spec.fmt.ErrorfErrs
public import Spec.fmt.ErrorfWraps
public import Spec.fmt.ErrorfPlainRd
public import Proof.errors.ErrReadable
public import Proof.errors.ErrTree
public import Proof.errors.ErrKnown
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.DecTerm
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllSegment
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllLockNames
public import Spec.path.filepath.Base
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.parseWALName
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllLoop
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllLoopP
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadState
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllInv
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllExit
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllTail
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllEnd
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllRegPend
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllPend
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllRegCommit
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllNamed
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllSynced
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllOpen
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllZero
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllWF
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllWFPure
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllIdx
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllGive
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HandleUnnamed
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HandleLoans
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Steps
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllLocks
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.LockRange
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HandleLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailFdatasync
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllFail
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.ReadAllTailCallees
public import Spec.os.File__Fd
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.syncDir
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.FsyncS
public import Spec.path.filepath.Dir
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.newFileEncoder
public import Proof.os.Off
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreatePure
public import Perennial.Proof.sync.Results
public import Perennial.Proof.bytes.Equal
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllHard
import all Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadDefs

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -12% of this module's CPU (2026-12-21; notes/STATUS.md, "Build performance (2026-12-21)").
set_option abstractBullets 20

-- Build speed: the unused-variables linter cost 3.0s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs WalEnc WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [bufio_sem : _root_.Perennial.bufio.Assumptions]

private def segmentCount (acc : List WalRec) : Nat := acc.countP (fun r => decide (r.typ = crcType))

private theorem segmentCount_other (acc : List WalRec) (r : WalRec) (hn : r.typ ≠ crcType) :
    segmentCount (acc ++ [r]) = segmentCount acc := by
  simp [segmentCount, List.countP_append, List.countP_cons, hn]

private theorem segmentCount_crc (acc : List WalRec) (r : WalRec) (ht : r.typ = crcType) :
    segmentCount (acc ++ [r]) = segmentCount acc + 1 := by
  simp [segmentCount, List.countP_append, List.countP_cons, ht]

/-- The normalization keeps the snapshots' indices (`walLastIdx_normFrom`'s second half). -/
theorem walMaxSnapIdx_normFrom (p : HardStateM) (H : WalHist) :
    walMaxSnapIdx (normFrom p H) = walMaxSnapIdx H := by
  unfold walMaxSnapIdx
  suffices ∀ x, (normFrom p H).foldl (fun (x : Nat) (o : WalOp) => match o with
      | .save _ _ => x
      | .snap m _ => max x (uint.nat m.Index')
      | .drop _ => x) x = H.foldl (fun (x : Nat) (o : WalOp) => match o with
      | .save _ _ => x
      | .snap m _ => max x (uint.nat m.Index')
      | .drop _ => x) x from this 0
  induction H generalizing p with
  | nil => intro x; rfl
  | cons o H ih =>
    intro x
    cases o with
    | save h es =>
      obtain ⟨h', he, -⟩ := normOp_save p h es
      simp only [normFrom, he, List.foldl_cons]; exact ih _ _
    | snap m al => simp only [normFrom, normOp_snap, List.foldl_cons]; exact ih _ _
    | drop h => simp only [normFrom, normOp, List.foldl_cons]; exact ih _ _

/-- No stop's error is `nil` (`io.EOF` and `io.ErrUnexpectedEOF` are not). -/
theorem stopErr_nil {eof ueof : GoInterface} (h1 : eof ≠ GoInterface.nil) (h2 : ueof ≠ GoInterface.nil)
    (s : WalStop) : ¬ stopErr eof ueof s GoInterface.nil := by
  have h1' : GoInterface.nil ≠ eof := fun h => h1 h.symm
  have h2' : GoInterface.nil ≠ ueof := fun h => h2 h.symm
  cases s
  all_goals try rename_i t; cases t
  all_goals (simp only [stopErr]; first | exact h1' | exact h2' | exact fun h => h.1 rfl)

/-- The only stop whose error is `io.EOF` is `.eof` (`io.ErrUnexpectedEOF` is not `io.EOF`). -/
theorem stopErr_eof {eof ueof : GoInterface} (h : eof ≠ ueof) (s : WalStop)
    (hs : stopErr eof ueof s eof) : s = .eof := by
  cases s
  all_goals try rename_i t; cases t
  all_goals simp_all [stopErr]

/-- When Decode returns EOF the loop has consumed every record of its original input. -/
private theorem decode_eof_records {C : WalCodec}
    {R0 : DecOut} {acc : List WalRec} {fsD : List (DecFile GF)} {off : Nat} {c : w32}
    (hstop : ∀ s' fs' off' c', goDecode C (fsD.map (·.bs)) off c = .stop s' fs' off' c' → R0.recs = acc)
    {d rp : Loc} {IoE : GoInterface → Prop} {eof ueof err : GoInterface}
    (hen : eof ≠ GoInterface.nil) (heu : eof ≠ ueof) (hio : ¬ IoE eof) :
    decPost C d rp IoE eof ueof fsD off c err ⊢ ⌜err = eof → R0.recs = acc⌝ := by
  by_cases he : err = eof
  · subst err
    unfold decPost decPostB
    iintro ⟨(⟨%k, -, Hm⟩ | ⟨%h, -⟩ | ⟨%k, %sx, %offx, %cx, %hgf, -⟩), -⟩
    · generalize hd : goDecode C (List.map (fun f => f.bs) fsD) off c = gd
      cases gd with
      | ok r fs' off' c' =>
        icases Hm with ⟨%h, -⟩
        exact absurd h.1 hen
      | stop sx fs' off' c' =>
        icases Hm with ⟨%h, -⟩
        ipureintro
        exact fun _ => hstop _ _ _ _ hd
    · exact absurd h hio
    · exfalso
      obtain ⟨t, rfl⟩ := goFail_badRec hgf.1
      have h := hgf.2
      cases t
      · exact h.2 rfl
      · exact heu h
  · iintro _; ipureintro; exact fun h => (he h).elim

/-- A record the reader does not reject is one of the reader's records. -/
theorem rdLoop_mem {C : WalCodec} {U : WalUnmarshal} {s : w64 × w64} {R0 : DecOut}
    {acc : List WalRec} {fs fs' : List (List w8)} {off off' : Nat} {c c' : w32} {st : RAState}
    {ix : w64 × w64} {r : WalRec} (hL : RdLoop C U s R0 acc fs off c st ix)
    (h : goDecode C fs off c = .ok r fs' off' c') (hok : ¬ (r.typ = crcType ∧ crcRecBad c' r)) :
    r ∈ R0.recs := by
  rw [hL.recs, rdRest_ok h hok]; simp

/-- The invariant at the decoder's next state (`rdLoop_ok` over the decoder's files). -/
theorem rdLoop_next {GF : BundledGFunctors} {C : WalCodec} {U : WalUnmarshal} {s : w64 × w64} {R0 : DecOut}
    {acc : List WalRec} {fsD : List (DecFile GF)} {fs' : List (List w8)} {k off off' : Nat} {c c' : w32}
    {st st' : RAState} {ix : w64 × w64} {r : WalRec}
    (hL : RdLoop C U s R0 acc (fsD.map (·.bs)) off c st ix)
    (h : goDecode C (fsD.map (·.bs)) off c = .ok r fs' off' c') (hfs : (fsD.drop k).map (·.bs) = fs')
    (hok : ¬ (r.typ = crcType ∧ crcRecBad c' r)) (hst : raStep U s st (r.typ, r.data) = .ok st') :
    RdLoop C U s R0 (acc ++ [r]) ((fsD.drop k).map (·.bs)) off' (rdCrc c' r) st' (raIdx U s ix r) := by
  subst hfs; exact (rdLoop_ok hL h hok hst).2

theorem raIdx_other {U : WalUnmarshal} {s ix : w64 × w64} {r : WalRec} (h1 : r.typ ≠ entryType)
    (h2 : r.typ ≠ snapshotType) : raIdx U s ix r = ix := by
  simp [raIdx, h1, h2]

theorem rdCrc_other {c : w32} {r : WalRec} (h : r.typ ≠ crcType) : rdCrc c r = c := by
  simp [rdCrc, h]

/-- The metadata arm's step: every metadata record carries the same data. -/
theorem raStep_md {U : WalUnmarshal} {s : w64 × w64} {st : RAState} {r : WalRec}
    (hT : r.typ = metadataType) (hmd : ∀ dd, st.md = some dd → dd = r.data) :
    raStep U s st (r.typ, r.data) = .ok { st with md := some r.data } := by
  obtain ⟨md, hs, ents, m⟩ := st
  cases md with
  | none => simp [raStep, hT, metadataType, entryType, stateType]
  | some dd =>
    have := hmd dd rfl
    subst this
    simp [raStep, hT, metadataType, entryType, stateType]

/-- The flush loop's state after an entry: `alt` updated by `raAlt`, `ents` and `discarded` by `readEnt`. -/
abbrev raFlush (b : Nat) (st : RAState) (e : EntryM) (r : List EntryM × Bool) : RAState :=
  { raAlt b st e with ents := r.1, disc := r.2 }

/-- The flush loop's step on `ents` (`readEnt`) is `raEnt`'s, with `alt` updated by `raAlt`. -/
theorem raEnt_of {b : Nat} {st : RAState} {ents : List EntryM} {dsc : Bool} (h1 : st.ents = ents)
    (h2 : st.disc = dsc) {e : EntryM} {r : List EntryM × Bool} (hre : readEnt b (ents, dsc) e = some r) :
    raEnt b st e = some (raFlush b st e r) := by
  subst h1 h2
  unfold raEnt
  rw [hre]
  rfl

/-- The snapshot arm's state at a record of the start snapshot (`raSnap`'s matched case). -/
def raSnapM (st : RAState) (p1 : w64) : RAState :=
  if uint.nat st.hs.Commit' < uint.nat p1 then
    if st.und then
      { st with matched := true, ents := [], disc := true,
                ssd := if uint.nat st.ssd < uint.nat p1 then p1 else st.ssd }
    else
      { st with matched := true, ents := [], disc := true, und := true, alt := st.ents,
                altDisc := st.disc, altOk := true,
                ssd := if uint.nat st.ssd < uint.nat p1 then p1 else st.ssd }
  else { st with matched := true, ssd := if uint.nat st.ssd < uint.nat p1 then p1 else st.ssd }

theorem raSnap_match (s : w64 × w64) (st : RAState) (p : w64 × w64) (h1 : p.1 = s.1) (h2 : p.2 = s.2) :
    raSnap s st p = .ok (raSnapM st p.1) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨s1, s2⟩ := s
  simp only at h1 h2
  subst h1 h2
  unfold raSnap raSnapM
  by_cases h3 : uint.nat st.hs.Commit' < uint.nat p1 <;> by_cases h4 : st.und = true <;> simp [h3, h4]

theorem raSnapM_keep (st : RAState) (p1 : w64) :
    (raSnapM st p1).md = st.md ∧ (raSnapM st p1).hs = st.hs ∧ (raSnapM st p1).matched = true ∧
      (raSnapM st p1).ssd = if uint.nat st.ssd < uint.nat p1 then p1 else st.ssd := by
  unfold raSnapM; split <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- What a state record keeps (`raSt`). -/
theorem raSt_keep (s : w64 × w64) (st : RAState) (h : HardStateM) :
    (raSt s st h).md = st.md ∧ (raSt s st h).hs = h ∧ (raSt s st h).ents = st.ents ∧
      (raSt s st h).matched = st.matched ∧ (raSt s st h).disc = st.disc ∧
      (raSt s st h).altDisc = st.altDisc ∧ (raSt s st h).altOk = st.altOk ∧ (raSt s st h).ssd = st.ssd := by
  unfold raSt; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What the flush loop keeps of the state before it. -/
theorem flush_keep {b : Nat} {stj st st' : RAState} {e : EntryM} (h : raEnt b stj e = some st')
    (hk : stj.md = st.md ∧ stj.hs = st.hs ∧ stj.matched = st.matched ∧ stj.und = st.und ∧ stj.ssd = st.ssd) :
    st'.md = st.md ∧ st'.hs = st.hs ∧ st'.matched = st.matched ∧ st'.und = st.und ∧ st'.ssd = st.ssd := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := raEnt_keep h
  obtain ⟨b1, b2, b3, b4, b5⟩ := hk
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5⟩

instance walEntsIn_persistent (P : WalPbIn GF) (esL : List Loc) (es : List EntryM) :
    Persistent (walEntsIn P esL es) := by
  unfold walEntsIn; infer_instance

theorem walEntsIn_len (P : WalPbIn GF) (esL : List Loc) (es : List EntryM) :
    walEntsIn P esL es ⊢ ⌜esL.length = es.length⌝ := by
  unfold walEntsIn; exact BigSepL2.bigSepL2_length

theorem walEntsIn_take (P : WalPbIn GF) (esL : List Loc) (es : List EntryM) (n : Nat) :
    walEntsIn P esL es ⊢ walEntsIn P (esL.take n) (es.take n) := by
  iintro H
  ihave %hl := walEntsIn_len P esL es $$ H
  unfold walEntsIn
  rw [← List.take_append_drop n esL, ← List.take_append_drop n es]
  icases (BigSepL2.bigSepL2_append (Φ := fun _ l e => P.entIn l e)
    (Or.inl (by simp [List.length_take, hl]))).1 $$ H with ⟨H, -⟩
  simp only [List.take_append_drop]
  iexact H

theorem walEntsIn_lookup (P : WalPbIn GF) (esL : List Loc) (es : List EntryM) (i : Nat) (l : Loc) (e : EntryM)
    (h1 : esL[i]? = some l) (h2 : es[i]? = some e) : walEntsIn P esL es ⊢ P.entIn l e := by
  unfold walEntsIn; exact BigSepL2.bigSepL2_lookup h1 h2

theorem walEntsIn_snoc (P : WalPbIn GF) (esL : List Loc) (es : List EntryM) (l : Loc) (e : EntryM) :
    walEntsIn P esL es ∗ P.entIn l e ⊢ walEntsIn P (esL ++ [l]) (es ++ [e]) := by
  unfold walEntsIn; exact BigSepL2.bigSepL2_snoc.2

theorem raArgWf_uint64 (v : w64) :
    fmt.ArgWf (interface.mk go.uint64 #v) :=
  ⟨fun h => by simp [go.uint64, go.string] at h, fun _ => ⟨_, .uint64 v⟩,
    Or.inl (Or.inr (Or.inr (Or.inl (by simp [fmt.IsIntType]))))⟩

theorem raArgWf_int (v : w64) :
    fmt.ArgWf (interface.mk go.int #v) :=
  ⟨fun h => by simp [go.int, go.string] at h, fun _ => ⟨_, .int v⟩,
    Or.inl (Or.inr (Or.inr (Or.inl (by simp [fmt.IsIntType]))))⟩

/-- The entry arm's offset: `e.GetIndex() - start - 1`, no wrap above the start. -/
theorem entOff_nat (ei si : w64) (h : uint.nat si < uint.nat ei) :
    uint.nat (ei - si - W64 1) = uint.nat ei - uint.nat si - 1 := by
  word

/-- At `io.EOF` the decoder holds no file (`goDecode`'s `.eof` stops are at the end of the last file). -/
theorem decRecStep_ne_eof (C : WalCodec) (last : Bool) (f : List w8) (off : Nat) (c c' : w32) :
    decRecStep C last f off c ≠ .stop .eof c' := by
  unfold decRecStep
  simp only
  intro h
  repeat' (first | (split at h) | (cases h))

theorem goDecode_eof_nil {C : WalCodec} :
    ∀ {fs fs' : List (List w8)} {off off' : Nat} {c c' : w32},
    goDecode C fs off c = .stop .eof fs' off' c' → fs' = []
  | [], _, _, _, _, _, h => by unfold goDecode at h; cases h; rfl
  | f :: fs, fs', off, off', c, c', h => by
    unfold goDecode at h
    generalize hs : decRecStep C fs.isEmpty f off c = st at h
    cases st with
    | eof =>
      cases fs with
      | nil => cases h; rfl
      | cons g gs => exact goDecode_eof_nil h
    | stop s c'' =>
      cases h
      exact absurd hs (decRecStep_ne_eof C _ f off c _)
    | accept r len c'' => cases h

/-- The tail's offset for `Seek`: below ext4's maximum. -/
theorem seekOff_ok (n : Nat) (h : n ≤ 0xffffffff000) :
    0 ≤ (W64 (n : Int)).toInt ∧ (W64 (n : Int)).toInt ≤ 0xffffffff000 := by
  have : (W64 (n : Int)).toInt = n := by word
  omega

/-- `filepath.Dir` of the WAL directory: the area. -/
theorem readAll_dir {r dir nm : GoString} (hr : filepath.CleanAbs r) (hin : InArea r dir nm)
    (hnm : NameOk nm) : path.dirModel dir = r := by
  rw [hin.2]
  have e : r ++ go!"/" ++ nm = r ++ [path.slash] ++ nm := rfl
  rw [e]
  exact filepath.dirModel_name r nm hr (cleanSeg_of_nameOk hnm)

/-- **`ReadAll`'s success at the state read at the commit** (`readAll_success` at `d1`, `lay1`, `kk1`;
the client's `dc` agrees with it on the history, cut and metadata). -/
theorem readAll_success1 {Mr : WalMarshal} {U : WalUnmarshal} (hU : U.Ok Mr) {d1 dc : WalDur}
    {lay1 : WalLay} {ents : Ents} {kk1 : Nat} {gs : List SegG} {s : w64 × w64}
    (hab : WalAbsD walCodec Mr d1 lay1 ents) (hex : TailExact lay1)
    (hwr : lay1.wr = (segStream walCodec Mr d1 lay1.cuts lay1.cuts.length).length)
    (hgs : lay1.segs.drop kk1 = gs) (hgne : gs ≠ [])
    (hghd : ∀ g, gs.head? = some g → ∀ sq ix, g.name = walFileName sq ix → ix < 2 ^ 64 →
      ix ≤ uint.nat s.1)
    (hpre : some s = walNewestPair (walValidSnaps (dc.H.map WalOpG.toM) dc.cut)) 
    (hle : dc.H = d1.H ∧ dc.cut = d1.cut ∧ dc.metadata = d1.metadata)
    (hmono : walCommitMono (dc.H.map WalOpG.toM))
    {r : List w8 × HardStateM × List EntryM}
    (hok : readAllFoldP U s true (walDecodeFiles walCodec ((lay1.segs.drop kk1).map segImg) 0#32).recs
      .eof = .ok r) :
    ∃ σ, walReadAllOk (dc.H.map WalOpG.toM) dc.cut s σ ∧ r = (dc.metadata, σ.hs, σ.ents) := by
  obtain ⟨g, hg⟩ : ∃ g, gs.head? = some g := by
    cases gs with
    | nil => exact absurd rfl hgne
    | cons g _ => exact ⟨g, rfl⟩
  have hg1 : lay1.segs[kk1]? = some g := by
    rw [← hg, ← hgs, List.head?_drop]
  have hs : some s = walNewestPair (walValidSnaps (histM d1) d1.cut) := by
    rw [histM, histN, walValidSnaps_normH, ← hle.1, ← hle.2.1]; exact hpre
  obtain ⟨σ, h1, h2⟩ := readAll_success walCodec_ok hU hab hex hwr kk1 g hg1 s (hghd g hg) hs
    (by rw [← hle.1]; exact hmono) .eof r hok
  refine ⟨σ, ?_, ?_⟩
  · rw [hle.1, hle.2.1]; exact (walReadAllOk_histN _ _ _ _).1 h1
  · rw [h2, hle.2.2]

/-- **A read with no record of type 0 is not of a torn layout** (W1 Type bytes, design §2.5): the reader's
records from segment `kk` are the history's, the pending run and `Y` headed by type 0 (`walReadFiles_running_end`);
none of type 0 gives `Y = []`, so the last segment is not torn at `wr = z0`, against `TornHandle`. So the
client's premise `P` holds. -/
theorem readAll_pre_of_ne0 {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents} {kk : Nat} {P : Prop}
    (hab : WalAbsD walCodec Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream walCodec Mr d lay.cuts lay.cuts.length).length) (hkk : kk < lay.segs.length)
    (h0 : ∀ y ∈ (walDecodeFiles walCodec ((lay.segs.drop kk).map segImg) 0#32).recs, y.typ ≠ 0#64)
    (hsn : P ∨ (TailTorn walCodec Mr d lay ∧ TornHandle walCodec Mr d lay)) : P := by
  rcases hsn with h | ⟨ht, hth⟩
  · exact h
  exfalso
  obtain ⟨es, -, Y, hY0, hrecs, -, hYnt, -⟩ := walReadFiles_running_end walCodec_ok hab hex hwr kk hkk
  cases Y with
  | cons y Y' => exact h0 y (by rw [hrecs]; simp) (hY0 y rfl)
  | nil =>
    obtain ⟨g, hg⟩ : ∃ g, lay.segs.getLast? = some g := by
      cases h : lay.segs.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 h) hab.nonempty
      | some g => exact ⟨g, rfl⟩
    have h2 := hth.full g hg
    rw [ht.1, ← hwr] at h2
    exact hYnt rfl g hg h2

set_option maxHeartbeats 2000000 in
theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.ReadAll.wp_proof
    [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions] [syscall.Assumptions]
    [go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
    (P : WalPbIn GF) (Mr : WalMarshal) (U : WalUnmarshal) (hU : U.Ok Mr) (hUs : U.SnapCoh)
    (HsO : Loc → HardStateM → IProp GF) (hHs : WalHsOwn P U HsO)
    (wp_Decode : go_etcd_io.etcd.server.v3.storage.wal.decoder.Decode.spec (GF := GF) (hG := hG))
    (wp_LastCRC : go_etcd_io.etcd.server.v3.storage.wal.decoder.LastCRC.spec (GF := GF) (hG := hG))
    (wp_UpdateCRC : go_etcd_io.etcd.server.v3.storage.wal.decoder.UpdateCRC.spec (GF := GF) (hG := hG))
    (wp_LastOffset : go_etcd_io.etcd.server.v3.storage.wal.decoder.LastOffset.spec (GF := GF) (hG := hG))
    (wp_Sum32 : go_etcd_io.etcd.pkg.v3.crc.digest.Sum32.spec (GF := GF) (hG := hG))
    (wp_GetType : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.GetType.spec (GF := GF) (hG := hG))
    (wp_GetCrc : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.GetCrc.spec (GF := GF) (hG := hG))
    (wp_Validate : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.Validate.spec (GF := GF) (hG := hG))
    (wp_SnapIndex : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.spec (GF := GF) (hG := hG))
    (wp_SnapTerm : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.spec (GF := GF) (hG := hG))
    (wp_UnmarshalSnap : go_etcd_io.etcd.pkg.v3.pbutil.MustUnmarshalMessage.specWalSnap (GF := GF) (hG := hG) U)
    (wp_UnmarshalEnt : WalPbIn.UnmarshalEntLaw (GF := GF) (hG := hG) P U)
    (wp_EntIndex : WalPbIn.GetIndexLaw (GF := GF) (hG := hG) P)
    (wp_EntTerm : WalPbIn.GetTermLaw (GF := GF) (hG := hG) P)
    (wp_CloneSt : WalPbIn.CloneStLaw (GF := GF) (hG := hG) P Mr HsO)
    (wp_tail : go_etcd_io.etcd.server.v3.storage.wal.WAL.tail.spec (GF := GF) (hG := hG))
    (wp_ErrorfW : fmt.ErrorfWraps.spec (GF := GF) (hG := hG))
    (wp_ErrorfP : fmt.ErrorfPlainRd.spec (GF := GF) (hG := hG))
    (wp_ZeroToEnd : go_etcd_io.etcd.client.pkg.v3.fileutil.ZeroToEnd.specWalTail (hG := hG) (W := W) Mr)
    (wp_FdatasyncP : go_etcd_io.etcd.client.pkg.v3.fileutil.Fdatasync.specWalPend (hG := hG) (W := W) Mr)
    (wp_FsyncDir : go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync.specDirS (GF := GF) (hG := hG))
    (wp_syncDir : go_etcd_io.etcd.server.v3.storage.wal.syncDir.spec (GF := GF) (hG := hG))
    (wp_reopen : wal.reopenAtRecord.spec (GF := GF))
    (wp_probe : wal.segmentContainsSnapshot.spec (GF := GF) U)
    (wp_Base : filepath.Base.spec (GF := GF) (hG := hG))
    (wp_parse : go_etcd_io.etcd.server.v3.storage.wal.parseWALName.spec (GF := GF) (hG := hG))
    (wp_Dir : filepath.Dir.spec (GF := GF) (hG := hG))
    (wp_newFileEncoder : go_etcd_io.etcd.server.v3.storage.wal.newFileEncoder.spec (GF := GF) (hG := hG))
    (wp_appendEntry : go_etcd_io.etcd.server.v3.storage.wal.appendEntry.spec (GF := GF) (hG := hG) P)
    (wp_dropStart : go_etcd_io.etcd.server.v3.storage.wal.dropStart.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.WAL.ReadAll.spec (W := W) P Mr := by
  intro hard R jr rt dir nm w s qp qc Q ic Pt hin hcl
  wp_start as ⟨#Harea, Hp, Hperm, Hop, #Htor, Hau, Hhw⟩
  -- F12 (D1): the post with `hard` as a premise of the success arm (refuted under `hard`: `readAll_hard`)
  ihave HΦ : ∀ (mdp : GoSlice) (hp : Loc) (sl : GoSlice) (err : GoInterface),
      (osPathS R rt (DFrac.own qp) jr ∗ osCallPerm (callKey R rt) qc ∗ ∃ d : WalDur, Q d ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ walReadFailedF Mr w dir ∗ errIsTerm err ∗ errReadable err) ∨
         (⌜err = GoInterface.nil⌝ ∗ ⌜hard = false⌝ ∗ ⌜Pt⌝ ∗ ∃ (σ : StorContents) (esL : List Loc),
          ⌜walReadAllOk (d.H.map WalOpG.toM) d.cut s σ⌝ ∗ P.hsIn hp σ.hs ∗ sl ↦*□ esL ∗
          walEntsIn P esL σ.ents ∗ mdp ↦*□ d.metadata ∗
          walOpenWFD P Mr w dir ic (walPendDrop (d.H.map WalOpG.toM)) ∗
          WalFs.walNamed dir ic ∗ WalFs.walSyncedLb dir ic d.H.length ∗ WalFs.walLenLb w dir ic d.H.length ∗
          WalFs.walPurgeW w dir))) -∗
      Φ (PairV (PairV (PairV #mdp #hp) #sl) #err) $$ [HΦ]
  · iintro %mdp %hp %sl %err ⟨Hp, Hc, %d, HQ, Hr⟩
    iapply HΦ
    iframe Hp Hc
    iexists d
    iframe HQ
    icases Hr with (⟨%h, Hf, #Ht⟩ | ⟨%h, %hh, Hs⟩)
    · cases hard
      · isimp only [Bool.false_eq_true, ↓reduceIte]
        ileft; iframe Hf Ht; ipureintro; exact h
      · isimp only [↓reduceIte]
        iframe Hf Ht; ipureintro; exact h
    · subst hh
      isimp only [Bool.false_eq_true, ↓reduceIte]
      iright; iframe Hs; ipureintro; exact h
  unfold walOpeningF
  icases Hop with ⟨Hgh, Hrh, Hph, %df, %dfd, %jd, %Xd, Hdff, Hdf, Hdfs, #Hkd⟩
  unfold walReadH walOpenIn walReadTie
  simp only [↓reduceIte]
  icases Hrh with ⟨⟨%lg, %sp, Hlg, #Hzap, Hdir, Hstart, #Hsp⟩, %dec, %IoE, %eof, %ueof, %fs, %locks,
    %lfs, %fp, %rc, %j, %qs, Hdecf, Hdec, ⟨#Hdenv, %hIoN⟩, ⟨%X, %hj, %gs, %fls, Hn, Hout, ⟨Htf, Hnf⟩, #Hk, %Hgs,
    %Hfs, Hfallback, #Hlks⟩, Hlocks, Hls, Hcap, Hrc, Hfp, ⟨%hrc, Hpipe⟩, He, Hst, Hmd, Henti, Hsnapi, Hns,
    #Hmu, #Henv, #Hcrc, Hbefore, Hdropf⟩
  -- the handle's one loan, the pipeline's (P6b fix A): of the WAL's name `nm`
  icases walPipeH_pinLoan fp dir j 0 qs $$ Hpipe with ⟨%qpp, %hqs, Hpipe⟩
  subst hqs
  unfold walHLoans
  icases Hnf with ⟨%Lh, Hnf, %hLh⟩
  have hLh' := walHLoans_loans hin hLh.1
  simp only [List.map_cons, List.map_nil] at hLh'
  subst hLh'
  iapply fupd_wp
  ipersist Hbefore
  imodintro
  -- `w.dirFile`'s inode is the read tie's (the directory keys agree)
  icases walDirKey_agree dir ic jd j Xd X $$ Hkd Hk with %hjd
  ihave #Henv0 := Henv
  iunfold encEnv at Henv0
  icases Henv0 with ⟨-, -, #Hsync, -, -⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  ihave #HmuE := Iris.BI.exists_intro (Ψ := fun γ => sync.isMutex γ _ _) _ $$ Hmu
  wp_apply sync.Mutex.wp_Lock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hsync] as ⟨Hlocked, -⟩
  (try wp_auto)
  unfold walReadFallback
  icases Hfallback with ⟨%fb, Hfallback, Hrange⟩
  rw [method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty) (m := go!"readAll")]
  wp_call
  wp_auto
  -- the look at the invariant before the loop: the records the decoder reads decode
  obtain ⟨hgne, hgnd, hgsz, hghd, hglastN, hgdrop⟩ := Hgs
  obtain ⟨hfl, hll, hfll, hfk⟩ := Hfs
  ihave #HareaK := Harea
  iunfold WalFs.walAreaOk at Harea
  icases Harea with ⟨#Hinv, #HosI, #Hsi, -⟩
  icases walInv_roots _ _ _ _ _ $$ Hinv with %hWR
  icases persistent_entails_left (readAll_decoder_names dec IoE eof fs 0 0#32 true dir gs fls hfl
      (fun n F g hF hg => (hfk n F g hF hg).2.2)) $$ Hdec with ⟨Hdec, #HlockNames⟩
  ihave %hlocksLen := ownSlice_len locks _ lfs $$ Hls
  icases ownDecoder_halves dec IoE eof fs 0 0#32 true gs hfl (fun k F g h1 h2 => by
      obtain ⟨-, -, f, fd, lo, lk, -, hS⟩ := hfk k F g h1 h2
      exact ⟨f, fd, _, _, hS⟩) $$ Hdec with ⟨Hh, Hdbk⟩
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  -- the look at the invariant: the update committed and the tail registered at one opening, at the
  -- state the tail record holds (`walInv_readCommitReg`)
  obtain ⟨glr, hglr⟩ : ∃ g, gs.getLast? = some g := ⟨gs.getLast hgne, List.getLast?_eq_getLast hgne⟩
  icases walOpening_incQ w dir s ic $$ Hgh with ⟨%IQ, HIQ, %hIQ, Hgh⟩
  imod walInv_dirPath walCodec Mr R jr rt dir IQ j X _ $$ Hinv Hnc Hnf [] HIQ
    with ⟨Hnc, HIQ, %nmp, %qProbe, %hdp, Hnf, HprobePath⟩
  · rw [hIQ]; iexact Hk
  ihave Hgh := Hgh $$ HIQ
  have hnmp : nmp = nm := Fs.child_inj (hdp.symm.trans (inArea_child hin))
  subst nmp
  imod walInv_readCommitReg walCodec Mr R jr rt w dir s j X hj gs glr
      (decFiles_names hfl (fun k F g h1 h2 => (hfk k F g h1 h2).2.1)) hgdrop hgsz hglr _ _
      (fun d => walOpenPos (d.H.map WalOpG.toM) s.1) Q ic Pt hard
      (fun dc' d' lay' kk' _ hle' hab' hdrop' => by
        have h1 := absD_segStart_le_openPos hab' hdrop' hgne hghd
        simp only [histM, histN, walOpenPos_normH] at h1
        have hH : dc'.H = d'.H := hle'.1
        rw [← hH] at h1
        exact h1)
      $$ Hinv Hsi Hnc Hk Hn Htf Hnf Hh Hgh Htor Hau Hhw
    with ⟨Hnc, Hn, Hh, Hgh, %dc, %d0, %lay, %kk, %γt, %s1, %nmw, %qn, %hnw, HQ, #Hp1, ⟨%I1, #HpI1, %hI1⟩, #Hlen,
      Hnw, Hnf, #Hlbw, Htf, Htk, Htv, %hcm⟩
  ihave Hdec := Hdbk $$ Hh
  iframe Hnc
  imodintro
  obtain ⟨hpre1, hle1U, hd1, -, hab, hex, hwr, hgs, htm, -, hold, hin1, hnm1, hcur1, hcoh1, hzf1, hdur1, hclo1, hsn1, hHd1⟩ := hcm
  -- the raised state `ReadAll`'s update committed agrees with the client's on what the read sees
  have hle1 : dc.H = d0.H ∧ dc.cut = d0.cut ∧ dc.metadata = d0.metadata :=
    ⟨hle1U.1, hle1U.2.2.2.1, hle1U.2.2.2.2.1⟩
  have hR0 := readFiles_ok' walCodec_ok hU hab hex hwr kk gs hgs hgne (fs.map (·.bs))
    (decFiles_bs hfl (fun k F g h1 h2 => (hfk k F g h1 h2).1))
  ihave %hnn := decEnv_nonnil IoE eof ueof $$ Hdenv
  wp_apply (wp_LastOffset dec IoE eof fs 0 0#32 _) $$ [$Hdec] as Hdec
  (try wp_auto)
  wp_apply (wp_LastCRC dec IoE eof fs 0 0#32 _) $$ [$Hdec] as Hdec
  (try wp_auto)
  wp_apply (wp_Decode walCodec dec «$r0_ptr» IoE eof ueof fs 0 0#32 rfl) $$ [Hdec «$r0»] as %err0 Hpost
  · iframe Hdec Hdenv
    unfold ownRecAny
    iexists _
    iexact «$r0»
  (try wp_auto)
  ihave Hhs := hHs.zero _ $$ «$r0»
  ihave Hmd0 := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave He0 := ownSlice_nil (V := Loc) (GF := GF) (DFrac.own 1)
  ihave Hec0 := ownSliceCap_nil (V := Loc) (GF := GF)
  -- the loop's invariant (W3/W5 log, nineteenth session)
  ihave Hl0 : ([∗list] F ∈ ([] : List (DecFile GF)), ∃ q, F.S q) $$ []
  · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
  ihave Hpv0 := ownSlice_nil (V := Loc) (GF := GF) (DFrac.own 1)
  ihave Hpc0 := ownSliceCap_nil (V := Loc) (GF := GF)
  ihave Ha0 := ownSlice_nil (V := Loc) (GF := GF) (DFrac.own 1)
  ihave Hac0 := ownSliceCap_nil (V := Loc) (GF := GF)
  ihave HI : (∃ (accA accP : List WalRec) (pend : List EntryM) (fsD : List (DecFile GF)) (kD : Nat) (off : Nat)
      (c : w32) (st : RAState) (ix : w64 × w64) (e : GoInterface) (mdv : GoSlice) (stp : Loc) (entsv : GoSlice)
      (esL : List Loc) (pv : GoSlice) (pendL : List Loc) (pOff : Nat) (pC : w32) (altv : GoSlice)
      (altL : List Loc),
      "segment" ∷ segment_ptr ↦ W64 (min (segmentCount (accA ++ accP)) lfs.length : Nat) ∗
      "err" ∷ err_ptr ↦ e ∗
      "Hpost" ∷ decPost walCodec dec «$r0_ptr» IoE eof ueof fsD off c e ∗
      "Hleft" ∷ ([∗list] F ∈ fs.take kD, ∃ q, F.S q) ∗
      "metadata" ∷ metadata_ptr ↦ mdv ∗ "Hmdv" ∷ mdv ↦* st.md.getD [] ∗
      "state" ∷ state_ptr ↦ stp ∗ "Hhs" ∷ HsO stp st.hs ∗
      "ents" ∷ ents_ptr ↦ entsv ∗ "Hents" ∷ entsv ↦* esL ∗
      "Hecap" ∷ ownSliceCap Loc entsv (DFrac.own 1) ∗ "Hein" ∷ walEntsIn P esL st.ents ∗
      "Hmatch" ∷ match_ptr ↦ st.matched ∗ "Hdisc" ∷ discarded_ptr ↦ st.disc ∗
      "Henti" ∷ structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"enti" w ↦ ix.1 ∗
      "Hsnapi" ∷ structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"snapi" w ↦ ix.2 ∗
      "pending" ∷ pending_ptr ↦ pv ∗ "Hpv" ∷ pv ↦* pendL ∗
      "Hpcap" ∷ ownSliceCap Loc pv (DFrac.own 1) ∗ "Hpin" ∷ walEntsIn P pendL pend ∗
      "pendOff" ∷ pendOff_ptr ↦ W64 pOff ∗ "pendCRC" ∷ pendCRC_ptr ↦ pC ∗
      "lastOff" ∷ lastOff_ptr ↦ W64 off ∗ "lastCRC" ∷ lastCRC_ptr ↦ c ∗
      "undecided" ∷ undecided_ptr ↦ st.und ∗ "alt" ∷ alt_ptr ↦ altv ∗ "Haltv" ∷ altv ↦* altL ∗
      "Hacap" ∷ ownSliceCap Loc altv (DFrac.own 1) ∗ "Hain" ∷ walEntsIn P altL st.alt ∗
      "altDiscarded" ∷ altDiscarded_ptr ↦ st.altDisc ∗ "altOK" ∷ altOK_ptr ↦ st.altOk ∗
      "snapSinceDrop" ∷ snapSinceDrop_ptr ↦ st.ssd ∗
      "%hinv" ∷ ⌜RdLoopP walCodec U s (fs.map (·.bs)) accA accP pend (fsD.map (·.bs)) off c st ix pOff pC ∧
        fsD = fs.drop kD ∧ (st.md = none → mdv = slice.nil) ∧
        (∀ dd, st.md = some dd → dd = d0.metadata)⌝ : IProp GF)
      $$ [segment err Hpost Hl0 metadata Hmd0 state Hhs ents He0 Hec0 «match» discarded Henti Hsnapi pending Hpv0 Hpc0
          pendOff pendCRC lastOff lastCRC undecided alt Ha0 Hac0 altDiscarded altOK snapSinceDrop]
  · iexists [], [], [], fs, 0, 0, 0#32, raInit, (W64 0, W64 0), err0, slice.nil, _, slice.nil, [], slice.nil, [],
      0, 0#32, slice.nil, []
    simp only [List.append_nil, show segmentCount [] = 0 from rfl, Nat.zero_min, raInit, Option.getD_none,
      walEntsIn, List.take_zero]
    iframe
    isplitr
    · iexact Hmd0
    isplitr
    · iexact He0
    isplitr
    · iexact Hec0
    isplitr
    · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2; iempintro
    isplitr
    · iexact Hpv0
    isplitr
    · iexact Hpc0
    isplitr
    · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2; iempintro
    isplitr
    · iexact Ha0
    isplitr
    · iexact Hac0
    isplitr
    · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2; iempintro
    ipureintro
    exact ⟨rdLoopP_start _ _ _ _ _ _, rfl, fun _ => trivial, fun _ h => by simp at h⟩
  irename «rec» => Hrec
  wp_for HI
  obtain ⟨hL, hkD, hmdn, hmdd⟩ := hinv
  have hfs0 : fs.map (·.bs) = (lay.segs.drop kk).map segImg := by
    rw [decFiles_bs hfl (fun k F g h1 h2 => (hfk k F g h1 h2).1), hgs]
  have hkk : kk < lay.segs.length := by
    refine Nat.lt_of_not_le fun h => hgne ?_
    rw [← hgs]; exact List.drop_eq_nil_of_le h
  (try wp_auto)
  rcases e with ei | _
  · -- the loop's exit
    dsimp only
    (try wp_auto)
    simp only [intoVal_eq_iff, Bool.false_eq_true, decide_false, _root_.decide_true, ↓reduceIte]
    ihave #HenvE := Hdenv
    iunfold decEnv at HenvE
    icases HenvE with ⟨-, -, -, -, -, #HeofP, -, #Hise, -⟩
    iunfold isEofOk at Hise
    icases Hise with ⟨%heprops, -⟩
    icases persistent_entails_left (decode_eof_records (R0 := rdRest walCodec (fs.map (·.bs)) 0 0#32)
        (acc := accA ++ accP) (fun _ _ _ _ hd => (rdLoopP_stop hL hd).1) hnn.1 heprops.1 heprops.2.1) $$ Hpost with
      ⟨Hpost, %heRecords⟩
    have heMatch : GoInterface.ok ei = eof → st.matched = true := by
      intro he
      obtain ⟨g, hg⟩ : ∃ g, gs.head? = some g := by
        cases gs with
        | nil => exact absurd rfl hgne
        | cons g _ => exact ⟨g, rfl⟩
      have hkg : lay.segs[kk]? = some g := by rw [← hg, ← hgs, List.head?_drop]
      have hr := heRecords he
      have hL' := hL
      rw [hfs0] at hr hL'
      obtain ⟨es, hA, -⟩ := rdLoopP_eof_wal walCodec_ok hab hex hwr kk hkk hL' hr
      refine readAll_eof_matched walCodec_ok hU hab hex hwr kk g hkg s (hghd g hg) hA.symm hL.fold ?_
        (cmonoFrom_normFrom (walCommitMono_cmono (by rw [← hle1.1]; exact hpre1)))
      rw [histM, histN, walValidSnaps_normH, ← hle1.1, ← hle1.2.1]
      exact (readAll_pre_of_ne0 hab hex hwr hkk
        (fun y hy => rdLoopP_typ_ne hL y (by rw [← hr, rdRest_start]; exact hy)) hsn1).1.symm
    -- `w.tail() != nil` (write mode)
    obtain ⟨ls, lt, rfl⟩ : ∃ ls lt, lfs = ls ++ [lt] := by
      rcases List.eq_nil_or_concat lfs with h | ⟨L, b, h⟩
      · subst h
        have h0 : gs.length = 0 := by simpa using hll.symm
        exact absurd (List.eq_nil_of_length_eq_zero h0) hgne
      · exact ⟨L, b, by simpa using h⟩
    ihave #HltL := (BigSepL.bigSepL_snoc (PROP := IProp GF)).1 $$ Hlks
    icases HltL with ⟨-, #HltL⟩
    ihave #Hlt0 := HltL
    iunfold fileutil.lockedFile at Hlt0
    ihave %hltn := typedPointsto_not_null lt _ _ $$ Hlt0
    iunfold decPost at Hpost
    icases Hpost with ⟨Hpb, #Hans, #Hue⟩
    iunfold decAns at Hans
    icases Hans with (%hn0 | #Hans)
    · exact absurd hn0 (by simp)
    iunfold isEofAns at Hans
    (try wp_auto)
    wp_bind (If (If _ _ _) _ _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
      err_ptr ↦ GoInterface.ok ei ∗ fallback_ptr ↦ fb ∗ w_ptr ↦ w ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"locks" w ↦ locks ∗
      locks ↦* (ls ++ [lt])))) $$ [err fallback w Hlocks Hls]
    · cases hm : st.matched with
      | true =>
        wp_auto
        iframe; ipureintro; rfl
      | false =>
        wp_auto
        by_cases hfb : fb = null
        · simp only [hfb, _root_.decide_true, Bool.not_true]
          wp_auto
          iframe; ipureintro; rfl
        · simp only [decide_eq_false hfb, Bool.not_false]
          wp_auto
          wp_apply Hans as %b %hb
          have he : GoInterface.ok ei ≠ eof := fun h => by simp [hm] at heMatch; exact heMatch h
          simp only [hb, decide_eq_false he]
          wp_auto
          wp_apply (wp_tail w locks ls lt (DFrac.own 1) (DFrac.own 1)) $$ [Hlocks Hls] as ⟨Hlocks, Hls⟩
          · iframe
          simp only [decide_eq_false hltn]
          wp_auto
          iframe; ipureintro; rfl
    iintro %v ⟨%hv, err, fallback, w, Hlocks, Hls⟩
    subst v
    (try wp_auto)
    wp_apply (wp_tail w locks ls lt (DFrac.own 1) (DFrac.own 1)) $$ [Hlocks Hls] as ⟨Hlocks, Hls⟩
    · iframe
    simp only [decide_eq_false hltn]
    (try wp_auto)
    -- the mode check: only `io.EOF`
    wp_apply Hans as %b %hb
    subst hb
    by_cases heof : GoInterface.ok ei = eof
    · simp only [heof, _root_.decide_true]
      (try wp_auto)
      -- the stop is `io.EOF`: the reader read every record (`rdLoop_stop`)
      ihave #Hde2 := Hdenv
      iunfold decEnv at Hde2
      icases Hde2 with ⟨-, -, -, -, -, -, -, #Hiseof, -⟩
      iunfold isEofOk at Hiseof
      icases Hiseof with ⟨%hEu, -⟩
      iunfold decPostB at Hpb
      icases Hpb with (⟨%k, Hk, Hm⟩ | ⟨%hio, -, -⟩ | ⟨%k, %sx, %offx, %cx, %hgf, -⟩)
      · ihave Hleft := leftS_merge fs fsD kD k hkD $$ [Hleft Hk]
        · iframe
        generalize hgd : goDecode walCodec (List.map (fun x => x.bs) fsD) off c = gd
        rcases gd with ⟨r, fs', off', c'⟩ | ⟨sx, fs', off', c'⟩
        · icases Hm with ⟨%hst, -, -⟩
          exact absurd hst.1 hnn.1
        · icases Hm with ⟨%hst, -, Hrec0, Hdec⟩
          have hsx : sx = .eof := stopErr_eof hEu.1 sx hst.1
          subst hsx
          obtain ⟨hR0r, hR0s⟩ := rdLoopP_stop hL hgd
          obtain ⟨hR0o, hR0c⟩ := rdLoopP_stop_end hL hgd (fun t h => by cases h)
          simp only [_root_.decide_true]
          (try wp_auto)
          -- the decoder holds no file: every file's stream is in `Hleft`
          have hnil : fsD.drop k = [] := by
            have h2 := hst.2
            rw [goDecode_eof_nil hgd] at h2
            exact List.map_eq_nil_iff.1 h2
          have htk : fs.take (kD + k) = fs := by
            apply List.take_of_length_le
            have := List.drop_eq_nil_iff.1 hnil
            have h3 : fsD.length = fs.length - kD := by rw [hkD, List.length_drop]
            omega
          rw [htk]
          -- where the reader ended: the tail's write position, the chain's CRC (`ReadAllEnd`)
          have hkk : kk < lay.segs.length := by
            refine Nat.lt_of_not_le fun h => hgne ?_
            rw [← hgs]; exact List.drop_eq_nil_of_le h
          have hR0eq : rdRest walCodec (fs.map (·.bs)) 0 0#32 =
              walDecodeFiles walCodec ((lay.segs.drop kk).map segImg) 0#32 := by
            rw [rdRest_start, decFiles_bs hfl (fun k F g h1 h2 => (hfk k F g h1 h2).1), hgs]
          -- the loop met no `Type`-0 record (it errs on one), so the reader read nothing past the pending
          -- run: the tail is not torn at `wr` (W1 Type bytes §15.4, `ZeroToEnd`'s `TailMetaRT`)
          obtain ⟨esT, -, Zt, hZt0, hZtr, -, hZtt, hZth, -⟩ := walReadFiles_running_end walCodec_ok hab hex hwr kk hkk
          have hZt : Zt = [] := by
            cases Zt with
            | nil => rfl
            | cons z Z' =>
              exfalso
              have h0 := hZt0 z rfl
              have hz : z ∈ accA ++ accP := by rw [← hR0r, hR0eq, hZtr]; simp
              rcases List.mem_append.1 hz with hz | hz
              · exact foldlM_raStep_typ_ne hL.fold z hz h0
              · have h1 := hL.pendT z hz
                rw [h1] at h0; simp [entryType] at h0
          -- where the WAL's records end: the tail's write position, the chain's CRC (`rdLoopP_eof_wal`)
          have hLw := hL
          rw [hfs0] at hLw
          have hRw : (rdRest walCodec ((lay.segs.drop kk).map segImg) 0 0#32).recs = accA ++ accP := by
            rw [← hfs0]; exact hR0r
          obtain ⟨es, hA, hPes, -, hoffD, hcrcD, hpOC⟩ := rdLoopP_eof_wal walCodec_ok hab hex hwr kk hkk hLw hRw
          have hpe : pend = [] ↔ es = [] := by
            have h1 := rdLoopP_pend_len hL
            have h2 := congrArg List.length hPes
            simp only [length_chainRecs, pendDs, List.length_map] at h2
            rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, ← h1, h2]
          have hoffE : (if pend = [] then off' else pOff) = lay.wr := by
            by_cases hp : pend = []
            · rw [if_pos hp, ← hR0o, hR0eq, hoffD, hpe.1 hp]; simp [pendDs, chainRecs, recFrames_nil]
            · rw [if_neg hp]
              refine (hpOC fun h => hp ?_).1
              rw [hpe, ← List.length_eq_zero_iff]
              have h2 := congrArg List.length hPes
              simp only [length_chainRecs, pendDs, List.length_map, h, List.length_nil] at h2
              exact h2.symm
          have hcrcE : (if pend = [] then c' else pC) = chainEnd walCodec 0#32
              (recsOfSegs walCodec Mr d0.metadata (segsOf (histM d0) lay.cuts)) := by
            by_cases hp : pend = []
            · rw [if_pos hp, ← hR0c, hR0eq, hcrcD, hpe.1 hp]; simp [pendDs, crcAfter]
            · rw [if_neg hp]
              refine (hpOC fun h => hp ?_).2
              rw [hpe, ← List.length_eq_zero_iff]
              have h2 := congrArg List.length hPes
              simp only [length_chainRecs, pendDs, List.length_map, h, List.length_nil] at h2
              exact h2.symm
          -- the last file: the tail
          obtain ⟨fsI, Fl, hfsI⟩ : ∃ fsI Fl, fs = fsI ++ [Fl] := by
            rcases List.eq_nil_or_concat fs with h | ⟨L, b, h⟩
            · subst h
              exact absurd (List.eq_nil_of_length_eq_zero (by simpa using hfl.symm)) hgne
            · exact ⟨L, b, by simpa using h⟩
          have hnI : fsI.length + 1 = gs.length := by rw [← hfl, hfsI]; simp
          obtain ⟨gl, hgl⟩ : ∃ gl, gs[fsI.length]? = some gl :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          have hglast : gs.getLast? = some gl := by
            rw [List.getLast?_eq_getElem?, show gs.length - 1 = fsI.length by omega, hgl]
          have hglm : gl ∈ gs := List.mem_of_getElem? hgl
          obtain ⟨-, hiL, fl, fdl, lol, lkl, hflk, hFS⟩ := hfk fsI.length Fl gl (by rw [hfsI]; simp) hgl
          have hwrle := walReadFiles_wr_le hab hex hwr kk gs hgs gl hglast
          have hnT : ¬ TornAt walCodec (gl.bs.map (·.1)) lay.wr (tailCrc Mr d0.H d0.metadata lay.cuts) := by
            have hgl' : lay.segs.getLast? = some gl := by
              have hne : gs ≠ [] := by intro h; rw [h] at hglast; simp at hglast
              have hg := hglast
              rw [← hgs] at hg hne
              rw [List.getLast?_drop, if_neg (by intro h; exact hne (List.drop_eq_nil_of_le h))] at hg
              exact hg
            have h := hZtt hZt gl hgl'
            unfold segImg at h
            rwa [tailCrc, show histN d0.H = histM d0 by rw [histM]]
          -- F12 (D1): the loop ended at `io.EOF`, so the last file's reader from `wr` ends at its end: no hard stop
          have hnH : ¬ HardRd walCodec (gl.bs.map (·.1)) lay.wr (tailCrc Mr d0.H d0.metadata lay.cuts) := by
            have hgl' : lay.segs.getLast? = some gl := by
              have hne : gs ≠ [] := by intro h; rw [h] at hglast; simp at hglast
              have hg := hglast
              rw [← hgs] at hg hne
              rw [List.getLast?_drop, if_neg (by intro h; exact hne (List.drop_eq_nil_of_le h))] at hg
              exact hg
            have hst : (walDecodeFiles walCodec ((lay.segs.drop kk).map segImg) 0#32).stop = .eof := by
              rw [← hR0eq]; exact hR0s
            have h := hZth hst gl hgl'
            unfold segImg at h
            rwa [tailCrc, show histN d0.H = histM d0 by rw [histM]]
          -- F12 (D1): with `hard` the files' reader does not end at `io.EOF` (`readAll_hard`): `hard` is false here
          obtain rfl : hard = false := by
            cases hard
            · rfl
            · exfalso
              obtain ⟨hT, hHH⟩ := hHd1 rfl
              exact (readAll_hard walCodec_ok hab hex hwr kk hkk hT hHH).2.1 (by rw [← hR0eq]; exact hR0s)
          have hlsl : ls.length = fsI.length := by
            have := hll; simp only [List.length_append, List.length_singleton] at this; omega
          have hgetD : fls.getD ls.length null = fl := by
            rw [List.getD_eq_getElem?_getD, hlsl, hflk]; rfl
          obtain ⟨frl, bsl, Sl⟩ := Fl
          simp only at hFS
          subst hFS
          rw [hfsI]
          icases (BigSepL.bigSepL_snoc (PROP := IProp GF)).1 $$ Hleft with ⟨Hleft, ⟨%ql, Hsl⟩⟩
          iunfold walFileS at Hsl
          icases Hsl with ⟨⟨%hql, %hfdl⟩, Hfl, Hfdl, Hlksl, Hoffl, Hml, Hbyl⟩
          -- `endOff := w.decoder.LastOffset(); if len(pending) > 0 { endOff = pendOff }`
          wp_apply (wp_LastOffset dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
          (try wp_auto)
          ihave %hlP := walEntsIn_len P pendL pend $$ Hpin
          ihave %hlPS := ownSlice_len (GF := GF) pv _ pendL $$ Hpv
          wp_bind (If _ _ _)
          iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ endOff_ptr ↦ W64 (lay.wr : Int) ∗
            pendOff_ptr ↦ W64 (pOff : Int)))) $$ [endOff pendOff]
          · by_cases hp0 : pend = []
            · have hc : ¬ sint.Z (W64 0) < sint.Z pv.len := by
                have h1 := hlPS.1; have h2 := hlPS.2; rw [hlP, hp0] at h1; simp only [List.length_nil] at h1; word
              simp only [decide_eq_false hc]
              wp_auto
              rw [← hoffE, if_pos hp0]
              iframe; ipureintro; rfl
            · have hc : sint.Z (W64 0) < sint.Z pv.len := by
                have h1 := hlPS.1; have h2 := hlPS.2
                have h3 : pend.length ≠ 0 := fun h => hp0 (List.length_eq_zero_iff.1 h)
                rw [← hlP] at h3; word
              simp only [decide_eq_true hc]
              wp_auto
              rw [← hoffE, if_neg hp0]
              iframe; ipureintro; rfl
          iintro %v ⟨%hv, endOff, pendOff⟩
          subst hv
          (try wp_auto)
          -- `w.tail().Seek(endOff, io.SeekStart)`
          wp_apply (wp_tail w locks ls lt (DFrac.own 1) (DFrac.own 1)) $$ [Hlocks Hls] as ⟨Hlocks, Hls⟩
          · iframe
          rw [hgetD]
          ihave #Hlt1 := HltL
          iunfold fileutil.lockedFile at Hlt1
          iStructNamed Hlt1
          (try wp_auto)
          iapply (Fs.wp_osMeta_size _ _ rfl gl.ino _ gl.om) $$ Hml
          iintro %hszl Hml
          have hoffb : lay.wr ≤ 0xffffffff000 := by
            have h1 := hgsz gl hglm; have h2 : Fs.maxBytes = 0xffffffff000 := rfl; omega
          obtain ⟨hso1, hso2⟩ := seekOff_ok lay.wr hoffb
          wp_apply (os.File.Seek.wp_proofStart fl fdl _ (DFrac.own 1) _ (W64 (lay.wr : Int)) hfdl hso1 hso2)
            $$ [$Hfl $Hoffl] as ⟨Hfl, Hoffl⟩
          (try wp_auto)
          -- `fileutil.ZeroToEnd(w.tail().File)`, on the registered tail
          obtain rfl : gl = glr := Option.some.inj (hglast.symm.trans hglr)
          have hszb : gl.om.size ≤ 0xffffffff000 := by
            have h2 : Fs.maxBytes = 0xffffffff000 := rfl; omega
          have hwrT : lay.wr = (tailStream Mr d0.H d0.metadata lay.cuts).length := by
            rw [tailStream_eq]; exact hwr
          have hwrS : lay.wr ≤ gl.om.size := by have := hgsz gl hglm; omega
          rw [hold]
          ihave Htw := walTailP_ofRead fl fdl (child dir gl.name) dir γt gl d0 lay gl.om.size lol lkl hfdl
            (tm := TailMetaRT (tailCrc Mr d0.H d0.metadata lay.cuts) lay.wr) ⟨htm, hnT, hnH⟩ htm hszb
            $$ [Hfl Hfdl Hlksl Hoffl Htk Hml Hbyl Htv]
          · iframe
          wp_apply (wp_tail w locks ls lt (DFrac.own 1) (DFrac.own 1)) $$ [Hlocks Hls] as ⟨Hlocks, Hls⟩
          · iframe
          (try wp_auto)
          ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
          · iPkgInit
          wp_apply (wp_ZeroToEnd R jr rt fl fdl _ dir γt gl.ino d0.H d0.metadata lay.cuts lay.wr gl.om.size gl.om.size
            hwrS hwrT) $$ [$HareaK $Herrs $Htw] as %ez Hz
          icases Hz with (⟨%hez, %sz', %hsz', Htw⟩ | ⟨%hez, #Hek, Htw⟩)
          rotate_left
          · -- `ZeroToEnd`'s error
            rcases ez with ei | _
            rotate_left
            · exact absurd rfl hez
            dsimp only
            (try wp_auto)
            obtain ⟨gs0, rfl⟩ := List.getLast?_eq_some_iff.1 hglast
            obtain ⟨rfl, rfl⟩ := hjd
            have hfI : fsI.length = gs0.length := by simpa using hnI
            have hft : fls.getD gs0.length null = fl := by rw [← hfI, ← hlsl]; exact hgetD
            have hfk0 : ∀ (k : Nat) (F : DecFile GF) (g : SegG), fsI[k]? = some F → gs0[k]? = some g →
                ∃ (f : Loc) (fd : w64) (lo lk : Option Bool), fls[k]? = some f ∧
                  F.S = walFileS f fd (child dir g.name) (walSegFd true lo lk g.ino) g := fun k F g h1 h2 =>
              (hfk k F g (by rw [hfsI, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]; exact h1)
                (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2)).2.2
            obtain ⟨hlastN, hXt⟩ := hglastN trivial
            have hlastN := hlastN gl hglast
            have hsz0 : ∀ g ∈ gs0, g.om.size = g.bs.length := fun g hg => hgsz g (List.mem_append_left _ hg)
            have hls0 : ls.length = gs0.length := by rw [hlsl, hfI]
            have hfll0 : gs0.length ≤ fls.length := by rw [hfll]; simp
            -- the look's claim and probe path back (P6b fix A)
            iapply wp_notCrashed_acc _ _ rfl
            iintro Hnc
            imod walInv_returnClaimPath walCodec Mr R jr rt dir nm nmw qProbe qn qpp _ _ hin
              $$ Hinv Hnc Hnf Hnw HprobePath with ⟨Hnc, Hnf⟩
            imodintro
            iframe Hnc
            iapply readAll_failWpQL walCodec Mr R jr rt w dir s Q dc _ _ rfl _ _ $$ Hinv Hgh HQ Htf
            iintro %dq HQ Htf Hfail
            ihave Hrf := walReadFailedF_lentIntro Mr w dir ic lg locks ls lt fp _ _ hj gs0 gl fls df dfd _ qpp fsI γt
                d0.H d0.metadata lay.cuts lay.wr gl.om.size gl.om.size fdl lay.segs gl hfI hls0 hfll0 hfk0 hlastN hiL hXt hsz0
                hwrT hclo1 rfl $$ [Hfail Hlg Hdir Hlocks Hls Hfp Hpipe Hns Hdff Hdf Hdfs Hph Hn Hout Hnf Hleft Htf He Htw]
            · rw [hft]
              iframe
              iframe #
              try (iright; iexact Htw)
            wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hlocked]
            · ipureintro; trivial
            iapply HΦ
            iframe Hp Hperm
            iexists dq
            iframe HQ
            ileft
            isplitr
            · ipureintro; simp
            isplitl [Hrf]
            · iexact Hrf
            ihave #Hsys : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
            · iPkgInit
            ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
            · iPkgInit
            ihave #Htr := errTreeTerm_osErrKnown _ $$ Hsys Hek
            isplitl
            · iapply errIsTerm_of_tree _ $$ Herrs Htr
            · iapply errReadable_osErrKnown (GoInterface.ok ei) nofun
              iframe Hek
              iapply syscall.errnoOk_of_isPkgInit; iexact Hsys
          subst hez
          (try wp_auto)
          -- `fileutil.Fdatasync(w.tail().File)`: the zeroing durable, the window closed
          wp_apply (wp_tail w locks ls lt (DFrac.own 1) (DFrac.own 1)) $$ [Hlocks Hls] as ⟨Hlocks, Hls⟩
          · iframe
          (try wp_auto)
          icases walOpening_incLb w dir s ic $$ Hgh with ⟨Hgh, #Hil⟩
          icases walOpening_cutFrag w dir s $$ Hgh with ⟨Hcf, Hgh⟩
          wp_apply (wp_FdatasyncP R jr rt fl fdl _ dir γt gl.ino d0.H d0.metadata
            lay.cuts lay.wr sz' gl.om.size ic hwrT) $$ [$HareaK $Hil $Htw $Hcf] as %ef ⟨Hcf, Hz⟩
          ihave Hgh := Hgh $$ Hcf
          icases Hz with (⟨%hef, Htw, #Hsyn⟩ | ⟨%hef, Htw⟩)
          rotate_left
          · -- the fdatasync's error
            have hez : errnoErr ef ≠ GoInterface.nil := WalFs.errnoErr_ne ef hef
            ihave #Hsys : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
            · iPkgInit
            ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
            · iPkgInit
            ihave #Htr := errTreeTerm_errno ef hef $$ Hsys
            ihave #Hterm := errIsTerm_of_tree _ $$ Herrs Htr
            ihave #Hrd := errReadable_errnoErr ef hef $$ []
            · iapply syscall.errnoOk_of_isPkgInit; iexact Hsys
            generalize errnoErr ef = ez at hez ⊢
            rcases ez with ei | _
            rotate_left
            · exact absurd rfl hez
            dsimp only
            (try wp_auto)
            obtain ⟨gs0, rfl⟩ := List.getLast?_eq_some_iff.1 hglast
            obtain ⟨rfl, rfl⟩ := hjd
            have hfI : fsI.length = gs0.length := by simpa using hnI
            have hft : fls.getD gs0.length null = fl := by rw [← hfI, ← hlsl]; exact hgetD
            have hfk0 : ∀ (k : Nat) (F : DecFile GF) (g : SegG), fsI[k]? = some F → gs0[k]? = some g →
                ∃ (f : Loc) (fd : w64) (lo lk : Option Bool), fls[k]? = some f ∧
                  F.S = walFileS f fd (child dir g.name) (walSegFd true lo lk g.ino) g := fun k F g h1 h2 =>
              (hfk k F g (by rw [hfsI, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]; exact h1)
                (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2)).2.2
            obtain ⟨hlastN, hXt⟩ := hglastN trivial
            have hlastN := hlastN gl hglast
            have hsz0 : ∀ g ∈ gs0, g.om.size = g.bs.length := fun g hg => hgsz g (List.mem_append_left _ hg)
            have hls0 : ls.length = gs0.length := by rw [hlsl, hfI]
            have hfll0 : gs0.length ≤ fls.length := by rw [hfll]; simp
            -- the look's claim and probe path back (P6b fix A)
            iapply wp_notCrashed_acc _ _ rfl
            iintro Hnc
            imod walInv_returnClaimPath walCodec Mr R jr rt dir nm nmw qProbe qn qpp _ _ hin
              $$ Hinv Hnc Hnf Hnw HprobePath with ⟨Hnc, Hnf⟩
            imodintro
            iframe Hnc
            iapply readAll_failWpQL walCodec Mr R jr rt w dir s Q dc _ _ rfl _ _ $$ Hinv Hgh HQ Htf
            iintro %dq HQ Htf Hfail
            ihave Hrf := walReadFailedF_lentIntro Mr w dir ic lg locks ls lt fp _ _ hj gs0 gl fls df dfd _ qpp fsI γt
                d0.H d0.metadata lay.cuts lay.wr sz' gl.om.size fdl lay.segs gl hfI hls0 hfll0 hfk0 hlastN hiL hXt hsz0
                hwrT hclo1 rfl $$ [Hfail Hlg Hdir Hlocks Hls Hfp Hpipe Hns Hdff Hdf Hdfs Hph Hn Hout Hnf Hleft Htf He Htw]
            · rw [hft]
              iframe
              iframe #
              try (ileft; iexact Htw)
            wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hlocked]
            · ipureintro; trivial
            iapply HΦ
            iframe Hp Hperm
            iexists dq
            iframe HQ
            ileft
            isplitr
            · ipureintro; simp
            isplitl [Hrf]
            · iexact Hrf
            iframe Hterm; iexact Hrd
          subst hef
          (try rw [show errnoErr 0 = GoInterface.nil from WalFs.errnoErr_zero])
          (try wp_auto)
          -- `fileutil.Fsync(w.dirFile)`
          wp_apply (wp_FsyncDir df dfd dir _ R jd .idle hnw.next) $$ [Hdf Hdfs] as %ed ⟨Hdf, Hdfs, Hed⟩
          · iframe; iframe #
          icases Hed with (⟨%hed, -, #Hek⟩ | ⟨%hed, -⟩)
          · -- its error
            replace hed := hed.1
            rcases ed with ei | _
            rotate_left
            · exact absurd rfl hed
            dsimp only
            (try wp_auto)
            obtain ⟨gs0, rfl⟩ := List.getLast?_eq_some_iff.1 hglast
            obtain ⟨rfl, rfl⟩ := hjd
            have hfI : fsI.length = gs0.length := by simpa using hnI
            have hft : fls.getD gs0.length null = fl := by rw [← hfI, ← hlsl]; exact hgetD
            have hfk0 : ∀ (k : Nat) (F : DecFile GF) (g : SegG), fsI[k]? = some F → gs0[k]? = some g →
                ∃ (f : Loc) (fd : w64) (lo lk : Option Bool), fls[k]? = some f ∧
                  F.S = walFileS f fd (child dir g.name) (walSegFd true lo lk g.ino) g := fun k F g h1 h2 =>
              (hfk k F g (by rw [hfsI, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]; exact h1)
                (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2)).2.2
            obtain ⟨hlastN, hXt⟩ := hglastN trivial
            have hlastN := hlastN gl hglast
            have hsz0 : ∀ g ∈ gs0, g.om.size = g.bs.length := fun g hg => hgsz g (List.mem_append_left _ hg)
            have hls0 : ls.length = gs0.length := by rw [hlsl, hfI]
            have hfll0 : gs0.length ≤ fls.length := by rw [hfll]; simp
            unfold walTailW
            icases Htw with ⟨Hft, Hfdt, -, Hkey, %mt, %bst, Hmt, Hbyt, %hpt, Hvt⟩
            ihave Henc : (⌜(null : Loc) = null⌝ ∨ ∃ c : w32, ownEncoder (null : Loc) (wal.fileWi fl) c []) $$ []
            · ileft; ipureintro; rfl
            rw [← hft]
            ihave Hph := walPerm_ofW hWR dir _ $$ Hph
            -- the look's claim and probe path back (P6b fix A)
            iapply wp_notCrashed_acc _ _ rfl
            iintro Hnc
            imod walInv_returnClaimPath walCodec Mr R jr rt dir nm nmw qProbe qn qpp _ _ hin
              $$ Hinv Hnc Hnf Hnw HprobePath with ⟨Hnc, Hnf⟩
            imodintro
            iframe Hnc
            ihave #HmuE := Iris.BI.exists_intro (Ψ := fun γ => sync.isMutex γ _ _) _ $$ Hmu
            iapply readAll_failSynced Mr R jr rt w dir s Q dc _ _ rfl lg locks ls lt fls fp _ _ hj gs0 gl fsI df dfd _ qpp γt
              d0.H d0.metadata lay.cuts lay.wr mt bst fdl null hfI hls0 hfll0 hfk0 hlastN hiL hXt hsz0 hpt.2.1 hwrT
              $$ Hinv Hgh HQ Hlg Hzap Hdir Hlocks Hls Hfp Hpipe Hns HmuE Henv Hdff Hdf Hdfs Hph Hn Hout Hnf Hk Hlks Hleft
              Htf Hft Hfdt Hkey Hmt Hbyt Hvt He Henc
            iintro %dq HQ Hrf
            wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hlocked]
            · ipureintro; trivial
            iapply HΦ
            iframe Hp Hperm
            iexists dq
            iframe HQ
            ileft
            isplitr
            · ipureintro; simp
            isplitl [Hrf]
            · iexact Hrf
            ihave #Hsys : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
            · iPkgInit
            ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
            · iPkgInit
            ihave #Htr := errTreeTerm_osErrKnown _ $$ Hsys Hek
            isplitl
            · iapply errIsTerm_of_tree _ $$ Herrs Htr
            · iapply errReadable_osErrKnown (GoInterface.ok ei) nofun
              iframe Hek
              iapply syscall.errnoOk_of_isPkgInit; iexact Hsys
          subst hed
          (try wp_auto)
          -- `syncDir(filepath.Dir(w.dir))`: the area, committing the WAL's name
          ihave %hrca := osPathS_cleanAbs' R rt _ jr $$ Hp
          wp_apply wp_Dir dir
          iintro %dr %hdr
          rw [readAll_dir hrca hin1 hnm1] at hdr
          subst dr
          (try wp_auto)
          wp_apply (wp_syncDir rt R jr (DFrac.own qp) qc hnw.next) $$ [Hp Hperm] as %es ⟨Hp, Hperm, Hes⟩
          · iframe; iframe #
          icases Hes with (⟨%hes, #Hek⟩ | ⟨%hes, #Hcmt⟩)
          · -- its error
            rcases es with ei | _
            rotate_left
            · exact absurd rfl hes
            dsimp only
            (try wp_auto)
            obtain ⟨gs0, rfl⟩ := List.getLast?_eq_some_iff.1 hglast
            obtain ⟨rfl, rfl⟩ := hjd
            have hfI : fsI.length = gs0.length := by simpa using hnI
            have hft : fls.getD gs0.length null = fl := by rw [← hfI, ← hlsl]; exact hgetD
            have hfk0 : ∀ (k : Nat) (F : DecFile GF) (g : SegG), fsI[k]? = some F → gs0[k]? = some g →
                ∃ (f : Loc) (fd : w64) (lo lk : Option Bool), fls[k]? = some f ∧
                  F.S = walFileS f fd (child dir g.name) (walSegFd true lo lk g.ino) g := fun k F g h1 h2 =>
              (hfk k F g (by rw [hfsI, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]; exact h1)
                (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2)).2.2
            obtain ⟨hlastN, hXt⟩ := hglastN trivial
            have hlastN := hlastN gl hglast
            have hsz0 : ∀ g ∈ gs0, g.om.size = g.bs.length := fun g hg => hgsz g (List.mem_append_left _ hg)
            have hls0 : ls.length = gs0.length := by rw [hlsl, hfI]
            have hfll0 : gs0.length ≤ fls.length := by rw [hfll]; simp
            unfold walTailW
            icases Htw with ⟨Hft, Hfdt, -, Hkey, %mt, %bst, Hmt, Hbyt, %hpt, Hvt⟩
            ihave Henc : (⌜(null : Loc) = null⌝ ∨ ∃ c : w32, ownEncoder (null : Loc) (wal.fileWi fl) c []) $$ []
            · ileft; ipureintro; rfl
            rw [← hft]
            ihave Hph := walPerm_ofW hWR dir _ $$ Hph
            -- the look's claim and probe path back (P6b fix A)
            iapply wp_notCrashed_acc _ _ rfl
            iintro Hnc
            imod walInv_returnClaimPath walCodec Mr R jr rt dir nm nmw qProbe qn qpp _ _ hin
              $$ Hinv Hnc Hnf Hnw HprobePath with ⟨Hnc, Hnf⟩
            imodintro
            iframe Hnc
            ihave #HmuE := Iris.BI.exists_intro (Ψ := fun γ => sync.isMutex γ _ _) _ $$ Hmu
            iapply readAll_failSynced Mr R jr rt w dir s Q dc _ _ rfl lg locks ls lt fls fp _ _ hj gs0 gl fsI df dfd _ qpp γt
              d0.H d0.metadata lay.cuts lay.wr mt bst fdl null hfI hls0 hfll0 hfk0 hlastN hiL hXt hsz0 hpt.2.1 hwrT
              $$ Hinv Hgh HQ Hlg Hzap Hdir Hlocks Hls Hfp Hpipe Hns HmuE Henv Hdff Hdf Hdfs Hph Hn Hout Hnf Hk Hlks Hleft
              Htf Hft Hfdt Hkey Hmt Hbyt Hvt He Henc
            iintro %dq HQ Hrf
            wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hlocked]
            · ipureintro; trivial
            iapply HΦ
            iframe Hp Hperm
            iexists dq
            iframe HQ
            ileft
            isplitr
            · ipureintro; simp
            isplitl [Hrf]
            · iexact Hrf
            ihave #Hsys : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
            · iPkgInit
            ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
            · iPkgInit
            ihave #Htr := errTreeTerm_osErrKnown _ $$ Hsys Hek
            isplitl
            · iapply errIsTerm_of_tree _ $$ Herrs Htr
            · iapply errReadable_osErrKnown (GoInterface.ok ei) nofun
              iframe Hek
              iapply syscall.errnoOk_of_isPkgInit; iexact Hsys
          subst hes
          (try wp_auto)
          -- the WAL named (`walInv_namedBy`), the synced mark at the commit's state (`walInv_tailH`)
          iapply wp_notCrashed_acc _ _ rfl
          iintro Hnc
          imod walInv_namedBy walCodec Mr R jr rt dir nmw s1 d0 (.only [nmw]) (DFrac.own qn) hnw j hnw.next ic w s I1 hI1
              hd1 hin1 (List.mem_singleton_self nmw) hcoh1 (Nat.le_refl _) hcur1
            $$ Hinv Hsi Hnc HpI1 Hgh Hnw Hcmt Hnf Hil with ⟨Hnc, Hgh, Hnw, #Hnamed, Hnf⟩
          -- the claim and the probe's path back (P6b fix A): the handle keeps the pipeline's loan
          imod walInv_returnClaimPath walCodec Mr R jr rt dir nm nmw qProbe qn qpp _ _ hin
            $$ Hinv Hnc Hnf Hnw HprobePath with ⟨Hnc, Hnf⟩
          imod walInv_tailH walCodec Mr R jr rt _ _ _ _ _ _ _ _ _ _ _ _ _ s1 w s ic I1 hI1 $$ Hinv Hnc HpI1 Hgh Htw
            with ⟨Hnc, Hgh, Htw, %hHle⟩
          ihave #Hsyn1 := walSyncedLb_le dir (n' := dc.H.length) (by rw [hle1.1]; exact hHle d0 hd1) $$ Hsyn
          iframe Hnc
          imodintro
          -- `if !match { err = ErrSnapshotNotFound }`
          cases hmt : st.matched
          · -- `!match`: the handle failed; the rest of the code runs on what the program holds
            ihave #Hwi : (wal.walInit : IProp GF) $$ []
            · iapply isPkgInit_access $$ Hpkg
            ihave #HeX := wal.walInit_ErrSnapshotNotFound $$ Hwi
            ihave #Herrs_HeX : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
            · iPkgInit
            ihave #HeXv := HeX
            ihave #HeX_ok := wal.errVar_ok _ $$ Herrs_HeX HeX
            icases HeX_ok with ⟨%eX, #HeX, -, #Hterm, -⟩
            ihave #Hrd := wal.errVar_readable _ (GoInterface.ok eX) $$ [HeXv HeX]
            · iframe HeXv HeX
            (try wp_auto)
            -- `w.state = proto.Clone(state)`
            wp_apply wp_CloneSt stp st.hs $$ [Hhs] as %m ⟨%p', %hm', -, Hhs, -⟩
            · iexact Hhs
            obtain ⟨hm', -⟩ := hm'
            subst hm'
            (try wp_auto)
            -- `w.readClose` is nil in write mode; `w.start`, `w.metadata`
            subst hrc
            simp only [show zero_val GoFunc = func.nil from rfl, _root_.decide_true]
            (try wp_auto)
            -- `w.encoder, err = newFileEncoder(w.tail().File, w.decoder.LastCRC())`
            wp_apply (wp_tail w locks ls lt (DFrac.own 1) (DFrac.own 1)) $$ [Hlocks Hls] as ⟨Hlocks, Hls⟩
            · iframe
            simp only [decide_eq_false hltn]
            (try wp_auto)
            -- `endCRC := w.decoder.LastCRC(); if len(pending) > 0 { endCRC = pendCRC }`
            wp_apply (wp_LastCRC dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
            (try wp_auto)
            wp_bind (If _ _ _)
            iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
              endCRC_ptr ↦ (if pend = [] then c' else pC) ∗ pendCRC_ptr ↦ pC))) $$ [endCRC pendCRC]
            · by_cases hp0 : pend = []
              · have hc : ¬ sint.Z (W64 0) < sint.Z pv.len := by
                  have h1 := hlPS.1; have h2 := hlPS.2; rw [hlP, hp0] at h1; simp only [List.length_nil] at h1; word
                simp only [decide_eq_false hc]
                wp_auto
                rw [if_pos hp0]
                iframe; ipureintro; rfl
              · have hc : sint.Z (W64 0) < sint.Z pv.len := by
                  have h1 := hlPS.1; have h2 := hlPS.2
                  have h3 : pend.length ≠ 0 := fun h => hp0 (List.length_eq_zero_iff.1 h)
                  rw [← hlP] at h3; word
                simp only [decide_eq_true hc]
                wp_auto
                rw [if_neg hp0]
                iframe; ipureintro; rfl
            iintro %v ⟨%hv, endCRC, pendCRC⟩
            subst hv
            (try wp_auto)
            wp_apply (wp_tail w locks ls lt (DFrac.own 1) (DFrac.own 1)) $$ [Hlocks Hls] as ⟨Hlocks, Hls⟩
            · iframe
            (try wp_auto)
            unfold walTailW
            icases Htw with ⟨Hf, Hfd, Hoff, Hk, %m, %bs, Hm, Hby, %hp, Hv⟩
            ihave #Hioi : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.ioutil $$ []
            · iPkgInit
            wp_apply (wp_newFileEncoder fl fdl _ _ (W64 (lay.wr + ([] : List w8).length))
              (if pend = [] then c' else pC) hfdl
              (by simpa using hso1) (by simpa using hso2)) $$ [Hf Hoff] as %e ⟨Henc, Hf, Hoff, %hne⟩
            · iframe; iframe #
            (try wp_auto)
            obtain ⟨gs0, rfl⟩ := List.getLast?_eq_some_iff.1 hglast
            obtain ⟨rfl, rfl⟩ := hjd
            have hfI : fsI.length = gs0.length := by simpa using hnI
            have hft : fls.getD gs0.length null = fl := by rw [← hfI, ← hlsl]; exact hgetD
            have hfk0 : ∀ (k : Nat) (F : DecFile GF) (g : SegG), fsI[k]? = some F → gs0[k]? = some g →
                ∃ (f : Loc) (fd : w64) (lo lk : Option Bool), fls[k]? = some f ∧
                  F.S = walFileS f fd (child dir g.name) (walSegFd true lo lk g.ino) g := fun k F g h1 h2 =>
              (hfk k F g (by rw [hfsI, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]; exact h1)
                (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2)).2.2
            obtain ⟨hlastN, hXt⟩ := hglastN trivial
            have hlastN := hlastN gl hglast
            have hsz0 : ∀ g ∈ gs0, g.om.size = g.bs.length := fun g hg => hgsz g (List.mem_append_left _ hg)
            have hls0 : ls.length = gs0.length := by rw [hlsl, hfI]
            have hfll0 : gs0.length ≤ fls.length := by rw [hfll]; simp
            ihave Henc : (⌜e = null⌝ ∨ ∃ c : w32, ownEncoder e (wal.fileWi fl) c []) $$ [Henc]
            · iright; iexists _; iexact Henc
            rw [← hft]
            ihave Hph := walPerm_ofW hWR dir _ $$ Hph
            iapply readAll_failSynced Mr R jr rt w dir s Q dc _ _ rfl lg locks ls lt fls fp _ _ hj gs0 gl fsI df dfd _ qpp γt
              d0.H d0.metadata lay.cuts lay.wr m bs fdl e hfI hls0 hfll0 hfk0 hlastN hiL hXt hsz0 hp.2.1 hwrT
              $$ Hinv Hgh HQ Hlg Hzap Hdir Hlocks Hls Hfp Hpipe Hns HmuE Henv Hdff Hdf Hdfs Hph Hn Hout Hnf Hkd Hlks Hleft
              Htf Hf Hfd Hk Hm Hby Hv He Henc
            iintro %dq HQ Hrf
            wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hlocked]
            · ipureintro; trivial
            iapply HΦ
            iframe Hp Hperm
            iexists dq
            iframe HQ
            ileft
            isplitr
            · ipureintro; simp
            isplitl [Hrf]
            · iexact Hrf
            iframe Hterm; iexact Hrd
          · -- `match`: the success (phase 4); the fold at the state read at the commit (`d0`, `lay`, `kk`)
            have hR0eq1 : rdRest walCodec (fs.map (·.bs)) 0 0#32 =
                walDecodeFiles walCodec ((lay.segs.drop kk).map segImg) 0#32 := by
              rw [rdRest_start, decFiles_bs hfl (fun k F g h1 h2 => (hfk k F g h1 h2).1), hgs]
            have hfold := rdLoopP_foldP_eof hL hR0r hmt (fun r hr ht => (hR0 r hr).1.1 ht)
            rw [hR0eq1] at hfold
            have hsnap := readAll_pre_of_ne0 hab hex hwr hkk (fun y hy h => by
              obtain ⟨e, he⟩ := readAllFoldP_typ0 U s true _ .eof ⟨y, hy, h⟩
              rw [he] at hfold; cases hfold) hsn1
            obtain ⟨hsnap, hPt⟩ := hsnap
            obtain ⟨σ, hσ, hrσ⟩ := readAll_success1 hU hab hex hwr hgs hgne hghd hsnap hle1 hpre1 hfold
            simp only [Prod.mk.injEq] at hrσ
            obtain ⟨hmdσ, hhsσ, hentsσ⟩ := hrσ
            (try wp_auto)
            -- `w.state = proto.Clone(state)`
            wp_apply wp_CloneSt stp st.hs $$ [Hhs] as %m ⟨%p', %hm', #Hhs, #Hhs'0, #Hmar, #Hsrc⟩
            · iexact Hhs
            obtain ⟨hm', hp'n⟩ := hm'
            subst hm'
            ihave #Hhs' : walStIn P Mr p' st.hs false $$ []
            · unfold walStIn
              iframe Hhs'0
              isplitl
              · iintro %_; iexact Hmar
              · ipureintro; exact fun _ => hp'n
            (try wp_auto)
            -- `w.readClose` is nil in write mode; `w.start`, `w.metadata`
            subst hrc
            simp only [show zero_val GoFunc = func.nil from rfl, _root_.decide_true]
            (try wp_auto)
            -- `w.encoder, err = newFileEncoder(w.tail().File, w.decoder.LastCRC())`
            wp_apply (wp_tail w locks ls lt (DFrac.own 1) (DFrac.own 1)) $$ [Hlocks Hls] as ⟨Hlocks, Hls⟩
            · iframe
            simp only [decide_eq_false hltn]
            (try wp_auto)
            -- `endCRC := w.decoder.LastCRC(); if len(pending) > 0 { endCRC = pendCRC }`
            wp_apply (wp_LastCRC dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
            (try wp_auto)
            wp_bind (If _ _ _)
            iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
              endCRC_ptr ↦ (if pend = [] then c' else pC) ∗ pendCRC_ptr ↦ pC))) $$ [endCRC pendCRC]
            · by_cases hp0 : pend = []
              · have hc : ¬ sint.Z (W64 0) < sint.Z pv.len := by
                  have h1 := hlPS.1; have h2 := hlPS.2; rw [hlP, hp0] at h1; simp only [List.length_nil] at h1; word
                simp only [decide_eq_false hc]
                wp_auto
                rw [if_pos hp0]
                iframe; ipureintro; rfl
              · have hc : sint.Z (W64 0) < sint.Z pv.len := by
                  have h1 := hlPS.1; have h2 := hlPS.2
                  have h3 : pend.length ≠ 0 := fun h => hp0 (List.length_eq_zero_iff.1 h)
                  rw [← hlP] at h3; word
                simp only [decide_eq_true hc]
                wp_auto
                rw [if_neg hp0]
                iframe; ipureintro; rfl
            iintro %v ⟨%hv, endCRC, pendCRC⟩
            subst hv
            (try wp_auto)
            wp_apply (wp_tail w locks ls lt (DFrac.own 1) (DFrac.own 1)) $$ [Hlocks Hls] as ⟨Hlocks, Hls⟩
            · iframe
            (try wp_auto)
            ihave Htw := walTailW_mono fl fdl _ dir γt gl.ino d0.H d0.metadata lay.cuts lay.wr sz' []
              TailMetaS TailMeta (fun _ _ h => h.meta) $$ Htw
            unfold walTailW
            icases Htw with ⟨Hf, Hfd, Hoff, Hk, %m, %bs, Hm, Hby, %hp, Hv⟩
            ihave #Hioi : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.ioutil $$ []
            · iPkgInit
            wp_apply (wp_newFileEncoder fl fdl _ _ (W64 (lay.wr + ([] : List w8).length))
              (if pend = [] then c' else pC) hfdl
              (by simpa using hso1) (by simpa using hso2)) $$ [Hf Hoff] as %e ⟨Henc, Hf, Hoff, %hne⟩
            · iframe; iframe #
            (try wp_auto)
            -- `w.drop = nil; if match && snapSinceDrop > state.GetCommit() { w.drop = proto.Clone(state) }`
            iunfold walStSrc at Hsrc
            icases Hsrc with ⟨#Hcl, #Hgc⟩
            ihave #Hpr : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
            · iPkgInit
            wp_bind (If _ _ _)
            iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
              walDropPend P Mr w (if uint.nat st.hs.Commit' < uint.nat st.ssd then some st.hs else none) ∗
              state_ptr ↦ stp ∗ w_ptr ↦ w)))
              $$ [Hdropf state w]
            · wp_bind (App (Val _) (Val #()))
              iapply Hgc
              (try wp_auto)
              wp_if_destruct
              · have hcd : uint.nat st.hs.Commit' < uint.nat st.ssd := by have := Hif; word
                rw [if_pos hcd]
                (try wp_auto)
                wp_bind (App (Val _) (Val _))
                iapply Hcl $$ Hpr
                iintro %p2 %hp2 Hp2 Hm2
                (try wp_auto)
                simp only [walDropPend]
                iframe
                ipureintro; exact hp2
              · have hcd : ¬ uint.nat st.hs.Commit' < uint.nat st.ssd := by have := Hif; word
                rw [if_neg hcd]
                (try wp_auto)
                simp only [walDropPend]
                iframe
            iintro %v ⟨%hv, Hdrop, state, w⟩
            subst hv
            (try wp_auto)
            -- the ghost handle `append`; the directory's path; the files before the tail given back
            obtain ⟨rfl, rfl⟩ := hjd
            have hgsI : gs = gs.take fsI.length ++ [gl] := by
              have e1 : gs.take fsI.length = gs.dropLast := by
                rw [List.dropLast_eq_take]; congr 1; omega
              rw [e1]
              obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 hglast
              rw [hl, List.dropLast_concat]
            have hkL : ∀ (k : Nat) (F : DecFile GF) (g : SegG), fsI[k]? = some F →
                (gs.take fsI.length)[k]? = some g →
                ∃ (f : Loc) (fd : w64) (lo lk : Option Bool), fls[k]? = some f ∧
                  F.S = walFileS f fd (child dir g.name) (walSegFd true lo lk g.ino) g := by
              intro k F g h1 h2
              have hk : k < fsI.length := (List.getElem?_eq_some_iff.1 h1).1
              have h1' : fs[k]? = some F := by rw [hfsI, List.getElem?_append_left hk]; exact h1
              have h2' : gs[k]? = some g := by rw [List.getElem?_take, if_pos hk] at h2; exact h2
              obtain ⟨f, fd, lo, lk, h3, h4⟩ := (hfk k F g h1' h2').2.2
              exact ⟨f, fd, lo, lk, h3, h4⟩
            ihave #HlkL : [∗list] k ↦ lf ∈ ls, fileutil.lockedFile lf (fls.getD k null) $$ [Hlks]
            · icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hlks with ⟨H1, -⟩
              iexact H1
            have hgnL : ∀ g ∈ gs.take fsI.length, ∃ sq ix : Nat, g.name = walFileName sq ix := by
              intro g hg
              obtain ⟨k, hk⟩ := List.getElem?_of_mem (List.mem_of_mem_take hg)
              rw [← hgs, List.getElem?_drop] at hk
              obtain ⟨sq, ix, hn, -⟩ := hab.nameBound _ g hk
              exact ⟨sq, ix, hn⟩
            icases readAll_splitLeft (W := W) dir fsI (gs.take fsI.length) fls ls
              (by simp; omega) hlsl hkL hgnL $$ [Hleft HlkL]
              with ⟨HS, Hlh⟩
            · iframe Hleft HlkL
            have hSz : ∀ g ∈ gs.take fsI.length, g.om.size = g.bs.length :=
              fun g hg => hgsz g (List.mem_of_mem_take hg)
            iapply wp_notCrashed_acc _ _ rfl
            iintro Hnc
            imod walInv_appendOpening walCodec Mr R jr rt w dir s ic $$ Hinv Hnc Hgh with ⟨Hnc, Hopen, Hpw⟩
            unfold walHLoans
            icases Hnf with ⟨%Lh1, Hnf, %hLh1⟩
            have hLh1' := walHLoans_loans hin hLh1.1
            simp only [List.map_cons, List.map_nil] at hLh1'
            subst hLh1'
            icases walOpenWI_incQ w dir ic $$ Hopen with ⟨%IQ2, HIQ2, %hIQ2, Hopen⟩
            imod walInv_dirPath walCodec Mr R jr rt dir IQ2 jd Xd _ $$ Hinv Hnc Hnf [] HIQ2
              with ⟨Hnc, HIQ2, %nmd, %qd, %hdd, Hnf, Hpd⟩
            · rw [hIQ2]; iexact Hkd
            ihave Hopen := Hopen $$ HIQ2
            have hnmd : nmd = nm := Fs.child_inj (hdd.symm.trans (inArea_child hin))
            subst nmd
            ihave Hnf : walHLoans (W := W) dir none [qd, qpp] $$ [Hnf]
            · have hm := walHLoans_mk (W := W) dir rt nm [qd, qpp] hin
              simp only [List.map_cons, List.map_nil] at hm
              iapply hm $$ Hnf
            imod walInv_readGive walCodec Mr R jr rt dir γt
              ((d0.H, d0.metadata, lay.cuts, lay.wr + ([] : List w8).length, gl.ino, none) : TailG)
              (gs.take fsI.length) _ ic jd Xd hSz rfl
              $$ Hinv Hnc Htf Hk [Hv] Hkd Hout HS with ⟨Hnc, %hgv, Htf, Hk, Hv, Hout⟩
            · unfold tailVar; iexact Hv
            -- the WALs' step bound: `⧖ |H|` (`notes/bounds-plan.md`, "The WAL's segment sequence")
            imod walTail_steps walCodec Mr R jr rt dir γt
              ((d0.H, d0.metadata, lay.cuts, lay.wr + ([] : List w8).length, gl.ino, none) : TailG)
              $$ Hinv Hnc Hk Hv with ⟨Hnc, Hk, Hv, #Hstp⟩
            iframe Hnc
            imodintro
            iunfold tailVar at Hv
            imod ownSlice_persist $$ Hents with #Hents
            imod ownSlice_persist $$ Hmdv with #Hmdv
            imod receipt_zero with Hr0
            wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hlocked]
            · ipureintro; trivial
            iapply HΦ
            iframe Hp Hperm
            iexists dc
            iframe HQ
            iright
            isplitr
            · ipureintro; rfl
            isplitr
            · ipureintro; trivial
            isplitr
            · ipureintro; exact hPt
            iexists σ, esL
            rw [← hhsσ, ← hentsσ, ← hmdσ]
            iframe Hhs Hents Hein Hmdv Hnamed Hsyn1 Hlen Hpw
            isplitr
            · ipureintro; exact hσ
            -- `walOpenWF`: (b) the read's hard state the history's last; (c) the metadata read;
            -- (f) `w.dirFile`'s inode the read tie's
            have hσhs := walReadAllOk_hs hσ
            obtain ⟨mdr, hmdr⟩ := readAll_md_some walCodec_ok hab hex hwr kk hkk
              (by rw [← hR0eq1]; exact hR0r) hL.pendT hL.fold
            have hmd0 : mdr = d0.metadata := hmdd mdr hmdr
            obtain ⟨⟨s', d', hd', hH', hmd', hbd⟩, hXw⟩ := hgv
            obtain ⟨hmdl, hmdne, hnmx⟩ := hbd dir d' hd'
            simp only at hH' hmd'
            have hhist : histM d' = histM d0 := by unfold histM; rw [hH']
            rw [hmd'] at hmdl hmdne
            rw [hhist] at hnmx
            -- the drop the read decided: `walPendDrop` (`readAll_drop`)
            have hpd : (if uint.nat st.hs.Commit' < uint.nat st.ssd then some st.hs else none) =
                walPendDrop (dc.H.map WalOpG.toM) := by
              obtain ⟨g0, hg0⟩ : ∃ g0, gs.head? = some g0 := by
                cases gs with
                | nil => exact absurd rfl hgne
                | cons g0 _ => exact ⟨g0, rfl⟩
              have hg0k : lay.segs[kk]? = some g0 := by rw [← hgs, List.head?_drop] at hg0; exact hg0
              have hs0 : walNewestPair (walValidSnaps (histM d0) d0.cut) = some s := by
                rw [histM, histN, walValidSnaps_normH, ← hle1.1, ← hle1.2.1]
                exact hsnap.symm
              obtain ⟨h1, h2⟩ := readAll_drop walCodec_ok hU hab kk g0 hg0k s (hghd g0 hg0) hA.symm hL.fold hs0
                (absD_segStart_le_openPos hab hgs hgne hghd) hnmx
              simp only [histM, histN, walNeedsDrop_normH, walLastHS_normH] at h1 h2
              rw [walPendDrop, hle1.1, ← h2, h1]
              by_cases h : uint.nat (walLastHS (d0.H.map WalOpG.toM)).Commit' < uint.nat st.ssd <;> simp [h]
            -- (d) the indices
            obtain ⟨g0, hg0⟩ : ∃ g0, gs.head? = some g0 := by
              cases gs with
              | nil => exact absurd rfl hgne
              | cons g0 _ => exact ⟨g0, rfl⟩
            have hg0k : lay.segs[kk]? = some g0 := by rw [← hgs, List.head?_drop] at hg0; exact hg0
            obtain ⟨⟨hix1, hix2⟩, hix3⟩ := readAll_idx walCodec_ok hU hab hex hwr kk g0 hg0k s
              (hghd g0 hg0) hA.symm hL.fold hmt hL.idx
            -- (f) the tail's name
            obtain ⟨hlastN, hXt⟩ := hglastN trivial
            have hlastG := hlastN gl hglast
            have hglc : hj.cur !! gl.name = some (.file gl.ino) := by
              have hF : fs[fsI.length]? = some (DecFile.mk frl bsl
                  (walFileS fl fdl (child dir gl.name) (walSegFd true lol lkl gl.ino) gl)) := by
                rw [hfsI]; simp
              have hk := hfk fsI.length _ gl hF hgl
              exact hk.2.1
            have hwn : walNameP gl.name = true := by
              have hm := List.mem_of_getLast? hlastG
              unfold walNames at hm
              exact (List.mem_filter.1 (List.mem_mergeSort.1 hm)).2
            -- the tail's sequence number: `|cuts| ≤ |H|` (`WalAbsD.tailSeq`), below the receipts' bound
            ihave %hstl := preceipt_lt _ $$ Hstp
            ihave #Ha2 := HareaK
            iunfold WalFs.walAreaOk at Ha2
            icases Ha2 with ⟨-, -, -, %hRB, -⟩
            have hsq : ∃ sq ix : Nat, gl.name = walFileName sq ix ∧ sq < 2 ^ 63 + 0 := by
              have hlg : lay.segs.getLast? = some gl := by
                rw [← hgs, List.getLast?_drop] at hglast
                split at hglast
                · cases hglast
                · exact hglast
              obtain ⟨⟨ix, hix⟩, hle⟩ := hab.tailSeq gl hlg
              have hRB' := hRB.receiptBound_le
              simp only at hstl
              exact ⟨lay.cuts.length, ix, hix, by omega⟩
            have hcl64 : lay.cuts.length < 2 ^ 64 := by
              have hlg : lay.segs.getLast? = some gl := by
                rw [← hgs, List.getLast?_drop] at hglast
                split at hglast
                · cases hglast
                · exact hglast
              obtain ⟨-, hle⟩ := hab.tailSeq gl hlg
              have hRB' := hRB.receiptBound_le
              simp only at hstl
              omega
            -- the metadata slice non-nil
            ihave %hmdvl := ownSlice_len mdv _ _ $$ Hmdv
            have hmdvn : mdv ≠ slice.nil := by
              intro h0
              subst h0
              rw [hmdr] at hmdvl
              simp only [Option.getD_some] at hmdvl
              rw [hmd0] at hmdvl
              apply hmdne
              apply List.eq_nil_of_length_eq_zero
              rw [hmdvl.1]; rfl
            rw [← hpd]
            iapply (walOpenWFD_iff P Mr w dir ic _).2
            iexists (WalHS.mk d0.H d0.metadata lay.cuts gl.ino lay.wr [] [] 0 st.hs γt sz' ix.1 ix.2 0 false ic qpp)
            iframe Hdrop
            ihave Hpipe := walPipeH_mono _ _ _ _ _ (fun _ dq => True ∧ dq = DFrac.own qpp)
              (fun _ _ h => ⟨trivial, h⟩) $$ Hpipe
            iframe Hr0
            isplitl
            · unfold walHandleIn
              iexists lg, df, p', e, fp, lt, fl, mdv, locks, ls ++ [lt], fdl, dfd, child dir gl.name, dir, jd,
                func.nil
              iframe Hbefore Hlg Hzap Hdir Hdff Hdf Hmd Hst Hhs' Hdecf Hrc Hns Hmu Henti Hsnapi He Hlocks Hls Hcap
                HltL Hfp Hpipe Henv Hcrc Hpkg Hopen
              isplitr
              · unfold recBytes
                isplitr
                · ipureintro; exact hmdvn
                · rw [hmdr, Option.getD_some, hmd0]; iexact Hmdv
              isplitr
              · ipureintro; exact hne
              isplitl [Henc]
              · simp only
                rw [walHS_crc_read Mr _ rfl]
                unfold histM at hcrcE
                rw [← hcrcE]
                iexact Henc
              isplitl [Hf Hfd Hoff Hk Hm Hby Hv]
              · unfold walTailW
                iframe Hf Hfd Hoff Hk
                iexists m, bs
                iframe Hm Hby Hv
                ipureintro
                exact ⟨hp.1, hp.2.1.win, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
              isplitl [Hn Hpd Hph Hdfs Hout Htf Hnf Hlh]
              · unfold walDirH
                iexists R, qd, Xd, hj, gl.name, DirPhS.idle
                ihave Hph := walPerm_ofW hWR dir _ $$ Hph
                iframe Hkd Hn Hpd Hsi Hph Hdfs Hnamed Hnf
                isplitr
                · ipureintro; exact hWR.symm
                isplitl [Hout]
                · iapply walOutFrag_eq' (W := W) $$ Hout
                  ipureintro
                  rw [filter_out_take hgsI hgnd]
                isplitl [Htf Hlh]
                · unfold walDirLks
                  rw [List.dropLast_concat]
                  iexists γt, segStart lay.cuts (lay.first + kk),
                    (gs.take fsI.length).map (fun g => (g.name, g.ino))
                  iframe Htf Hlh
                  ipureintro
                  exact LkRel_read hab hclo1.2.1 hclo1.2.2.2.1 (hgs.trans hgsI) hcl64
                ipureintro
                exact ⟨hwn, hglc, ⟨dir, rfl⟩, hXt, hXw, hsq, fun b n hb hbw => walNames_last_max hlastG b n hb hbw⟩
              isplitr
              · ipureintro; simp
              ipureintro
              refine ⟨walHS_split_read Mr _ rfl rfl rfl hwrT, hfdl, ?_, ?_,
                ⟨fun _ => by have := hix1; rw [histM, histN, walLastIdx_normH] at this; exact this,
                  by have := hix2; rw [histM, histN, normH, walMaxSnapIdx_normFrom] at this; exact this⟩,
                hix3 hnmx⟩
              · simp only [List.length_nil, Nat.add_zero]; exact hsz'.1
              · rw [hsz'.2]; exact hszb
            ipureintro
            refine ⟨⟨rfl, ?_⟩, ?_, rfl⟩
            · simp only
              rw [hhsσ, hσhs, hle1.1]
            · simp only; exact hmdl
      · exact absurd hio hEu.2.1
      · exfalso
        obtain ⟨t, rfl⟩ := goFail_badRec hgf.1
        have h2 := hgf.2
        cases t
        · exact h2.2 rfl
        · exact hEu.1 h2
    · -- not `io.EOF`: the decoder's error
      simp only [heof, decide_false]
      (try wp_auto)
      wp_apply hHs.reset stp st.hs $$ Hhs as Hhs
      (try wp_auto)
      ihave Hst := streams_loop0 fs fsD kD hkD $$ [Hleft Hpb]
      · iframe Hleft; iapply decPostB_streams $$ Hpb
      obtain ⟨rfl, rfl⟩ := hjd
      obtain ⟨hlastN, hXt⟩ := hglastN trivial
      ihave Hph := walPerm_ofW hWR dir _ $$ Hph
      -- the look's claim and probe path back (P6b fix A)
      iapply wp_notCrashed_acc _ _ rfl
      iintro Hnc
      imod walInv_returnClaimPath walCodec Mr R jr rt dir nm nmw qProbe qn qpp _ _ hin
        $$ Hinv Hnc Hnf Hnw HprobePath with ⟨Hnc, Hnf⟩
      imodintro
      iframe Hnc
      ihave #HmuE := Iris.BI.exists_intro (Ψ := fun γ => sync.isMutex γ _ _) _ $$ Hmu
      iapply readAll_failPend Mr R jr rt w dir s Q dc _ _ rfl lg locks _ fls fp _ _ hj gs fs df dfd _ qpp γt _ d0 lay glr
        hglr hfl hll hfll hfk (hlastN glr hglr) hXt hgsz ⟨htm, hzf1, hdur1⟩ (by rw [tailStream_eq]; exact hwr)
        $$ Hinv Hgh HQ Hlg Hzap Hdir Hlocks Hls Hfp Hpipe Hns HmuE Henv Hdff Hdf Hdfs Hph Hn Hout Hnf Hk Hlks He Hst
        Htf Htk Htv
      iintro %dq HQ Hrf
      wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hlocked]
      · ipureintro; trivial
      iapply HΦ
      iframe Hp Hperm
      iexists dq
      iframe HQ
      ileft
      isplitr
      · ipureintro; simp
      isplitl [Hrf]
      · iexact Hrf
      isplitl
      · iapply errIsTerm_of_decUe _ (by simp) $$ Hue
      · iunfold decUe at Hue
        icases Hue with ⟨-, #Hrd⟩
        iapply errReadableOrNil_ne _ (by simp); iexact Hrd
  · -- the body: `err == nil`
    dsimp only
    (try wp_auto)
    iunfold decPost at Hpost
    iunfold decPostB at Hpost
    icases Hpost with ⟨⟨%k, Hk, Hm⟩ | ⟨%hio, -, -⟩ | ⟨%k, %sx, %offx, %cx, %hgf, -⟩, #Hans, -⟩
    · ihave Hleft := leftS_merge fs fsD kD k hkD $$ [Hleft Hk]
      · iframe
      generalize hgd : goDecode walCodec (List.map (fun x => x.bs) fsD) off c = gd
      rcases gd with ⟨r, fs', off', c'⟩ | ⟨sx, fs', off', c'⟩
      · icases Hm with ⟨%hok, Hr, Hdec⟩
        have hfs' := hok.2
        subst hfs'
        simp only [_root_.decide_true, ↓reduceIte]
        wp_auto
        wp_apply wp_GetType $$ Hr as Hr
        have hdec0 : ¬ (r.typ = crcType ∧ crcRecBad c' r) → RecDec U r ∧ (r.typ ≠ 0#64 → RecMd d0.metadata r) :=
          fun hnc => ⟨(hR0 r (rdLoopP_mem hL hgd hnc)).1, fun h0 => (hR0 r (rdLoopP_mem hL hgd hnc)).2
            (rdLoopP_memTW hL hgd hnc h0)⟩
        wp_if_destruct
        · -- EntryType: to `pending`
          have hT : r.typ = entryType := Hif
          have hcnt := segmentCount_other (accA ++ accP) r (by rw [hT]; decide)
          have hnc : ¬ (r.typ = crcType ∧ crcRecBad c' r) := by
            rw [hT]; simp [entryType, crcType]
          obtain ⟨e, he⟩ := (hdec0 hnc).1.1 hT
          have hL' := rdLoopP_ent hL hgd hT he
          ihave %hlP := walEntsIn_len P pendL pend $$ Hpin
          ihave %hlPS := ownSlice_len (GF := GF) pv _ pendL $$ Hpv
          unfold ownRec
          icases Hr with ⟨%v, Hl, Ht, Hc, Hd⟩
          (try wp_auto)
          by_cases hp0 : pend = []
          case' pos =>
            rw [if_pos hp0, if_pos hp0] at hL'
            have hz : pendL.length = 0 := by rw [hlP, hp0]; rfl
            wp_if_destruct
            rotate_left
            · exfalso; apply Hif; have h1 := hlPS.1; have h2 := hlPS.2; rw [hz] at h1; word
          case' neg =>
            rw [if_neg hp0, if_neg hp0] at hL'
            wp_if_destruct
            · exfalso; apply hp0; rw [← List.length_eq_zero_iff, ← hlP, hlPS.1]; word
          all_goals
            wp_apply wp_UnmarshalEnt v.Data' _ r.data e he $$ [Hd] as %el ⟨Hd, #Hel⟩
            · iexact Hd
            wp_apply wp_slice_literal (V := Loc) [el]
            isplitr
            · ipureintro; rfl
            iintro %asl ⟨Hasl, Hcl⟩
            wp_apply wp_slice_append $$ [Hpv Hpcap Hasl] as %pv' ⟨Hpv, Hpcap, -⟩
            · iframe
            (try wp_auto)
            wp_apply (wp_LastOffset dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
            (try wp_auto)
            wp_apply (wp_LastCRC dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
            (try wp_auto)
            wp_for_post
            wp_apply (wp_Decode walCodec dec «$r0_ptr» IoE eof ueof (fsD.drop k) off' c' rfl)
              $$ [Hdec Hl] as %e' Hpost
            · iframe Hdec Hdenv; unfold ownRecAny; iexists v; iexact Hl
            ihave Hpin2 := walEntsIn_snoc P pendL pend el e $$ [Hpin]
            · iframe; iexact Hel
            iframe
            iexists accA, accP ++ [r], pend ++ [e], fsD.drop k, kD + k, off', c', st, ix, e', mdv, stp, entsv, esL,
              pv', pendL ++ [el], _, _, altv, altL
            rw [← List.append_assoc, hcnt]
            iframe
            ipureintro
            exact ⟨hL', by rw [hkD, List.drop_drop], hmdn, hmdd⟩
        -- not an entry record: the pending entries count (`for _, e := range pending`)
        have hTn : r.typ ≠ entryType := Hif
        have hfl0 := rdLoopP_flushStart hL
        have hlenP := rdLoopP_pend_len hL
        ihave %hlP := walEntsIn_len P pendL pend $$ Hpin
        ihave %hlPS := ownSlice_len (GF := GF) pv _ pendL $$ Hpv
        (try wp_auto)
        ihave HF : (∃ (jf : Nat) (ev : Loc) (ents : List EntryM) (entsv : GoSlice) (esL : List Loc) (ij : w64)
            (dsc : Bool) (st1 : RAState) (altv : GoSlice) (altL : List Loc),
            "i" ∷ i_ptr ↦ W64 jf ∗ "e" ∷ e_ptr ↦ ev ∗ "Hdisc" ∷ discarded_ptr ↦ dsc ∗
            "ents" ∷ ents_ptr ↦ entsv ∗ "Hents" ∷ entsv ↦* esL ∗
            "Hecap" ∷ ownSliceCap Loc entsv (DFrac.own 1) ∗ "Hein" ∷ walEntsIn P esL ents ∗
            "Henti" ∷ structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"enti" w ↦ ij ∗
            "alt" ∷ alt_ptr ↦ altv ∗ "Haltv" ∷ altv ↦* altL ∗
            "Hacap" ∷ ownSliceCap Loc altv (DFrac.own 1) ∗ "Hain" ∷ walEntsIn P altL st1.alt ∗
            "altDiscarded" ∷ altDiscarded_ptr ↦ st1.altDisc ∗ "altOK" ∷ altOK_ptr ↦ st1.altOk ∗
            "%hF" ∷ ⌜jf ≤ pend.length ∧
              ((accA ++ accP.take jf).map (fun r => (r.typ, r.data))).foldlM (raStep U s) raInit = .ok st1 ∧
              (accA ++ accP.take jf).foldl (raIdx U s) (W64 0, W64 0) = (ij, ix.2) ∧
              st1.ents = ents ∧ st1.disc = dsc ∧
              (st1.md = st.md ∧ st1.hs = st.hs ∧ st1.matched = st.matched ∧ st1.und = st.und ∧
                st1.ssd = st.ssd)⌝ : IProp GF)
          $$ [i e Hdisc ents Hents Hecap Hein Henti alt Haltv Hacap Hain altDiscarded altOK]
        · iexists 0, _, st.ents, entsv, esL, ix.1, st.disc, st, altv, altL
          iframe
          ipureintro
          exact ⟨Nat.zero_le _, hfl0.1, hfl0.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        wp_for HF
        by_cases hjf : jf < pend.length
        · have hc : sint.Z (W64 (jf : Int)) < sint.Z pv.len := by have := hF.1; word
          simp only [decide_eq_true hc, _root_.decide_true, ↓reduceIte]
          (try wp_auto)
          have h0 : 0 ≤ sint.Z (W64 (jf : Int)) := by have := hF.1; word
          simp only [h0, hc, _root_.and_self, ↓reduceIte]
          have hsj : (sint.Z (W64 (jf : Int))).toNat = jf := by have := hF.1; word
          obtain ⟨el, hel⟩ : ∃ el, pendL[jf]? = some el := ⟨_, List.getElem?_eq_getElem (by omega)⟩
          obtain ⟨e, hej⟩ : ∃ e, pend[jf]? = some e := ⟨_, List.getElem?_eq_getElem hjf⟩
          wp_apply (wp_load_slice_index (t := go_etcd_io.raft.v3.raftpb.Entry.ty.PointerType) pv
            (sint.Z (W64 (jf : Int))) pendL (DFrac.own 1) el h0) $$ [Hpv] as Hpv
          · iframe; ipureintro; rw [hsj]; exact hel
          icases persistent_entails_left (walEntsIn_lookup P pendL pend jf el e hel hej) $$ Hpin with ⟨Hpin, #Hel⟩
          (try wp_auto)
          -- `if undecided && altOK { alt, altDiscarded, ok = appendEntry(alt, altDiscarded, w.start.GetIndex(), e);
          -- if !ok { altOK = false } }` (`raAlt`)
          obtain ⟨stA, hstA⟩ : ∃ stA, stA = raAlt (uint.nat s.1) st1 e := ⟨_, rfl⟩
          wp_bind (If (If _ _ _) _ _)
          iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (altv' : GoSlice) (altL' : List Loc),
              alt_ptr ↦ altv' ∗ altv' ↦* altL' ∗ ownSliceCap Loc altv' (DFrac.own 1) ∗ walEntsIn P altL' stA.alt ∗
              altDiscarded_ptr ↦ stA.altDisc ∗ altOK_ptr ↦ stA.altOk ∗ w_ptr ↦ w ∗
              structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"start" w ↦ sp ∗ e_ptr ↦ el)))
            $$ [alt Haltv Hacap Hain altDiscarded altOK w Hstart e]
          · cases hu : st.und
            · -- not undecided
              have hA1 : stA = st1 := by
                rw [hstA, raAlt, if_neg (by rw [hF.2.2.2.2.2.2.2.2.1, hu]; simp)]
              rw [hA1]
              (try wp_auto)
              isplitr
              · ipureintro; simp
              iexists altv, altL
              iframe
            · (try wp_auto)
              cases hao : st1.altOk
              · have hA1 : stA = st1 := by
                  rw [hstA, raAlt, if_neg (by rw [hao]; simp)]
                rw [hA1, hao]
                (try wp_auto)
                isplitr
                · ipureintro; simp
                iexists altv, altL
                iframe
              · have hcond : (st1.und && st1.altOk) = true := by rw [hF.2.2.2.2.2.2.2.2.1, hu, hao]
                (try wp_auto)
                wp_apply wp_SnapIndex sp s $$ Hsp
                (try wp_auto)
                wp_apply wp_appendEntry altv altL st1.alt st1.altDisc s.1 el e $$ [Haltv Hacap Hain]
                  as %sl' %d' %okb ⟨%esL', %es', Haltv, Hacap, Hain, %hae⟩
                · iframe; iexact Hel
                rcases hr : readEnt (uint.nat s.1) (st1.alt, st1.altDisc) e with _ | r
                · have hA1 : stA = { st1 with altOk := false } := by
                    subst hstA; simp only [raAlt, hcond, hr, ↓reduceIte]
                  rw [hr] at hae
                  obtain ⟨rfl, rfl, rfl⟩ := hae
                  rw [hA1]
                  (try wp_auto)
                  (try simp only [Bool.not_false, Bool.not_true, ↓reduceIte])
                  (try wp_auto)
                  isplitr
                  · ipureintro; simp
                  iexists sl', esL'
                  try simp only
                  iframe
                · have hA1 : stA = { st1 with alt := r.1, altDisc := r.2 } := by
                    subst hstA; simp only [raAlt, hcond, hr, ↓reduceIte]
                  rw [hr] at hae
                  obtain ⟨rfl, rfl, rfl⟩ := hae
                  rw [hA1]
                  (try wp_auto)
                  (try simp only [Bool.not_false, Bool.not_true, ↓reduceIte])
                  (try wp_auto)
                  isplitr
                  · ipureintro; simp
                  iexists sl', esL'
                  try simp only [hao]
                  iframe
          iintro %v ⟨%hv, %altv', %altL', alt, Haltv, Hacap, Hain, altDiscarded, altOK, w, Hstart, e⟩
          subst hv
          subst hstA
          (try wp_auto)
          ihave %hlE := walEntsIn_len P esL ents $$ Hein
          ihave %hlS := ownSlice_len (GF := GF) entsv _ esL $$ Hents
          ihave %hcS := ownSliceCap_wf (GF := GF) (V := Loc) entsv _ $$ Hecap
          wp_apply wp_EntIndex el e $$ Hel
          wp_apply wp_SnapIndex sp s $$ Hsp
          by_cases hle : uint.nat e.Index' ≤ uint.nat s.1
          · -- at or below the start: `ents = ents[:0]`
            have hre : readEnt (uint.nat s.1) (ents, dsc) e = some ([], false) := by simp [readEnt, hle]
            have hraE := raEnt_of hF.2.2.2.1 hF.2.2.2.2.1 hre
            have hstep := rdLoopP_flushStep hL.pendT hL.pendD hF.2.1 hF.2.2.1 hej hraE
            wp_if_destruct
            · have hb : (0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 0) ∧
                  sint.Z (W64 0) ≤ sint.Z entsv.cap) := by
                refine ⟨by decide, Int.le_refl _, ?_⟩
                have : sint.Z (W64 0) = 0 := rfl
                omega
              simp only [hb]
              icases ownSlice_slice_with_cap (W64 0) (W64 0) entsv esL ⟨by decide, Int.le_refl _, by
                  have : sint.Z (W64 0) = 0 := rfl
                  omega⟩ $$ [Hents Hecap] with ⟨-, Hents, Hecap⟩
              · iframe
              rw [show subslice (sint.nat (W64 0)) (sint.nat (W64 0)) esL = [] by simp [subslice]]
              wp_auto
              wp_apply wp_EntIndex el e $$ Hel
              wp_apply wp_SnapIndex sp s $$ Hsp
              wp_if_destruct
              · exfalso; word
              wp_apply wp_EntIndex el e $$ Hel
              (try wp_auto)
              wp_for_post
              iframe
              iexists jf + 1, el, [], _, [], e.Index', false,
                raFlush (uint.nat s.1) st1 e ([], false), altv', altL'
              rw [show W64 (jf : Int) + W64 1 = W64 ((jf + 1 : Nat) : Int) by word]
              iframe
              isplitr
              · simp only [walEntsIn]; iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2; iempintro
              ipureintro
              exact ⟨hjf, hstep.1, hstep.2, rfl, rfl, flush_keep hraE hF.2.2.2.2.2⟩
            · exfalso; apply Hif; word
          · -- above the start: the offset
            have hlt : uint.nat s.1 < uint.nat e.Index' := by omega
            wp_if_destruct
            · exfalso; word
            wp_apply wp_EntIndex el e $$ Hel
            wp_apply wp_SnapIndex sp s $$ Hsp
            wp_if_destruct
            · wp_apply wp_EntIndex el e $$ Hel
              wp_apply wp_SnapIndex sp s $$ Hsp
              (try wp_auto)
              have hoff := entOff_nat e.Index' s.1 hlt
              wp_if_destruct
              · -- `offset > len(ents)`: `ErrSliceOutOfRange`
                cases dsc
                case true =>
                  -- `offset > len(ents) && discarded`: the entry is dropped (`w.enti = e.Index`, `continue`)
                  have h2 : ¬ uint.nat e.Index' - uint.nat s.1 - 1 ≤ ents.length := by
                    have h1 : uint.Z entsv.len < uint.Z (e.Index' - s.1 - W64 1) := Hif
                    rw [← hoff]; word
                  have hre : readEnt (uint.nat s.1) (ents, true) e = some (ents, true) := by
                    simp only [readEnt, hle, h2, ↓reduceIte]
                  have hraE := raEnt_of hF.2.2.2.1 hF.2.2.2.2.1 hre
                  have hstep := rdLoopP_flushStep hL.pendT hL.pendD hF.2.1 hF.2.2.1 hej hraE
                  (try wp_auto)
                  wp_apply wp_EntIndex el e $$ Hel
                  (try wp_auto)
                  wp_for_post
                  iframe
                  iexists jf + 1, el, ents, entsv, esL, e.Index', true,
                    raFlush (uint.nat s.1) st1 e (ents, true), altv', altL'
                  rw [show W64 (jf : Int) + W64 1 = W64 ((jf + 1 : Nat) : Int) by word]
                  iframe
                  ipureintro
                  exact ⟨hjf, hstep.1, hstep.2, rfl, rfl, flush_keep hraE hF.2.2.2.2.2⟩
                (try wp_auto)
                simp only [decide_eq_true Hif, ↓reduceIte]
                (try wp_auto)
                by_cases htry : st.matched = false ∧ fb ≠ null
                case' pos =>
                  obtain ⟨hm, hfb⟩ := htry
                  (try wp_auto)
                  simp only [hm, Bool.not_false, _root_.decide_true, ↓reduceIte]
                  (try wp_auto)
                  simp only [decide_eq_false hfb, Bool.not_false, ↓reduceIte]
                  (try wp_auto)
                  icases Hrange with (%hf | ⟨%v, %ns, Hv, Hnames, %hF⟩)
                  · exact False.elim (hfb hf)
                  obtain ⟨hfirst, hltF, hdirL, rfl, hdrop⟩ := hF
                  let out : WalOut := ⟨gs.map (·.ino), [(j, .except X)], [dir]⟩
                  icases walOpening_incQ w dir s ic $$ Hgh with ⟨%IQ3, HIQ3, %hIQ3, Hgh⟩
                  let accP := prefixScanState (W := W) R jr rt dir IQ3 j X hj qProbe (1 : Qp).half.half
                    out γt (<[dir := segStart lay.cuts (lay.first + kk)]> (∅ : GMap GoString Nat)) Mr lg
                  have hhead : ∀ nm, (walNames hj.cur)[sint.nat v.first']? = some nm → ∀ sq ix,
                      nm = walFileName sq ix → ix < 2 ^ 64 → ix ≤ uint.nat s.1 := by
                    intro nm hn sq ix he hix
                    have hnm' := congrArg List.head? hdrop
                    rw [List.head?_drop, hn, List.head?_map] at hnm'
                    obtain ⟨g0, hg0, hname⟩ := Option.map_eq_some_iff.1 hnm'.symm
                    exact hghd g0 hg0 sq ix (hname.trans he) hix
                  have hpfiles := fun i hi nm hn => readAll_prefix_file Mr U hU wp_probe R jr rt dir IQ3 j X hj
                    qProbe (1 : Qp).half.half γt (<[dir := segStart lay.cuts (lay.first + kk)]> (∅ : GMap GoString Nat)) gs out lg (sint.nat v.first') i nm s.1 hdirL hclo1.1 rfl
                    hi hltF hn hdrop (decFiles_names hfl (fun k F g h1 h2 => (hfk k F g h1 h2).2.1)) hhead
                  ihave HphR := walPerm_ofW hWR dir _ $$ Hph
                  ihave Hacc : accP $$ [HprobePath HphR Hn Hout Htf HIQ3]
                  · unfold accP prefixScanState
                    rw [hIQ3]
                    iframe Hpkg Hzap HosI Hsi Hinv Hk
                    unfold probeAccess; iintro Hnc; imodintro; unfold probeHandles; iframe
                  wp_apply (wp_reopen accP w fb lg sp dir s v (walNames hj.cur) (by omega) (by omega) hpfiles)
                    $$ [Hlg Hdir Hstart Hv Hnames Hacc] as %errP ⟨#HdP, HP, Hlg, Hdir, Hstart, Hv, Hnames⟩
                  · iframe; iframe #
                  iapply wp_notCrashed_acc _ _ rfl
                  iintro Hnc
                  iunfold accP at HP
                  iunfold prefixScanState at HP
                  icases HP with ⟨-, -, -, -, -, -, HP⟩
                  iunfold probeAccess at HP
                  imod HP $$ Hnc with ⟨Hnc, HP⟩
                  imodintro; iframe Hnc
                  iunfold probeHandles at HP
                  icases HP with ⟨HprobePath, HphR, Hn, Hout, Htf, HIQ3⟩
                  ihave Hgh := Hgh $$ HIQ3
                  ihave Hph : osCallPerm (callKey W.roots dir) (1 : Qp).half.half $$ [HphR]
                  · rw [hWR]; iexact HphR
                  cases errP
                  case' ok err =>
                    (try wp_auto)
                    wp_for_post
                    wp_for_post
                    ihave Hst := streams_loop fs fsD kD k hkD $$ [Hleft Hdec]
                    · iframe Hleft; iapply ownDecoder_streams $$ Hdec
                    obtain ⟨rfl, rfl⟩ := hjd
                    obtain ⟨hlastN, hXt⟩ := hglastN trivial
                    ihave Hph := walPerm_ofW hWR dir _ $$ Hph
                    -- the look's claim and probe path back (P6b fix A)
                    iapply wp_notCrashed_acc _ _ rfl
                    iintro Hnc
                    imod walInv_returnClaimPath walCodec Mr R jr rt dir nm nmw qProbe qn qpp _ _ hin
                      $$ Hinv Hnc Hnf Hnw HprobePath with ⟨Hnc, Hnf⟩
                    imodintro
                    iframe Hnc
                    ihave #HmuE := Iris.BI.exists_intro (Ψ := fun γ => sync.isMutex γ _ _) _ $$ Hmu
                    iapply readAll_failPend Mr R jr rt w dir s Q dc _ _ rfl lg locks _ fls fp _ _ hj gs fs df dfd _ qpp γt _ d0 lay glr
                      hglr hfl hll hfll hfk (hlastN glr hglr) hXt hgsz ⟨htm, hzf1, hdur1⟩ (by rw [tailStream_eq]; exact hwr)
                      $$ Hinv Hgh HQ Hlg Hzap Hdir Hlocks Hls Hfp Hpipe Hns HmuE Henv Hdff Hdf Hdfs Hph Hn Hout Hnf Hk Hlks He Hst
                      Htf Htk Htv
                    iintro %dq HQ Hrf
                    wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hlocked]
                    · ipureintro; trivial
                    iapply HΦ
                    iframe Hp Hperm
                    iexists dq
                    iframe HQ
                    ileft
                    isplitr
                    · ipureintro; simp
                    isplitl [Hrf]
                    · iexact Hrf
                    icases HdP with (%h0 | #Ht)
                    · cases h0
                    · iexact Ht
                  case' nil =>
                    (try wp_auto)
                case' neg =>
                  by_cases hm : st.matched = false
                  case' pos =>
                    have hf : fb = null := by
                      by_cases hn : fb = null
                      · exact hn
                      · exact False.elim (htry ⟨hm, hn⟩)
                    (try wp_auto)
                    simp only [hm, hf, Bool.not_false, intoVal_eq_iff, _root_.decide_true, Bool.not_true,
                      Bool.false_eq_true, ↓reduceIte]
                    (try wp_auto)
                  case' neg =>
                    have ht : st.matched = true := by cases h : st.matched <;> simp_all only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true]
                    (try wp_auto)
                    simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    (try wp_auto)
                all_goals
                  ihave #Hwi : (wal.walInit : IProp GF) $$ []
                  · iapply isPkgInit_access $$ Hpkg
                  ihave #HeX := wal.walInit_ErrSliceOutOfRange $$ Hwi
                  ihave #Herrs_HeX : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
                  · iPkgInit
                  ihave #HeXv := HeX
                  ihave #HeX_ok := wal.errVar_ok _ $$ Herrs_HeX HeX
                  icases HeX_ok with ⟨%eX, #HeX, #HeXok, -, #HeXtr⟩
                  ihave #Hrd := wal.errVar_readable _ (GoInterface.ok eX) $$ [HeXv HeX]
                  · iframe HeXv HeX
                  (try wp_auto)
                  wp_apply wp_SnapIndex sp s $$ Hsp
                  wp_apply wp_SnapTerm sp s $$ Hsp
                  wp_apply wp_EntIndex el e $$ Hel
                  wp_apply wp_EntTerm el e $$ Hel
                  (try wp_auto)
                  wp_apply wp_slice_literal
                  isplitr
                  · ipureintro; rfl
                  iintro %asl ⟨Hasl, -⟩
                  wp_apply wp_ErrorfW _ _ [GoInterface.ok eX, interface.mkOk go.uint64 #s.1,
                      interface.mkOk go.uint64 #s.2, interface.mkOk go.uint64 #e.Index',
                      interface.mkOk go.uint64 #e.Term', interface.mkOk go.int #entsv.len] [eX] eX ?wf ?w1 (by simp)
                    $$ [Hasl] as %e1 ⟨#He1, #HwE⟩
                  case wf => errargs_wf
                  case w1 => wraps_err
                  · iframe
                    iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => errOk (GF := GF) e)).2
                    iexact HeXok
                  ihave #Htr := errTreeTerm_wrapsTo e1 _ $$ [HwE HeXtr]
                  · iframe HwE HeXtr
                  ihave #Hrd1 := errReadable_wrapsTo e1 _ $$ [HwE He1 Hrd]
                  · iframe HwE He1 Hrd
                  (try wp_auto)
                  wp_for_post
                  wp_for_post
                  ihave Hst := streams_loop fs fsD kD k hkD $$ [Hleft Hdec]
                  · iframe Hleft; iapply ownDecoder_streams $$ Hdec
                  obtain ⟨rfl, rfl⟩ := hjd
                  obtain ⟨hlastN, hXt⟩ := hglastN trivial
                  ihave Hph := walPerm_ofW hWR dir _ $$ Hph
                  -- the look's claim and probe path back (P6b fix A)
                  iapply wp_notCrashed_acc _ _ rfl
                  iintro Hnc
                  imod walInv_returnClaimPath walCodec Mr R jr rt dir nm nmw qProbe qn qpp _ _ hin
                    $$ Hinv Hnc Hnf Hnw HprobePath with ⟨Hnc, Hnf⟩
                  imodintro
                  iframe Hnc
                  iapply readAll_failPend Mr R jr rt w dir s Q dc _ _ rfl lg locks _ fls fp _ _ hj gs fs df dfd _ qpp γt _ d0 lay glr
                    hglr hfl hll hfll hfk (hlastN glr hglr) hXt hgsz ⟨htm, hzf1, hdur1⟩ (by rw [tailStream_eq]; exact hwr)
                    $$ Hinv Hgh HQ Hlg Hzap Hdir Hlocks Hls Hfp Hpipe Hns HmuE Henv Hdff Hdf Hdfs Hph Hn Hout Hnf Hk Hlks He Hst
                    Htf Htk Htv
                  iintro %dq HQ Hrf
                  wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hlocked]
                  · ipureintro; trivial
                  iapply HΦ
                  iframe Hp Hperm
                  iexists dq
                  iframe HQ
                  ileft
                  isplitr
                  · ipureintro; simp
                  isplitl [Hrf]
                  · iexact Hrf
                  ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
                  · iPkgInit
                  isplitl
                  · iapply errIsTerm_of_tree $$ Herrs Htr
                  · iexact Hrd1
              · -- `ents = append(ents[:offset], e)`
                have hoL : uint.nat (e.Index' - s.1 - W64 1) ≤ esL.length := by
                  have h1 : ¬ uint.Z entsv.len < uint.Z (e.Index' - s.1 - W64 1) := Hif
                  word
                have hon : uint.nat (e.Index' - s.1 - W64 1) = uint.nat e.Index' - uint.nat s.1 - 1 := hoff
                have hre : readEnt (uint.nat s.1) (ents, dsc) e =
                    some (ents.take (uint.nat e.Index' - uint.nat s.1 - 1) ++ [e], dsc) := by
                  have h2 : uint.nat e.Index' - uint.nat s.1 - 1 ≤ ents.length := by omega
                  simp only [readEnt, hle, h2, ↓reduceIte]
                have hraE := raEnt_of hF.2.2.2.1 hF.2.2.2.2.1 hre
                have hstep := rdLoopP_flushStep hL.pendT hL.pendD hF.2.1 hF.2.2.1 hej hraE
                have hsZ : sint.Z (e.Index' - s.1 - W64 1) ≤ sint.Z entsv.len := by word
                have hb : (0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (e.Index' - s.1 - W64 1) ∧
                    sint.Z (e.Index' - s.1 - W64 1) ≤ sint.Z entsv.cap) := by
                  have : sint.Z (W64 0) = 0 := rfl
                  refine ⟨by decide, ?_, by omega⟩
                  rw [this]; word
                simp only [decide_eq_false Hif, ↓reduceIte]
                (try wp_auto)
                simp only [hb]
                icases ownSlice_slice_with_cap (W64 0) (e.Index' - s.1 - W64 1) entsv esL
                    ⟨hb.1, hb.2.1, hsZ⟩ $$ [Hents Hecap] with ⟨-, Hents, Hecap⟩
                · iframe
                have hsub : subslice (sint.nat (W64 0)) (sint.nat (e.Index' - s.1 - W64 1)) esL =
                    esL.take (uint.nat e.Index' - uint.nat s.1 - 1) := by
                  have h0 : sint.nat (W64 0) = 0 := rfl
                  have h1 : sint.nat (e.Index' - s.1 - W64 1) = uint.nat e.Index' - uint.nat s.1 - 1 := by
                    rw [← hon]; word
                  rw [h0, h1]; simp [subslice]
                rw [hsub]
                ihave #Hein' := walEntsIn_take P esL ents (uint.nat e.Index' - uint.nat s.1 - 1) $$ Hein
                (try wp_auto)
                wp_apply wp_slice_literal (V := Loc) [el]
                isplitr
                · ipureintro; rfl
                iintro %asl ⟨Hasl, Hcl⟩
                wp_apply wp_slice_append $$ [Hents Hecap Hasl] as %sl' ⟨Hents, Hecap, -⟩
                · iframe
                (try wp_auto)
                wp_apply wp_EntIndex el e $$ Hel
                (try wp_auto)
                wp_for_post
                ihave Hein2 := walEntsIn_snoc P (esL.take (uint.nat e.Index' - uint.nat s.1 - 1))
                  (ents.take (uint.nat e.Index' - uint.nat s.1 - 1)) el e $$ []
                · isplitr
                  · iexact Hein'
                  · iexact Hel
                iframe
                iexists jf + 1, el, ents.take (uint.nat e.Index' - uint.nat s.1 - 1) ++ [e], sl', _, e.Index', dsc,
                  raFlush (uint.nat s.1) st1 e (ents.take (uint.nat e.Index' - uint.nat s.1 - 1) ++ [e], dsc),
                  altv', altL'
                rw [show W64 (jf : Int) + W64 1 = W64 ((jf + 1 : Nat) : Int) by word]
                iframe
                ipureintro
                exact ⟨hjf, hstep.1, hstep.2, rfl, rfl, flush_keep hraE hF.2.2.2.2.2⟩
            · exfalso; apply Hif; word
        have hc : ¬ sint.Z (W64 (jf : Int)) < sint.Z pv.len := by have := hF.1; word
        simp only [decide_eq_false hc, intoVal_eq_iff, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hjl : jf = pend.length := by have := hF.1; omega
        try simp only [_root_.decide_true, ↓reduceIte]
        (try wp_auto)
        -- `pending = pending[:0]`
        ihave %hcP := ownSliceCap_wf (GF := GF) (V := Loc) pv _ $$ Hpcap
        have hbP : (0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z pv.cap) := by
          refine ⟨by decide, Int.le_refl _, ?_⟩
          have : sint.Z (W64 0) = 0 := rfl
          omega
        simp only [hbP]
        icases ownSlice_slice_with_cap (W64 0) (W64 0) pv pendL ⟨by decide, Int.le_refl _, by
            have : sint.Z (W64 0) = 0 := rfl
            have := hlPS.2
            omega⟩ $$ [Hpv Hpcap] with ⟨-, Hpv, Hpcap⟩
        · iframe
        rw [show subslice (sint.nat (W64 0)) (sint.nat (W64 0)) pendL = [] by simp [subslice]]
        (try wp_auto)
        ihave Hpin0 : walEntsIn P ([] : List Loc) ([] : List EntryM) $$ []
        · simp only [walEntsIn]; iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2; iempintro
        iclear Hpin
        irename Hpin0 => Hpin
        -- the state after the flush
        rw [hjl, ← hlenP, List.take_length] at hF
        obtain ⟨-, hf1, hxf0, hFe, hFd, hk1, hk2, hk3, hk4, hk5⟩ := hF
        obtain ⟨ix1, hix1⟩ : ∃ ix1 : w64 × w64, ix1 = (ij, ix.2) := ⟨_, rfl⟩
        have hxf1 : (accA ++ accP).foldl (raIdx U s) (W64 0, W64 0) = ix1 := by rw [hix1]; exact hxf0
        have hmdn1 : st1.md = none → mdv = slice.nil := by rw [hk1]; exact hmdn
        have hmdd1 : ∀ dd, st1.md = some dd → dd = d0.metadata := by rw [hk1]; exact hmdd
        rw [← hk1, ← hk2, ← hk3, ← hk4, ← hk5, ← hFe, show ij = ix1.1 by rw [hix1], ← hFd,
          show ix.2 = ix1.2 by rw [hix1]]
        wp_apply wp_GetType $$ Hr as Hr
        wp_if_destruct
        · -- StateType
          have hT : r.typ = stateType := Hif
          have hcnt := segmentCount_other (accA ++ accP) r (by rw [hT]; decide)
          have hnc : ¬ (r.typ = crcType ∧ crcRecBad c' r) := by
            rw [hT]; simp [stateType, crcType]
          obtain ⟨h, hh⟩ := (hdec0 hnc).1.2.1 hT
          unfold ownRec
          icases Hr with ⟨%v, Hl, Ht, Hc, Hd⟩
          wp_auto
          wp_apply hHs.unmarshal v.Data' _ r.data h hh $$ [Hd] as %p ⟨Hd, Hhs'⟩
          · iexact Hd
          obtain ⟨st2, hst2⟩ : ∃ st2, st2 = raSt s st1 h := ⟨_, rfl⟩
          have hst : raStep U s st1 (r.typ, r.data) = .ok st2 := by
            rw [hst2]; simp [raStep, hT, hh, stateType, entryType]
          obtain ⟨hkmd, hkhs, hkents, hkmatched, hkdisc, hkad, hkao, hkssd⟩ := raSt_keep s st1 h
          rw [← hst2] at hkmd hkhs hkents hkmatched hkdisc hkad hkao hkssd
          (try wp_auto)
          -- `if undecided && state.GetCommit() >= w.start.GetIndex() { undecided, alt = false, nil }`
          wp_bind (If (If _ _ _) _ _)
          iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (altv' : GoSlice) (altL' : List Loc),
              undecided_ptr ↦ st2.und ∗ alt_ptr ↦ altv' ∗ altv' ↦* altL' ∗ ownSliceCap Loc altv' (DFrac.own 1) ∗
              walEntsIn P altL' st2.alt ∗ HsO p h ∗ state_ptr ↦ p ∗ w_ptr ↦ w ∗
              structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"start" w ↦ sp)))
            $$ [undecided alt Haltv Hacap Hain Hhs' state w Hstart]
          · cases hu : st1.und
            · have h1 : st2 = { st1 with hs := h } := by rw [hst2]; simp [raSt, hu]
              rw [h1]
              (try wp_auto)
              isplitr
              · ipureintro; simp
              iexists altv, altL
              try simp only [hu]
              iframe
            · (try wp_auto)
              wp_apply hHs.getCommit p h $$ Hhs' as Hhs'
              wp_apply wp_SnapIndex sp s $$ Hsp
              (try wp_auto)
              wp_if_destruct
              · have hcm : uint.nat s.1 ≤ uint.nat h.Commit' := by have := Hif; word
                have h1 : st2 = { st1 with hs := h, und := false, alt := [] } := by rw [hst2]; simp [raSt, hu, hcm]
                rw [h1]
                (try wp_auto)
                ihave Ha0 := ownSlice_nil (V := Loc) (GF := GF) (DFrac.own 1)
                ihave Hac0 := ownSliceCap_nil (V := Loc) (GF := GF)
                isplitr
                · ipureintro; simp
                iexists slice.nil, []
                try simp only
                iframe
                isplitl [Ha0]
                · iexact Ha0
                isplitl [Hac0]
                · iexact Hac0
                simp only [walEntsIn]; iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2; iempintro
              · have hcm : ¬ uint.nat s.1 ≤ uint.nat h.Commit' := by have := Hif; word
                have h1 : st2 = { st1 with hs := h } := by rw [hst2]; simp [raSt, hu, hcm]
                rw [h1]
                (try wp_auto)
                isplitr
                · ipureintro; simp
                iexists altv, altL
                try simp only [hu]
                iframe
          iintro %v ⟨%hv, %altv', %altL', undecided, alt, Haltv, Hacap, Hain, Hhs', state, w, Hstart⟩
          subst hv
          (try wp_auto)
          wp_apply (wp_LastOffset dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
          (try wp_auto)
          wp_apply (wp_LastCRC dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
          (try wp_auto)
          wp_for_post
          wp_apply (wp_Decode walCodec dec «$r0_ptr» IoE eof ueof (fsD.drop k) off' c' rfl)
            $$ [Hdec Hl] as %e' Hpost
          · iframe Hdec Hdenv; unfold ownRecAny; iexists v; iexact Hl
          iframe
          have hi1 : r.typ ≠ entryType := by rw [hT]; simp [stateType, entryType]
          have hi2 : r.typ ≠ snapshotType := by rw [hT]; simp [stateType, snapshotType]
          have hi3 : r.typ ≠ crcType := by rw [hT]; simp [stateType, crcType]
          have hL' := rdLoopP_rec hL hgd hTn hnc hf1 hxf1 hst pOff pC
          rw [raIdx_other hi1 hi2, rdCrc_other hi3] at hL'
          iexists (accA ++ accP) ++ [r], [], [], fsD.drop k, kD + k, off', c', st2, ix1, e', mdv, p, entsv, esL, _, [],
            pOff, pC, altv', altL'
          rw [List.append_nil, hcnt, hkmd, hkhs, hkents, hkmatched, hkdisc, hkad, hkao, hkssd]
          iframe Hpv
          iframe
          ipureintro
          exact ⟨hL', by rw [hkD, List.drop_drop], hmdn1, hmdd1⟩
        wp_if_destruct
        · -- SnapDropType
          have hT : r.typ = snapDropType := Hif
          have hcnt := segmentCount_other (accA ++ accP) r (by rw [hT]; decide)
          have hnc : ¬ (r.typ = crcType ∧ crcRecBad c' r) := by
            rw [hT]; simp [snapDropType, crcType]
          obtain ⟨h, hh⟩ := (hdec0 hnc).1.2.2.2 hT
          have hi1 : r.typ ≠ entryType := by rw [hT]; simp [snapDropType, entryType]
          have hi2 : r.typ ≠ snapshotType := by rw [hT]; simp [snapDropType, snapshotType]
          have hi3 : r.typ ≠ crcType := by rw [hT]; simp [snapDropType, crcType]
          have hrs : ∀ st', raDrop s st1 h = .ok st' → raStep U s st1 (r.typ, r.data) = .ok st' := by
            intro st' h1
            rw [← h1]
            simp [raStep, hT, hh, snapDropType, entryType, stateType, metadataType, crcType, snapshotType]
          unfold ownRec
          icases Hr with ⟨%v, Hl, Ht, Hc, Hd⟩
          wp_auto
          wp_apply hHs.unmarshalDrop v.Data' _ r.data h hh $$ [Hd] as %pd ⟨Hd, Hdrop⟩
          · iexact Hd
          (try wp_auto)
          -- `if undecided && w.start.GetIndex() > drop.GetCommit() { ents, discarded, err = dropStart(...) ... }`
          cases hu : st1.und
          · have hst : raStep U s st1 (r.typ, r.data) = .ok { st1 with ssd := W64 0 } :=
              hrs _ (by simp [raDrop, hu])
            (try wp_auto)
            wp_apply (wp_LastOffset dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
            (try wp_auto)
            wp_apply (wp_LastCRC dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
            (try wp_auto)
            wp_for_post
            wp_apply (wp_Decode walCodec dec «$r0_ptr» IoE eof ueof (fsD.drop k) off' c' rfl)
              $$ [Hdec Hl] as %e' Hpost
            · iframe Hdec Hdenv; unfold ownRecAny; iexists v; iexact Hl
            iframe
            have hL' := rdLoopP_rec hL hgd hTn hnc hf1 hxf1 hst pOff pC
            rw [raIdx_other hi1 hi2, rdCrc_other hi3] at hL'
            try simp only [hu] at hL'
            iexists (accA ++ accP) ++ [r], [], [], fsD.drop k, kD + k, off', c', { st1 with ssd := W64 0 }, ix1, e', mdv, stp, entsv, esL, _, [],
              pOff, pC, altv, altL
            rw [List.append_nil, hcnt]
            try simp only [hu]
            iframe Hpv
            iframe
            ipureintro
            exact ⟨hL', by rw [hkD, List.drop_drop], hmdn1, hmdd1⟩
          · (try wp_auto)
            wp_apply wp_SnapIndex sp s $$ Hsp
            wp_apply hHs.getCommit pd h $$ Hdrop as Hdrop
            (try wp_auto)
            wp_if_destruct
            · have hlt : uint.nat h.Commit' < uint.nat s.1 := by have := Hif; word
              (try wp_auto)
              wp_apply wp_dropStart altv st1.altDisc st1.altOk sp s $$ [Hsp] as %sl' %d' %err2 ⟨%hds, #Hdst⟩
              · iframe; iexact Hsp
              cases hao : st1.altOk
              · rw [hao] at hds
                simp only [Bool.false_eq_true, ↓reduceIte] at hds
                obtain ⟨ei2, rfl⟩ : ∃ ei2, err2 = GoInterface.ok ei2 := by
                  cases err2 with
                  | ok i => exact ⟨i, rfl⟩
                  | nil => exact absurd rfl hds
                (try wp_auto)
                (try simp only [hds, decide_false, decide_true, Bool.not_false, Bool.not_true, ↓reduceIte])
                (try wp_auto)
                wp_apply hHs.reset stp st1.hs $$ Hhs as Hhs
                (try wp_auto)
                wp_for_post
                ihave Hst := streams_loop fs fsD kD k hkD $$ [Hleft Hdec]
                · iframe Hleft; iapply ownDecoder_streams $$ Hdec
                obtain ⟨rfl, rfl⟩ := hjd
                obtain ⟨hlastN, hXt⟩ := hglastN trivial
                ihave Hph := walPerm_ofW hWR dir _ $$ Hph
                -- the look's claim and probe path back (P6b fix A)
                iapply wp_notCrashed_acc _ _ rfl
                iintro Hnc
                imod walInv_returnClaimPath walCodec Mr R jr rt dir nm nmw qProbe qn qpp _ _ hin
                  $$ Hinv Hnc Hnf Hnw HprobePath with ⟨Hnc, Hnf⟩
                imodintro
                iframe Hnc
                ihave #HmuE := Iris.BI.exists_intro (Ψ := fun γ => sync.isMutex γ _ _) _ $$ Hmu
                iapply readAll_failPend Mr R jr rt w dir s Q dc _ _ rfl lg locks _ fls fp _ _ hj gs fs df dfd _ qpp γt _ d0 lay glr
                  hglr hfl hll hfll hfk (hlastN glr hglr) hXt hgsz ⟨htm, hzf1, hdur1⟩ (by rw [tailStream_eq]; exact hwr)
                  $$ Hinv Hgh HQ Hlg Hzap Hdir Hlocks Hls Hfp Hpipe Hns HmuE Henv Hdff Hdf Hdfs Hph Hn Hout Hnf Hk Hlks He Hst
                  Htf Htk Htv
                iintro %dq HQ Hrf
                wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hlocked]
                · ipureintro; trivial
                iapply HΦ
                iframe Hp Hperm
                iexists dq
                iframe HQ
                ileft
                isplitr
                · ipureintro; first | exact hds | simpa using hds
                isplitl [Hrf]
                · iexact Hrf
                icases Hdst with (%h0 | #Ht)
                · exact absurd h0 (by simp)
                · iexact Ht
              · rw [hao] at hds
                simp only [Bool.false_eq_true, ↓reduceIte] at hds
                obtain ⟨hsl, hdd, rfl⟩ := hds
                subst sl' d'
                have hst : raStep U s st1 (r.typ, r.data) =
                    .ok { st1 with ssd := W64 0, ents := st1.alt, disc := st1.altDisc, und := false, alt := [], matched := false } :=
                  hrs _ (by simp [raDrop, hu, hao, hlt])
                (try wp_auto)
                ihave Ha0 := ownSlice_nil (V := Loc) (GF := GF) (DFrac.own 1)
                ihave Hac0 := ownSliceCap_nil (V := Loc) (GF := GF)
                ihave Hain0 : walEntsIn P ([] : List Loc) ([] : List EntryM) $$ []
                · simp only [walEntsIn]; iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2; iempintro
                iclear Hein Hents Hecap
                irename Haltv => Hents
                irename Hacap => Hecap
                irename Hain => Hein
                irename Ha0 => Haltv
                irename Hac0 => Hacap
                irename Hain0 => Hain
                wp_apply (wp_LastOffset dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
                (try wp_auto)
                wp_apply (wp_LastCRC dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
                (try wp_auto)
                wp_for_post
                wp_apply (wp_Decode walCodec dec «$r0_ptr» IoE eof ueof (fsD.drop k) off' c' rfl)
                  $$ [Hdec Hl] as %e' Hpost
                · iframe Hdec Hdenv; unfold ownRecAny; iexists v; iexact Hl
                iframe
                have hL' := rdLoopP_rec hL hgd hTn hnc hf1 hxf1 hst pOff pC
                rw [raIdx_other hi1 hi2, rdCrc_other hi3] at hL'
                try simp only [hu, hao] at hL'
                iexists (accA ++ accP) ++ [r], [], [], fsD.drop k, kD + k, off', c', { st1 with ssd := W64 0, ents := st1.alt, disc := st1.altDisc, und := false, alt := [], matched := false }, ix1, e', mdv, stp, altv, altL, _, [],
                  pOff, pC, slice.nil, []
                rw [List.append_nil, hcnt]
                try simp only [hu, hao]
                iframe Hpv
                iframe
                isplitr
                · iexact Haltv
                isplitr
                · iexact Hacap
                ipureintro
                exact ⟨hL', by rw [hkD, List.drop_drop], hmdn1, hmdd1⟩
            · have hlt : ¬ uint.nat h.Commit' < uint.nat s.1 := by have := Hif; word
              have hst : raStep U s st1 (r.typ, r.data) = .ok { st1 with ssd := W64 0 } :=
                hrs _ (by simp [raDrop, hu, hlt])
              (try wp_auto)
              wp_apply (wp_LastOffset dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
              (try wp_auto)
              wp_apply (wp_LastCRC dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
              (try wp_auto)
              wp_for_post
              wp_apply (wp_Decode walCodec dec «$r0_ptr» IoE eof ueof (fsD.drop k) off' c' rfl)
                $$ [Hdec Hl] as %e' Hpost
              · iframe Hdec Hdenv; unfold ownRecAny; iexists v; iexact Hl
              iframe
              have hL' := rdLoopP_rec hL hgd hTn hnc hf1 hxf1 hst pOff pC
              rw [raIdx_other hi1 hi2, rdCrc_other hi3] at hL'
              try simp only [hu] at hL'
              iexists (accA ++ accP) ++ [r], [], [], fsD.drop k, kD + k, off', c', { st1 with ssd := W64 0 }, ix1, e', mdv, stp, entsv, esL, _, [],
                pOff, pC, altv, altL
              rw [List.append_nil, hcnt]
              try simp only [hu]
              iframe Hpv
              iframe
              ipureintro
              exact ⟨hL', by rw [hkD, List.drop_drop], hmdn1, hmdd1⟩
        wp_if_destruct
        · -- MetadataType
          have hT : r.typ = metadataType := Hif
          have hcnt := segmentCount_other (accA ++ accP) r (by rw [hT]; decide)
          have hnc : ¬ (r.typ = crcType ∧ crcRecBad c' r) := by
            rw [hT]; simp [metadataType, crcType]
          have hmd : r.data = d0.metadata := (hdec0 hnc).2 (by rw [hT]; simp [metadataType]) hT
          have hi1 : r.typ ≠ entryType := by rw [hT]; simp [metadataType, entryType]
          have hi2 : r.typ ≠ snapshotType := by rw [hT]; simp [metadataType, snapshotType]
          have hi3 : r.typ ≠ crcType := by rw [hT]; simp [metadataType, crcType]
          have hst := raStep_md (U := U) (s := s) (st := st1) hT (fun dd h => by rw [hmdd1 dd h, hmd])
          have hL' := rdLoopP_rec hL hgd hTn hnc hf1 hxf1 hst pOff pC
          rw [raIdx_other hi1 hi2, rdCrc_other hi3] at hL'
          unfold ownRec
          icases Hr with ⟨%v, Hl, Ht, Hc, Hd⟩
          ihave #Hdeps := isPkgInit_unfold_deps pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ Hpkg
          wp_if_destruct
          · -- `metadata == nil`
            wp_apply (wp_LastOffset dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
            (try wp_auto)
            wp_apply (wp_LastCRC dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
            (try wp_auto)
            wp_for_post
            wp_apply (wp_Decode walCodec dec «$r0_ptr» IoE eof ueof (fsD.drop k) off' c' rfl)
              $$ [Hdec Hl] as %e' Hpost
            · iframe Hdec Hdenv; unfold ownRecAny; iexists v; iexact Hl
            iframe
            iexists (accA ++ accP) ++ [r], [], [], fsD.drop k, kD + k, off', c', { st1 with md := some r.data }, ix1, e', v.Data', stp,
              entsv, esL, _, [], pOff, pC
            simp only [Option.getD_some]
            rw [List.append_nil, hcnt]
            iframe
            ipureintro
            exact ⟨hL', by rw [hkD, List.drop_drop], fun h => by simp at h,
              fun dd h => by simp only [Option.some.injEq] at h; rw [← h, hmd]⟩
          · -- `metadata != nil`: the same metadata
            obtain ⟨dd, hdd⟩ : ∃ dd, st1.md = some dd := by
              rcases h : st1.md with _ | dd
              · exact absurd (hmdn1 h) (by assumption)
              · exact ⟨dd, rfl⟩
            rw [hdd, Option.getD_some]
            wp_apply bytes.Equal.wp_proof $$ [Hmdv Hd] as ⟨Hmdv, Hd⟩
            · iframe
            simp only [hmdd1 dd hdd, ← hmd, _root_.decide_true]
            wp_auto
            wp_apply (wp_LastOffset dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
            (try wp_auto)
            wp_apply (wp_LastCRC dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
            (try wp_auto)
            wp_for_post
            wp_apply (wp_Decode walCodec dec «$r0_ptr» IoE eof ueof (fsD.drop k) off' c' rfl)
              $$ [Hdec Hl] as %e' Hpost
            · iframe Hdec Hdenv; unfold ownRecAny; iexists v; iexact Hl
            iframe
            iexists (accA ++ accP) ++ [r], [], [], fsD.drop k, kD + k, off', c', { st1 with md := some r.data }, ix1, e', v.Data', stp,
              entsv, esL, _, [], pOff, pC
            simp only [Option.getD_some]
            rw [List.append_nil, hcnt]
            iframe
            ipureintro
            exact ⟨hL', by rw [hkD, List.drop_drop], fun h => by simp at h,
              fun dd h => by simp only [Option.some.injEq] at h; rw [← h, hmd]⟩
        wp_if_destruct
        · -- CrcType
          have hT : r.typ = crcType := Hif
          have hcnt := segmentCount_crc (accA ++ accP) r hT
          have hi1 : r.typ ≠ entryType := by rw [hT]; simp [crcType, entryType]
          have hi2 : r.typ ≠ snapshotType := by rw [hT]; simp [crcType, snapshotType]
          have hst : raStep U s st1 (r.typ, r.data) = .ok st1 := by
            simp [raStep, hT, crcType, entryType, stateType, metadataType]
          have hL' : ¬ (r.typ = crcType ∧ crcRecBad c' r) →
              RdLoopP walCodec U s (fs.map (·.bs)) ((accA ++ accP) ++ [r]) [] []
                ((fsD.drop k).map (·.bs)) off' r.crc st1 ix1 pOff pC := by
            intro hnc
            have := rdLoopP_rec hL hgd hTn hnc hf1 hxf1 hst pOff pC
            rwa [raIdx_other hi1 hi2, show rdCrc c' r = r.crc by simp [rdCrc, hT]] at this
          have hbs := decFiles_bs hfl (fun k F g h1 h2 => (hfk k F g h1 h2).1)
          have hLfiles := hL.recs
          rw [rdRest_start, hbs, ← hgs] at hLfiles
          have hkk : kk < lay.segs.length := by
            apply Nat.lt_of_not_ge
            intro he
            exact hgne (by rw [← hgs, List.drop_eq_nil_of_le he])
          have hb := readAll_crc_boundary walCodec_ok hU hab hex hwr kk hkk hLfiles hxf1 hgd hT (rdLoopP_typ_ne hL)
          dsimp only at hb
          change segmentCount (accA ++ accP) = _ ∨ _ at hb
          rw [hgs] at hb
          let n := segmentCount (accA ++ accP)
          have hn : n ≤ lfs.length := by
            rcases hb with he | ⟨g, _, _, hg, _⟩
            · exact hll ▸ Nat.le_of_eq he
            · exact hll ▸ Nat.le_of_lt (List.getElem?_eq_some_iff.1 hg).1
          have hseg : min (segmentCount (accA ++ accP)) lfs.length = n := Nat.min_eq_left hn
          (try wp_auto)
          wp_bind (If _ _ _)
          iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
            segment_ptr ↦ W64 (min (n + 1) lfs.length : Nat) ∗ w_ptr ↦ w ∗
            structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"locks" w ↦ locks ∗
            locks ↦* lfs ∗ structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"snapi" w ↦ ix1.2))) $$
            [segment w Hlocks Hls Hsnapi]
          · rcases hb with he | ⟨g, sq, nameIdx, hg, hname, hi, hb⟩
            · have hnl : n = lfs.length := he.trans hll.symm
              have hz : ¬ sint.Z (W64 (min (segmentCount (accA ++ accP)) lfs.length : Nat)) < sint.Z locks.len := by
                rw [hseg, hnl]; word
              simp only [decide_eq_false hz, Bool.false_eq_true, ↓reduceIte]
              wp_auto
              have hs : min (n + 1) lfs.length = n := by omega
              rw [hs, ← hseg]
              iframe; ipureintro; rfl
            · have hg' : gs[n]? = some g := hg
              have hn' : n < lfs.length := hll ▸ (List.getElem?_eq_some_iff.1 hg').1
              have hz : sint.Z (W64 (min (segmentCount (accA ++ accP)) lfs.length : Nat)) < sint.Z locks.len := by
                rw [hseg]; word
              rw [hseg] at *
              simp only [hz, _root_.decide_true, ↓reduceIte]
              (try wp_auto)
              obtain ⟨lf, hlf⟩ : ∃ lf, lfs[n]? = some lf := ⟨_, List.getElem?_eq_getElem hn'⟩
              have hj : sint.nat (W64 (n : Int)) = n := by word
              have hidx : 0 ≤ sint.Z (W64 (n : Int)) ∧ sint.Z (W64 (n : Int)) < sint.Z locks.len := by constructor <;> word
              rw [if_pos hidx]
              wp_apply wp_load_slice_index locks (sint.Z (W64 (n : Int))) lfs (DFrac.own 1) lf (by word) $$ [Hls] as Hls
              · iframe; ipureintro; simpa only [hj] using hlf
              (try wp_auto)
              ihave #Hlock := (BigSepL.bigSepL_lookup (PROP := IProp GF) hlf) $$ Hlks
              iunfold fileutil.lockedFile at Hlock
              ihave %hlfn := typedPointsto_not_null lf _ _ $$ Hlock
              simp only [decide_eq_false hlfn, Bool.not_false, ↓reduceIte]
              (try wp_auto)
              have hs : min (n + 1) lfs.length = n + 1 := Nat.min_eq_left hn'
              rw [hs, show W64 ((n + 1 : Nat) : Int) = W64 (n : Int) + W64 1 by word]
              by_cases hzero : ix1.2 = W64 0
              · simp only [hzero, _root_.decide_true, Bool.not_true, ↓reduceIte]
                wp_auto
                iframe; ipureintro; rfl
              · simp only [decide_eq_false hzero, Bool.not_false, ↓reduceIte]
                (try wp_auto)
                obtain ⟨f, hf⟩ : ∃ f, fls[n]? = some f :=
                  ⟨_, List.getElem?_eq_getElem (by rw [hfll, ← hll]; exact hn')⟩
                iunfold readAllLockNames at HlockNames
                ihave #Hfn := HlockNames $$ %n %g %f %(⟨hg', hf⟩)
                simp only [List.getD, hf, Option.getD_some] at *
                iStructNamed Hlock
                (try wp_auto)
                wp_apply os.File.Name.wp_proofNamed f (child dir g.name) $$ Hfn
                (try wp_auto)
                wp_apply wp_Base as %bn %hbn
                (try wp_auto)
                rw [hname, baseModel_child_walFileName] at hbn
                subst bn
                wp_apply wp_parse as %sq' %ix' %perr %hpe
                obtain ⟨hs1, hsc1⟩ := scanWalName_walFileName sq nameIdx
                (try wp_auto)
                obtain ⟨rfl, rfl, rfl⟩ := hpe.1 _ _ hs1 hsc1
                have hlt := hb.resolve_left hzero
                have hx : ¬ uint.Z (W64 (nameIdx : Int)) ≤ uint.Z ix1.2 := by word
                simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte]
                wp_auto
                simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte]
                wp_auto
                iframe; ipureintro; rfl
          iintro %v ⟨%hv, segment, w, Hlocks, Hls, Hsnapi⟩
          subst v
          (try wp_auto)
          wp_apply wp_LastCRC dec IoE eof (fsD.drop k) off' c' true $$ Hdec as Hdec
          wp_if_destruct
          · -- the chain's CRC is zero: not checked
            have hnc : ¬ (r.typ = crcType ∧ crcRecBad (W32 0) r) := fun h => h.2.1 rfl
            wp_apply wp_GetCrc $$ Hr as Hr
            wp_apply wp_UpdateCRC dec IoE eof (fsD.drop k) off' _ r.crc true $$ [Hdec] as Hdec
            · iframe Hdec Hcrc
            wp_apply (wp_LastOffset dec IoE eof _ off' r.crc _) $$ [$Hdec] as Hdec
            (try wp_auto)
            wp_apply (wp_LastCRC dec IoE eof _ off' r.crc _) $$ [$Hdec] as Hdec
            (try wp_auto)
            wp_for_post
            wp_apply (wp_Decode walCodec dec «$r0_ptr» IoE eof ueof (fsD.drop k) off' r.crc rfl)
              $$ [Hdec Hr] as %e' Hpost
            · iframe Hdec Hdenv; iapply ownRec_any $$ Hr
            iframe
            iexists (accA ++ accP) ++ [r], [], [], fsD.drop k, kD + k, off', r.crc, st1, ix1, e', mdv, stp, entsv, esL, _, [], pOff, pC
            rw [List.append_nil, hcnt]
            iframe
            ipureintro
            exact ⟨hL' hnc, by rw [hkD, List.drop_drop], hmdn1, hmdd1⟩
          · -- checked
            ihave #Hde := Hdenv
            iunfold decEnv at Hde
            icases Hde with ⟨-, -, #Hfmt, -, -, #Heof, -, -, -, ⟨%ecm, #Hcm, #Hcmok, #Hcmnot, -, #Hcmt, -⟩, -⟩
            ihave %heofT := decEnv_eof_target _ _ _ $$ Hdenv
            wp_apply wp_Validate «$r0_ptr» r c' ecm eof heofT $$ [Hr] as %verr ⟨Hr, Hv⟩
            · iframe Hr; iframe #
            icases Hv with (⟨%hv1, %hv2⟩ | ⟨%hne, %ei, %hei, -, -⟩)
            · subst hv1
              have hnc : ¬ (r.typ = crcType ∧ crcRecBad c' r) := fun h => h.2.2 hv2
              wp_auto
              wp_apply wp_GetCrc $$ Hr as Hr
              wp_apply wp_UpdateCRC dec IoE eof (fsD.drop k) off' _ r.crc true $$ [Hdec] as Hdec
              · iframe Hdec Hcrc
              wp_apply (wp_LastOffset dec IoE eof _ off' r.crc _) $$ [$Hdec] as Hdec
              (try wp_auto)
              wp_apply (wp_LastCRC dec IoE eof _ off' r.crc _) $$ [$Hdec] as Hdec
              (try wp_auto)
              wp_for_post
              wp_apply (wp_Decode walCodec dec «$r0_ptr» IoE eof ueof (fsD.drop k) off' r.crc rfl)
                $$ [Hdec Hr] as %e' Hpost
              · iframe Hdec Hdenv; iapply ownRec_any $$ Hr
              iframe
              iexists (accA ++ accP) ++ [r], [], [], fsD.drop k, kD + k, off', r.crc, st1, ix1, e', mdv, stp, entsv, esL, _, [], pOff, pC
              rw [List.append_nil, hcnt]
              iframe
              ipureintro
              exact ⟨hL' hnc, by rw [hkD, List.drop_drop], hmdn1, hmdd1⟩
            · subst hei
              wp_auto
              wp_apply hHs.reset stp st1.hs $$ Hhs as Hhs
              ihave #Hwi : (wal.walInit : IProp GF) $$ []
              · iapply isPkgInit_access $$ Hpkg
              ihave #HeX := wal.walInit_ErrCRCMismatch $$ Hwi
              ihave #Herrs_HeX : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
              · iPkgInit
              ihave #HeXv := HeX
              ihave #HeX_ok := wal.errVar_ok _ $$ Herrs_HeX HeX
              icases HeX_ok with ⟨%eX, #HeX, -, #Hterm, -⟩
              ihave #Hrd := wal.errVar_readable _ (GoInterface.ok eX) $$ [HeXv HeX]
              · iframe HeXv HeX
              wp_auto
              wp_for_post
              ihave Hst := streams_loop fs fsD kD k hkD $$ [Hleft Hdec]
              · iframe Hleft; iapply ownDecoder_streams $$ Hdec
              obtain ⟨rfl, rfl⟩ := hjd
              obtain ⟨hlastN, hXt⟩ := hglastN trivial
              ihave Hph := walPerm_ofW hWR dir _ $$ Hph
              -- the look's claim and probe path back (P6b fix A)
              iapply wp_notCrashed_acc _ _ rfl
              iintro Hnc
              imod walInv_returnClaimPath walCodec Mr R jr rt dir nm nmw qProbe qn qpp _ _ hin
                $$ Hinv Hnc Hnf Hnw HprobePath with ⟨Hnc, Hnf⟩
              imodintro
              iframe Hnc
              ihave #HmuE := Iris.BI.exists_intro (Ψ := fun γ => sync.isMutex γ _ _) _ $$ Hmu
              iapply readAll_failPend Mr R jr rt w dir s Q dc _ _ rfl lg locks _ fls fp _ _ hj gs fs df dfd _ qpp γt _ d0 lay glr
                hglr hfl hll hfll hfk (hlastN glr hglr) hXt hgsz ⟨htm, hzf1, hdur1⟩ (by rw [tailStream_eq]; exact hwr)
                $$ Hinv Hgh HQ Hlg Hzap Hdir Hlocks Hls Hfp Hpipe Hns HmuE Henv Hdff Hdf Hdfs Hph Hn Hout Hnf Hk Hlks He Hst
                Htf Htk Htv
              iintro %dq HQ Hrf
              wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hlocked]
              · ipureintro; trivial
              iapply HΦ
              iframe Hp Hperm
              iexists dq
              iframe HQ
              ileft
              isplitr
              · ipureintro; simp
              isplitl [Hrf]
              · iexact Hrf
              iframe Hterm; iexact Hrd
        wp_if_destruct
        · -- SnapshotType
          have hT : r.typ = snapshotType := Hif
          have hcnt := segmentCount_other (accA ++ accP) r (by rw [hT]; decide)
          have hnc : ¬ (r.typ = crcType ∧ crcRecBad c' r) := by
            rw [hT]; simp [snapshotType, crcType]
          obtain ⟨p, hp⟩ := (hdec0 hnc).1.2.2.1 hT
          unfold ownRec
          icases Hr with ⟨%v, Hl, Ht, Hc, Hd⟩
          wp_auto
          wp_apply wp_UnmarshalSnap hUs snap_ptr v.Data' _ r.data p hp $$ [snap Hd] as ⟨Hd, #Hsn⟩
          · iframe
          wp_apply wp_SnapIndex snap_ptr p $$ Hsn
          wp_join iprop(w_ptr ↦ w ∗ structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"snapi" w ↦
              (if uint.nat ix1.2 < uint.nat p.1 then p.1 else ix1.2)) with [w Hsnapi] as ⟨w, Hsnapi⟩
          · wp_apply wp_SnapIndex snap_ptr p $$ Hsn
            (try wp_auto)
            have hc : uint.nat ix1.2 < uint.nat p.1 := by word
            simp only [hc, ↓reduceIte]
            wp_join_done
          · have hc : ¬ uint.nat ix1.2 < uint.nat p.1 := by word
            simp only [hc, ↓reduceIte]
            iframe
          -- `if snapSinceDrop < snap.GetIndex() { snapSinceDrop = snap.GetIndex() }`
          wp_apply wp_SnapIndex snap_ptr p $$ Hsn
          wp_join iprop(snapSinceDrop_ptr ↦ (if uint.nat st1.ssd < uint.nat p.1 then p.1 else st1.ssd))
            with [snapSinceDrop] as snapSinceDrop
          · wp_apply wp_SnapIndex snap_ptr p $$ Hsn
            (try wp_auto)
            have hc : uint.nat st1.ssd < uint.nat p.1 := by word
            simp only [hc, ↓reduceIte]
            wp_join_done
          · have hc : ¬ uint.nat st1.ssd < uint.nat p.1 := by word
            simp only [hc, ↓reduceIte]
            iframe
          have hi1 : r.typ ≠ entryType := by rw [hT]; simp [snapshotType, entryType]
          have hi3 : r.typ ≠ crcType := by rw [hT]; simp [snapshotType, crcType]
          wp_apply wp_SnapIndex snap_ptr p $$ Hsn
          wp_apply wp_SnapIndex sp s $$ Hsp
          wp_if_destruct
          · -- the start's snapshot
            have hps : p.1 = s.1 := Hif
            wp_apply wp_SnapTerm snap_ptr p $$ Hsn
            wp_apply wp_SnapTerm sp s $$ Hsp
            wp_if_destruct
            · -- matched
              have hpt : p.2 = s.2 := Hif
              (try wp_auto)
              wp_join iprop(∃ (ev : GoSlice) (eL : List Loc) (av : GoSlice) (aL : List Loc), ents_ptr ↦ ev ∗
                  ev ↦* eL ∗ ownSliceCap Loc ev (DFrac.own 1) ∗ walEntsIn P eL (raSnapM st1 p.1).ents ∗
                  HsO stp st1.hs ∗ state_ptr ↦ stp ∗ discarded_ptr ↦ (raSnapM st1 p.1).disc ∗
                  undecided_ptr ↦ (raSnapM st1 p.1).und ∗ alt_ptr ↦ av ∗ av ↦* aL ∗
                  ownSliceCap Loc av (DFrac.own 1) ∗ walEntsIn P aL (raSnapM st1 p.1).alt ∗
                  altDiscarded_ptr ↦ (raSnapM st1 p.1).altDisc ∗ altOK_ptr ↦ (raSnapM st1 p.1).altOk)
                at next with [ents Hents Hecap Hein Hhs state Hdisc undecided alt Haltv Hacap Hain altDiscarded altOK]
                as ⟨%ev, %eL, %av, %aL, ents, Hents, Hecap, Hein, Hhs, state, Hdisc, undecided, alt, Haltv, Hacap, Hain,
                  altDiscarded, altOK⟩
              · (try wp_auto)
                wp_apply wp_SnapIndex snap_ptr p $$ Hsn
                wp_apply hHs.getCommit stp st1.hs $$ Hhs as Hhs
                ihave %hcS := ownSliceCap_wf (GF := GF) (V := Loc) entsv _ $$ Hecap
                wp_if_destruct
                · have hc : uint.nat st1.hs.Commit' < uint.nat p.1 := by word
                  cases hu : st1.und
                  · -- `!undecided`: `undecided = true; alt, altDiscarded, altOK = slices.Clone(ents), discarded, true`
                    (try wp_auto)
                    wp_apply (_root_.Perennial.slices.Clone.wp_proof (V := Loc) entsv (DFrac.own 1) esL) $$ [Hents]
                      as %av ⟨Hents, Hav, Hacap2, -⟩
                    · iexact Hents
                    (try wp_auto)
                    have hb : (0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 0) ∧
                        sint.Z (W64 0) ≤ sint.Z entsv.cap) := by
                      refine ⟨by decide, Int.le_refl _, ?_⟩
                      have : sint.Z (W64 0) = 0 := rfl
                      omega
                    simp only [hb]
                    icases ownSlice_slice_with_cap (W64 0) (W64 0) entsv esL ⟨by decide, Int.le_refl _, by
                        have : sint.Z (W64 0) = 0 := rfl
                        omega⟩ $$ [Hents Hecap] with ⟨-, Hents, Hecap⟩
                    · iframe
                    rw [show subslice (sint.nat (W64 0)) (sint.nat (W64 0)) esL = [] by simp [subslice]]
                    (try wp_auto)
                    wp_join_done
                    iexists _, [], av, esL
                    simp only [raSnapM, hc, hu, Bool.false_eq_true, ↓reduceIte]
                    iframe
                    simp only [walEntsIn]; iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2; iempintro
                  · (try wp_auto)
                    have hb : (0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 0) ∧
                        sint.Z (W64 0) ≤ sint.Z entsv.cap) := by
                      refine ⟨by decide, Int.le_refl _, ?_⟩
                      have : sint.Z (W64 0) = 0 := rfl
                      omega
                    simp only [hb]
                    icases ownSlice_slice_with_cap (W64 0) (W64 0) entsv esL ⟨by decide, Int.le_refl _, by
                        have : sint.Z (W64 0) = 0 := rfl
                        omega⟩ $$ [Hents Hecap] with ⟨-, Hents, Hecap⟩
                    · iframe
                    rw [show subslice (sint.nat (W64 0)) (sint.nat (W64 0)) esL = [] by simp [subslice]]
                    (try wp_auto)
                    wp_join_done
                    iexists _, [], altv, altL
                    simp only [raSnapM, hc, hu, Bool.false_eq_true, ↓reduceIte]
                    iframe
                    simp only [walEntsIn]; iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2; iempintro
                · have hc : ¬ uint.nat st1.hs.Commit' < uint.nat p.1 := by word
                  (try wp_auto)
                  wp_join_done
                  iexists entsv, esL, altv, altL
                  simp only [raSnapM, hc, ↓reduceIte]
                  iframe
              wp_apply wp_SnapIndex snap_ptr p $$ Hsn
              wp_join iprop(w_ptr ↦ w ∗ structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"enti" w ↦
                  (if uint.nat ix1.1 < uint.nat p.1 then p.1 else ix1.1)) with [w Henti] as ⟨w, Henti⟩
              · wp_apply wp_SnapIndex snap_ptr p $$ Hsn
                (try wp_auto)
                have hc : uint.nat ix1.1 < uint.nat p.1 := by word
                simp only [hc, ↓reduceIte]
                wp_join_done
              · have hc : ¬ uint.nat ix1.1 < uint.nat p.1 := by word
                simp only [hc, ↓reduceIte]
                iframe
              have hst : raStep U s st1 (r.typ, r.data) = .ok (raSnapM st1 p.1) := by
                rw [← raSnap_match s st1 p hps hpt]
                simp [raStep, hT, hp, snapshotType, entryType, stateType, metadataType, crcType]
              obtain ⟨hkmd, hkhs, hkm, hkssd⟩ := raSnapM_keep st1 p.1
              have hix : raIdx U s ix1 r = ((if uint.nat ix1.1 < uint.nat p.1 then p.1 else ix1.1),
                  if uint.nat ix1.2 < uint.nat p.1 then p.1 else ix1.2) := by
                simp [raIdx, hT, hp, hps, snapshotType, entryType]
              have hL' := rdLoopP_rec hL hgd hTn hnc hf1 hxf1 hst pOff pC
              rw [hix, rdCrc_other hi3] at hL'
              (try wp_auto)
              wp_apply (wp_LastOffset dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
              (try wp_auto)
              wp_apply (wp_LastCRC dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
              (try wp_auto)
              wp_for_post
              wp_apply (wp_Decode walCodec dec «$r0_ptr» IoE eof ueof (fsD.drop k) off' c' rfl)
                $$ [Hdec Hl] as %e' Hpost
              · iframe Hdec Hdenv; unfold ownRecAny; iexists v; iexact Hl
              iframe
              iexists (accA ++ accP) ++ [r], [], [], fsD.drop k, kD + k, off', c', raSnapM st1 p.1,
                ((if uint.nat ix1.1 < uint.nat p.1 then p.1 else ix1.1),
                  if uint.nat ix1.2 < uint.nat p.1 then p.1 else ix1.2), e', mdv, stp, ev, eL, _, [], pOff, pC, av, aL
              rw [List.append_nil, hcnt, hkmd, hkhs, hkm, hkssd]
              iframe Hpv
              iframe
              ipureintro
              exact ⟨hL', by rw [hkD, List.drop_drop], hmdn1, hmdd1⟩
            · -- `ErrSnapshotMismatch`
              (try wp_auto)
              wp_apply hHs.reset stp st1.hs $$ Hhs as Hhs
              ihave #Hwi : (wal.walInit : IProp GF) $$ []
              · iapply isPkgInit_access $$ Hpkg
              ihave #HeX := wal.walInit_ErrSnapshotMismatch $$ Hwi
              ihave #Herrs_HeX : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
              · iPkgInit
              ihave #HeXv := HeX
              ihave #HeX_ok := wal.errVar_ok _ $$ Herrs_HeX HeX
              icases HeX_ok with ⟨%eX, #HeX, -, #Hterm, -⟩
              ihave #Hrd := wal.errVar_readable _ (GoInterface.ok eX) $$ [HeXv HeX]
              · iframe HeXv HeX
              (try wp_auto)
              wp_for_post
              ihave Hst := streams_loop fs fsD kD k hkD $$ [Hleft Hdec]
              · iframe Hleft; iapply ownDecoder_streams $$ Hdec
              obtain ⟨rfl, rfl⟩ := hjd
              obtain ⟨hlastN, hXt⟩ := hglastN trivial
              ihave Hph := walPerm_ofW hWR dir _ $$ Hph
              -- the look's claim and probe path back (P6b fix A)
              iapply wp_notCrashed_acc _ _ rfl
              iintro Hnc
              imod walInv_returnClaimPath walCodec Mr R jr rt dir nm nmw qProbe qn qpp _ _ hin
                $$ Hinv Hnc Hnf Hnw HprobePath with ⟨Hnc, Hnf⟩
              imodintro
              iframe Hnc
              iapply readAll_failPend Mr R jr rt w dir s Q dc _ _ rfl lg locks _ fls fp _ _ hj gs fs df dfd _ qpp γt _ d0 lay glr
                hglr hfl hll hfll hfk (hlastN glr hglr) hXt hgsz ⟨htm, hzf1, hdur1⟩ (by rw [tailStream_eq]; exact hwr)
                $$ Hinv Hgh HQ Hlg Hzap Hdir Hlocks Hls Hfp Hpipe Hns HmuE Henv Hdff Hdf Hdfs Hph Hn Hout Hnf Hk Hlks He Hst
                Htf Htk Htv
              iintro %dq HQ Hrf
              wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hlocked]
              · ipureintro; trivial
              iapply HΦ
              iframe Hp Hperm
              iexists dq
              iframe HQ
              ileft
              isplitr
              · ipureintro; simp
              isplitl [Hrf]
              · iexact Hrf
              iframe Hterm; iexact Hrd
          · -- another snapshot: nothing but `w.snapi`
            have hps : p.1 ≠ s.1 := Hif
            have hst : raStep U s st1 (r.typ, r.data) =
                .ok { st1 with ssd := if uint.nat st1.ssd < uint.nat p.1 then p.1 else st1.ssd } := by
              simp [raStep, raSnap, hT, hp, hps, snapshotType, entryType, stateType, metadataType, crcType]
            have hix : raIdx U s ix1 r = (ix1.1, if uint.nat ix1.2 < uint.nat p.1 then p.1 else ix1.2) := by
              simp [raIdx, hT, hp, hps, snapshotType, entryType]
            have hL' := rdLoopP_rec hL hgd hTn hnc hf1 hxf1 hst pOff pC
            rw [hix, rdCrc_other hi3] at hL'
            (try wp_auto)
            wp_apply (wp_LastOffset dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
            (try wp_auto)
            wp_apply (wp_LastCRC dec IoE eof _ off' c' _) $$ [$Hdec] as Hdec
            (try wp_auto)
            wp_for_post
            wp_apply (wp_Decode walCodec dec «$r0_ptr» IoE eof ueof (fsD.drop k) off' c' rfl)
              $$ [Hdec Hl] as %e' Hpost
            · iframe Hdec Hdenv; unfold ownRecAny; iexists v; iexact Hl
            iframe
            iexists (accA ++ accP) ++ [r], [], [], fsD.drop k, kD + k, off', c',
              { st1 with ssd := if uint.nat st1.ssd < uint.nat p.1 then p.1 else st1.ssd },
              (ix1.1, if uint.nat ix1.2 < uint.nat p.1 then p.1 else ix1.2),
              e', mdv, stp, entsv, esL, _, [], pOff, pC, altv, altL
            rw [List.append_nil, hcnt]
            iframe Hpv
            iframe
            ipureintro
            exact ⟨hL', by rw [hkD, List.drop_drop], hmdn1, hmdd1⟩
        · -- the default arm: `unexpected block type`
          (try wp_auto)
          wp_apply hHs.reset stp st1.hs $$ Hhs as Hhs
          (try wp_auto)
          wp_apply wp_GetType $$ Hr as Hr
          (try wp_auto)
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %asl ⟨Hasl, -⟩
          wp_apply wp_ErrorfP _ _ [interface.mkOk go.int64 #r.typ] [] ?wf (by refine ⟨_, rfl, ?_⟩; decide) $$ [Hasl] as %e1 ⟨#Hrd1, #Htr⟩
          case wf => errargs_wf
          · iframe
            try simp only [BigSepL.bigSepL_nil]
            iempintro
          (try wp_auto)
          wp_for_post
          ihave Hst := streams_loop fs fsD kD k hkD $$ [Hleft Hdec]
          · iframe Hleft; iapply ownDecoder_streams $$ Hdec
          obtain ⟨rfl, rfl⟩ := hjd
          obtain ⟨hlastN, hXt⟩ := hglastN trivial
          ihave Hph := walPerm_ofW hWR dir _ $$ Hph
          -- the look's claim and probe path back (P6b fix A)
          iapply wp_notCrashed_acc _ _ rfl
          iintro Hnc
          imod walInv_returnClaimPath walCodec Mr R jr rt dir nm nmw qProbe qn qpp _ _ hin
            $$ Hinv Hnc Hnf Hnw HprobePath with ⟨Hnc, Hnf⟩
          imodintro
          iframe Hnc
          iapply readAll_failPend Mr R jr rt w dir s Q dc _ _ rfl lg locks _ fls fp _ _ hj gs fs df dfd _ qpp γt _ d0 lay glr
            hglr hfl hll hfll hfk (hlastN glr hglr) hXt hgsz ⟨htm, hzf1, hdur1⟩ (by rw [tailStream_eq]; exact hwr)
            $$ Hinv Hgh HQ Hlg Hzap Hdir Hlocks Hls Hfp Hpipe Hns HmuE Henv Hdff Hdf Hdfs Hph Hn Hout Hnf Hk Hlks He Hst
            Htf Htk Htv
          iintro %dq HQ Hrf
          wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hlocked]
          · ipureintro; trivial
          iapply HΦ
          iframe Hp Hperm
          iexists dq
          iframe HQ
          ileft
          isplitr
          · ipureintro; simp
          isplitl [Hrf]
          · iexact Hrf
          ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
          · iPkgInit
          isplitl
          · iapply errIsTerm_of_tree $$ Herrs Htr
          · iexact Hrd1
      · icases Hm with ⟨%hst, -, -⟩
        exact absurd hst.1 (stopErr_nil hnn.1 hnn.2 sx)
    · exact absurd hio hIoN
    · exact absurd hgf.2 (stopErr_nil hnn.1 hnn.2 sx)

end proof

end EtcdGrove
end Perennial
