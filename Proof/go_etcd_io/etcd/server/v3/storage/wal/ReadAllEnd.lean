/- Lean-first (no Rocq counterpart).

# Where `ReadAll`'s reader ends on the running WAL's files (pure; W3/W5 of `notes/wal-fsext-plan.md`)

`walReadFiles_running` (`ReadAllFiles.lean`) says which records the reader reads; what `ReadAll`
does after its loop (S/wal.go:623-669) needs where it ended: `LastOffset()`, the offset the tail is
`Seek`ed to and zeroed from, is the last segment's write position `lay.wr` (the end of its frames),
and `LastCRC()`, the CRC the encoder chains from, is the chain's CRC after every record of the WAL
(`tailCrc`), also when the reader started in a cut file at CRC 0 (the cut's CRC record re-seeds it:
`chainEnd_crcHead`). `walDecodeFiles_intact_last`: intact files then a last one decode to the
intact files' records, then the last file's decoding at the chain's CRC; `walDecodeFrom_framesEnd`:
a file holding the frames of `rs` and nothing the reader accepts after them ends at their end.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllFiles
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.DecReach

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc go_etcd_io.raft.v3

section endpos
variable [GooseExts]

/-- A chain starting with a CRC record does not depend on its starting value. -/
theorem chainEnd_crcHead (C : WalCodec) {c c' : w32} {r : WalRec} (rs : List WalRec)
    (ht : r.typ = crcType) : chainEnd C c (r :: rs) = chainEnd C c' (r :: rs) := by
  simp [chainEnd, crcNext, ht]

/-- A chain starting with a CRC record is a chain from CRC 0 (a fresh decoder's). -/
private theorem chainOk_crcHead (C : WalCodec) {c : w32} {r : WalRec} {rs : List WalRec}
    (ht : r.typ = crcType) (h : ChainOk C c (r :: rs)) : ChainOk C 0#32 (r :: rs) := by
  obtain ⟨-, h2⟩ := h
  refine ⟨?_, ?_⟩
  · simp [CrcOk, ht]
  · simpa [crcNext, ht] using h2

/-- **The reader past frames of `rs` reads `rs`, then `Z`; where it ends when `Z` is empty.** -/
theorem walDecodeFrom_framesEndZ {C : WalCodec} (hC : C.Ok) {last : List w8} {rs : List WalRec}
    {c : w32} (hfit : RecsFit C rs) (hch : ChainOk C c rs) (hpre : recFrames C rs <+: last) :
    (walDecodeFrom C true last 0 c).recs =
      rs ++ (walDecodeFrom C true last (recFrames C rs).length (chainEnd C c rs)).recs ∧
    ((walDecodeFrom C true last (recFrames C rs).length (chainEnd C c rs)).recs = [] →
      (walDecodeFrom C true last 0 c).off = (recFrames C rs).length ∧
      (walDecodeFrom C true last 0 c).crc = chainEnd C c rs) := by
  obtain ⟨rest, hrest⟩ := hpre
  rw [walDecodeFrom_frames hC (last := true) (bs := last) rs (off := 0) (c := c) (rest := rest) hfit hch
    (by rw [List.drop_zero, hrest])]
  rw [Nat.zero_add]
  refine ⟨rfl, fun hZ => ?_⟩
  revert hZ
  rw [walDecodeFrom_unfold]
  generalize hd : decStep C true last (recFrames C rs).length (chainEnd C c rs) = st
  cases st with
  | stop s => simp
  | accept r len c' => simp

/-- **One file holding the frames of `rs`, then nothing the reader accepts**: it ends at their end. -/
theorem walDecodeFrom_framesEnd {C : WalCodec} (hC : C.Ok) {last : List w8} {rs : List WalRec}
    {c : w32} (hfit : RecsFit C rs) (hch : ChainOk C c rs) (hpre : recFrames C rs <+: last)
    (hend : ∀ r len c', decStep C true last (recFrames C rs).length (chainEnd C c rs) ≠ .accept r len c') :
    (walDecodeFrom C true last 0 c).recs = rs ∧
    (walDecodeFrom C true last 0 c).off = (recFrames C rs).length ∧
    (walDecodeFrom C true last 0 c).crc = chainEnd C c rs := by
  obtain ⟨rest, hrest⟩ := hpre
  rw [walDecodeFrom_frames hC (last := true) (bs := last) rs (off := 0) (c := c) (rest := rest) hfit hch
    (by rw [List.drop_zero, hrest])]
  rw [Nat.zero_add, walDecodeFrom_unfold]
  generalize hd : decStep C true last (recFrames C rs).length (chainEnd C c rs) = st
  cases st with
  | stop s => simp
  | accept r len c' => exact absurd hd (hend r len c')

/-- **Intact files, then a last file** (see the file header). -/
theorem walDecodeFiles_intact_last {C : WalCodec} (hC : C.Ok) (last : List w8) :
    ∀ (rss : List (List WalRec)) (c : w32), RecsFit C rss.flatten → ChainOk C c rss.flatten →
    walDecodeFiles C (rss.map (recFrames C) ++ [last]) c =
      { walDecodeFrom C true last 0 (chainEnd C c rss.flatten) with
        recs := rss.flatten ++ (walDecodeFrom C true last 0 (chainEnd C c rss.flatten)).recs }
  | [], c, _, _ => by simp [walDecodeFiles, chainEnd]
  | rs :: rss, c, hfit, hch => by
    have hfit1 : RecsFit C rs := fun r hr => hfit r (by simp [hr])
    have hfit2 : RecsFit C rss.flatten := fun r hr => hfit r (by simp only [List.flatten_cons]; simp [hr])
    rw [List.flatten_cons, chainOk_append] at hch
    have ih := walDecodeFiles_intact_last hC last rss (chainEnd C c rs) hfit2 hch.2
    have h1 := walDecodeFrom_segFile hC false hfit1 hch.1 (z := 0) (Or.inl rfl)
    have hseg : segFile C rs 0 = recFrames C rs := by simp [segFile]
    rw [hseg] at h1
    obtain ⟨g, fs, hgf⟩ : ∃ g fs, rss.map (recFrames C) ++ [last] = g :: fs := by
      cases h : rss.map (recFrames C) ++ [last] with
      | nil => simp at h
      | cons g fs => exact ⟨g, fs, rfl⟩
    rw [List.map_cons, List.cons_append, hgf]
    rw [hgf] at ih
    simp only [walDecodeFiles, h1, ↓reduceIte, ih, List.flatten_cons, chainEnd_append, List.append_assoc]

/-- The files of a cut (`segsDs … false …`) start with the cut's header. -/
theorem segsDs_false_cut (M : WalMarshal) (md : List w8) :
    ∀ (P : WalHist) (Ss : List WalHist) (q : Nat) (D : List (w64 × List w8)),
    (segsDs M md false P Ss)[q]? = some D → ∃ hs rest, D = cutHdrDs M md hs ++ rest
  | _, [], _, _, h => by simp [segsDs] at h
  | P, S :: Ss, 0, D, h => by
    simp only [segsDs, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨walLastHS P, S.flatMap (opDs M), by simp [segHdrDs]⟩
  | P, S :: Ss, q + 1, D, h => by
    simp only [segsDs, List.getElem?_cons_succ] at h
    exact segsDs_false_cut M md (P ++ S) Ss q D h

/-- Every file after the first starts with a cut's header. -/
private theorem segsDs_cut (M : WalMarshal) (md : List w8) (first : Bool) (P : WalHist) (Ss : List WalHist)
    (p : Nat) (hp : 1 ≤ p) (D : List (w64 × List w8)) (h : (segsDs M md first P Ss)[p]? = some D) :
    ∃ hs rest, D = cutHdrDs M md hs ++ rest := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  cases Ss with
  | nil => simp [segsDs] at h
  | cons S Ss =>
    simp only [segsDs, List.getElem?_cons_succ] at h
    exact segsDs_false_cut M md (P ++ S) Ss q D h

theorem chainSegs_getElem? (C : WalCodec) :
    ∀ (c : w32) (Ds : List (List (w64 × List w8))) (p : Nat) (rs : List WalRec),
    (chainSegs C c Ds)[p]? = some rs → ∃ c' D, Ds[p]? = some D ∧ rs = chainRecs C c' D
  | _, [], _, _, h => by simp [chainSegs] at h
  | c, D :: Ds, 0, rs, h => by
    simp only [chainSegs, List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨c, D, rfl, h.symm⟩
  | c, D :: Ds, p + 1, rs, h => by
    simp only [chainSegs, List.getElem?_cons_succ] at h
    obtain ⟨c', D', h1, h2⟩ := chainSegs_getElem? C _ Ds p rs h
    exact ⟨c', D', by simpa using h1, h2⟩

theorem chainRecs_cutHead (C : WalCodec) (M : WalMarshal) (md : List w8) (c : w32) (hs : HardStateM)
    (rest : List (w64 × List w8)) :
    ∃ r rs, chainRecs C c (cutHdrDs M md hs ++ rest) = r :: rs ∧ r.typ = crcType := by
  simp only [cutHdrDs, List.cons_append, chainRecs]
  exact ⟨_, _, rfl, rfl⟩

/-- **Where the reader ends on the running WAL's files from segment `p` on** (`walDecodeFiles_running`'s
hypotheses): it reads the records from segment `p` on, then `Y`, then `Z` (nothing, or a run headed by a
`Type`-0 record: `StopAt`, W1 step 2); when `Z` is empty, at the end of the last segment's frames, at the
chain's CRC after every record. -/
theorem walDecodeFiles_running_end {C : WalCodec} (hC : C.Ok) (M : WalMarshal) (md : List w8)
    (A : List WalHist) (Sl : WalHist) (p : Nat) (hp : p ≤ A.length) (last : List w8)
    (Y : List WalRec)
    (hfit : RecsFit C (recsOfSegs C M md (A ++ [Sl]))) (hfitY : RecsFit C Y)
    (hchY : ChainOk C (chainEnd C 0#32 (recsOfSegs C M md (A ++ [Sl]))) Y)
    (hpre : recFrames C (lastRecs C M md A Sl ++ Y) <+: last)
    (hend : StopAt C true last (recFrames C (lastRecs C M md A Sl ++ Y)).length
      (chainEnd C (chainEnd C 0#32 (recsOfSegs C M md (A ++ [Sl]))) Y)) :
    ∃ Z : List WalRec, Z = (walDecodeFrom C true last (recFrames C (lastRecs C M md A Sl ++ Y)).length
        (chainEnd C (chainEnd C 0#32 (recsOfSegs C M md (A ++ [Sl]))) Y)).recs ∧
      (∀ z ∈ Z.head?, z.typ = 0#64) ∧
    (walDecodeFiles C (((chainSegs C 0#32 (segsDs M md true [] A)).drop p).map (recFrames C) ++ [last])
        0#32).recs =
      (recsOfSegs C M md (A ++ [Sl])).drop (recsOfSegs C M md (A.take p)).length ++ Y ++ Z ∧
    (Z = [] →
    (walDecodeFiles C (((chainSegs C 0#32 (segsDs M md true [] A)).drop p).map (recFrames C) ++ [last])
        0#32).off = (recFrames C (lastRecs C M md A Sl ++ Y)).length ∧
    (walDecodeFiles C (((chainSegs C 0#32 (segsDs M md true [] A)).drop p).map (recFrames C) ++ [last])
        0#32).crc = chainEnd C (chainEnd C 0#32 (recsOfSegs C M md (A ++ [Sl]))) Y) ∧
    (walDecodeFiles C (((chainSegs C 0#32 (segsDs M md true [] A)).drop p).map (recFrames C) ++ [last])
        0#32).stop = (walDecodeFrom C true last (recFrames C (lastRecs C M md A Sl ++ Y)).length
        (chainEnd C (chainEnd C 0#32 (recsOfSegs C M md (A ++ [Sl]))) Y)).stop ∧
    Reach C (((chainSegs C 0#32 (segsDs M md true [] A)).drop p).map (recFrames C) ++ [last]) 0 0#32
      [last] (recFrames C (lastRecs C M md A Sl)).length (chainEnd C 0#32 (recsOfSegs C M md (A ++ [Sl])))
      ((recsOfSegs C M md (A ++ [Sl])).drop (recsOfSegs C M md (A.take p)).length).length := by
  have hrun0 := walDecodeFiles_running_recs hC M md A Sl p hp last Y hfit hfitY hchY hpre hend
  generalize hZdef : (walDecodeFrom C true last (recFrames C (lastRecs C M md A Sl ++ Y)).length
      (chainEnd C (chainEnd C 0#32 (recsOfSegs C M md (A ++ [Sl]))) Y)).recs = Z at hrun0
  obtain ⟨hZ0, hrun⟩ := hrun0
  generalize hL : chainSegs C 0#32 (segsDs M md true [] A) = L at hrun
  have hrecs := hrun
  have hLl : L.length = A.length := by rw [← hL, length_chainSegs, length_segsDs]
  have hfull : recsOfSegs C M md (A ++ [Sl]) = L.flatten ++ lastRecs C M md A Sl := by
    rw [recsOfSegs_snocR, ← hL, flatten_chainSegs]; rfl
  have hchF : ChainOk C 0#32 (recsOfSegs C M md (A ++ [Sl])) :=
    chainOk_chainRecs hC 0#32 _ (segsDs_crcOk M md true [] (A ++ [Sl]))
  have hsplitF : recsOfSegs C M md (A ++ [Sl]) =
      (L.take p).flatten ++ ((L.drop p).flatten ++ lastRecs C M md A Sl) := by
    rw [hfull, ← List.append_assoc, ← List.flatten_append, List.take_append_drop]
  generalize hX : (L.drop p).flatten ++ lastRecs C M md A Sl = X at hsplitF
  -- `X` is a chain from CRC 0, ending where the whole chain does.
  have hX0 : ChainOk C 0#32 X ∧ chainEnd C 0#32 X = chainEnd C 0#32 (recsOfSegs C M md (A ++ [Sl])) := by
    rcases Nat.eq_zero_or_pos p with h0 | hpos
    · subst h0
      simp only [List.take_zero, List.flatten_nil, List.nil_append] at hsplitF
      rw [← hsplitF]; exact ⟨hchF, rfl⟩
    · -- the first record of `X` is a cut's CRC record
      obtain ⟨r, rs, hXr, hrt⟩ : ∃ r rs, X = r :: rs ∧ r.typ = crcType := by
        rw [← hX]
        rcases hd : L.drop p with _ | ⟨rs0, Ls⟩
        · have hpA : p = A.length := by
            have := List.drop_eq_nil_iff.1 hd; omega
          have hAne : A ≠ [] := by intro h; rw [h] at hpA; simp at hpA; omega
          simp only [List.flatten_nil, List.nil_append, lastRecs, segHdrDs, if_neg hAne,
            Bool.false_eq_true, ↓reduceIte, List.append_assoc]
          exact chainRecs_cutHead C M md _ _ _
        · have hg : L[p]? = some rs0 := by
            rw [← List.head?_drop, hd]; rfl
          rw [← hL] at hg
          obtain ⟨c', D, hD, hrs⟩ := chainSegs_getElem? C _ _ p rs0 hg
          obtain ⟨hs, rest, rfl⟩ := segsDs_cut M md true [] A p hpos D hD
          obtain ⟨r, rs, h1, h2⟩ := chainRecs_cutHead C M md c' hs rest
          rw [hrs, h1]
          exact ⟨r, rs ++ (Ls.flatten ++ lastRecs C M md A Sl), by simp, h2⟩
      rw [hsplitF, chainOk_append] at hchF
      rw [hXr] at hchF ⊢
      refine ⟨chainOk_crcHead C hrt hchF.2, ?_⟩
      rw [hsplitF, chainEnd_append, hXr]
      exact chainEnd_crcHead C rs hrt
  obtain ⟨hchX, hendX⟩ := hX0
  have hfitX : RecsFit C X := fun r hr => hfit r (by rw [hsplitF]; exact List.mem_append_right _ hr)
  rw [← hX] at hchX hfitX hendX
  rw [chainOk_append] at hchX
  have hfitD : RecsFit C (L.drop p).flatten := fun r hr => hfitX r (List.mem_append_left _ hr)
  have hfitl : RecsFit C (lastRecs C M md A Sl) := fun r hr => hfitX r (List.mem_append_right _ hr)
  rw [walDecodeFiles_intact_last hC last _ 0#32 hfitD hchX.1]
  rw [chainEnd_append] at hendX
  have hfitl' : RecsFit C (lastRecs C M md A Sl ++ Y) := fun r hr => by
    rcases List.mem_append.1 hr with hr | hr
    · exact hfitl r hr
    · exact hfitY r hr
  have hchl' : ChainOk C (chainEnd C 0#32 (L.drop p).flatten) (lastRecs C M md A Sl ++ Y) :=
    (chainOk_append C _ _ _).2 ⟨hchX.2, by rw [hendX]; exact hchY⟩
  have hendl' : chainEnd C (chainEnd C 0#32 (L.drop p).flatten) (lastRecs C M md A Sl ++ Y) =
      chainEnd C (chainEnd C 0#32 (recsOfSegs C M md (A ++ [Sl])))  Y := by
    rw [chainEnd_append, hendX]
  have hE := walDecodeFrom_framesEndZ hC hfitl' hchl' hpre
  rw [hendl', hZdef] at hE
  have hint := walDecodeFiles_intact_last hC last (L.drop p) 0#32 hfitD hchX.1
  rw [hint] at hrun
  simp only [hE.1] at hrun
  have hcnt : ((L.drop p).flatten ++ lastRecs C M md A Sl) =
      (recsOfSegs C M md (A ++ [Sl])).drop (recsOfSegs C M md (A.take p)).length := by
    simp only [← List.append_assoc] at hrun
    exact List.append_cancel_right (List.append_cancel_right hrun)
  have hLne : lastRecs C M md A Sl ≠ [] := by
    unfold lastRecs segHdrDs hdrDs cutHdrDs
    split <;> simp [chainRecs]
  have hpreL : recFrames C (lastRecs C M md A Sl) <+: last := by
    rw [recFrames_append] at hpre
    exact (List.prefix_append _ _).trans hpre
  have hR := reach_files hC last _ hLne (L.drop p) 0#32 hfitX ((chainOk_append C _ _ _).2 hchX) hpreL
  rw [chainEnd_append, hendX, ← List.length_append, hcnt] at hR
  rw [hint] at hrecs
  refine ⟨Z, rfl, hZ0, hrecs, fun hZ => ⟨(hE.2 hZ).1, by simp only; rw [(hE.2 hZ).2]⟩, ?_, hR⟩
  obtain ⟨rest, hrest⟩ := hpre
  simp only
  rw [walDecodeFrom_frames hC _ hfitl' hchl' (rest := rest) (by rw [List.drop_zero, hrest]), Nat.zero_add, hendl']

/-- **Where `ReadAll`'s reader ends on the named segments from the `kk`-th on**
(`walReadFiles_running`'s premises): it reads the WAL's records, a torn `Save`'s entry records, then `Y`
(nothing, or a run headed by a `Type`-0 record: W1 step 2); when `Y` is empty, it ends after the entry
records, at the chain's CRC after them. -/
theorem walReadFiles_running_end {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {d : WalDur} {lay : WalLay}
    {ents : Ents} (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (kk : Nat)
    (hkk : kk < lay.segs.length) :
    ∃ es : List EntryM,
      (es ≠ [] → lay.z0 = (segStream C Mr d lay.cuts lay.cuts.length).length) ∧
      ∃ Y : List WalRec, (∀ y ∈ Y.head?, y.typ = 0#64) ∧
      (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).recs =
        (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)).drop
          (recsOfSegs C Mr d.metadata ((segsOf (histM d) lay.cuts).take (lay.first + kk))).length ++
        chainRecs C (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))
          (pendDs Mr es) ++ Y ∧
      (Y = [] →
      (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).off = lay.wr +
        (recFrames C (chainRecs C (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))
          (pendDs Mr es))).length ∧
      (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).crc =
        crcAfter C (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))) (pendDs Mr es)) ∧
      (Y = [] → ∀ g, lay.segs.getLast? = some g → ¬ TornAt C (segImg g) lay.wr
        (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))) ∧
      ((walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).stop = .eof →
        ∀ g, lay.segs.getLast? = some g → ¬ HardRd C (segImg g) lay.wr
          (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))) ∧
      (∃ fl, Reach C ((lay.segs.drop kk).map segImg) 0 0#32 fl lay.wr
        (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))
        ((recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)).drop
          (recsOfSegs C Mr d.metadata ((segsOf (histM d) lay.cuts).take (lay.first + kk))).length).length) ∧
      -- F12 (D1): the last file read from `wr`: the pending run, then `Y`, and the files' stop
      (∀ g, lay.segs.getLast? = some g →
        (walDecodeFrom C true (segImg g) lay.wr
          (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))).recs =
          chainRecs C (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))
            (pendDs Mr es) ++ Y ∧
        (walDecodeFrom C true (segImg g) lay.wr
          (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))).stop =
          (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).stop) := by
  have hne : lay.segs ≠ [] := hab.nonempty
  obtain ⟨-, -, hfl⟩ := hab.cuts
  generalize hSs : segsOf (histM d) lay.cuts = Ss
  have hSsl : Ss.length = lay.cuts.length + 1 := by rw [← hSs]; simp [segsOf]
  have hSne : Ss ≠ [] := by intro h; rw [h] at hSsl; simp at hSsl
  have hsplit : Ss = Ss.dropLast ++ [Ss.getLast hSne] := (List.dropLast_concat_getLast _).symm
  generalize hA : Ss.dropLast = A at hsplit
  generalize hSl : Ss.getLast hSne = Sl at hsplit
  have hAl : A.length = lay.cuts.length := by rw [← hA, List.length_dropLast, hSsl]; simp
  have hrecs : segRecs C Mr d lay.cuts =
      chainSegs C 0#32 (segsDs Mr d.metadata true [] A) ++ [lastRecs C Mr d.metadata A Sl] := by
    unfold segRecs; rw [hSs, hsplit, chainSegs_snocR]
  have hlenA : (chainSegs C 0#32 (segsDs Mr d.metadata true [] A)).length = A.length := by
    rw [length_chainSegs, length_segsDs]
  have hstreamL : segStream C Mr d lay.cuts lay.cuts.length = recFrames C (lastRecs C Mr d.metadata A Sl) := by
    unfold segStream; rw [hrecs, ← hAl, ← hlenA, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp
  have hstream : ∀ i (hi : i < A.length), segStream C Mr d lay.cuts i =
      recFrames C ((chainSegs C 0#32 (segsDs Mr d.metadata true [] A))[i]'(by omega)) := by
    intro i hi
    unfold segStream
    rw [hrecs, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hsegs : lay.segs = lay.segs.dropLast ++ [lay.segs.getLast hne] := (List.dropLast_concat_getLast _).symm
  generalize hgL : lay.segs.getLast hne = gL at hsegs
  have hgL' : lay.segs.getLast? = some gL := by rw [List.getLast?_eq_getLast hne, hgL]
  have hTL := hab.lastEx hex gL hgL'
  have himg := tailLast_img hTL hwr
  have hfiles : (lay.segs.drop kk).map segImg =
      ((chainSegs C 0#32 (segsDs Mr d.metadata true [] A)).drop (lay.first + kk)).map (recFrames C) ++
        [segImg gL] := by
    have hdl : lay.segs.dropLast.length + 1 = lay.segs.length := by
      rw [List.length_dropLast]; have := List.length_pos_iff.2 hne; omega
    conv => lhs; rw [hsegs]
    rw [List.drop_append_of_le_length (by omega), List.map_append, List.map_singleton]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_map, List.length_drop, hlenA, hAl]; omega
    · intro j h1 h2
      simp only [List.length_map, List.length_drop] at h1
      simp only [List.getElem_map, List.getElem_drop]
      have hj : kk + j + 1 < lay.segs.length := by omega
      have hg : lay.segs[kk + j]? = some (lay.segs.dropLast[kk + j]'(by omega)) := by
        rw [List.getElem_dropLast]; exact List.getElem?_eq_getElem _
      have hint := hab.intact (kk + j) _ hj hg
      rw [segImg, hint, List.map_map]
      have e : (Prod.fst ∘ durB) = (id : w8 → w8) := rfl
      rw [e, List.map_id, hstream (lay.first + (kk + j)) (by omega)]
      congr 2; omega
  rw [hfiles]
  have hfit : RecsFit C (recsOfSegs C Mr d.metadata (A ++ [Sl])) := by
    rw [← hsplit, ← hSs]; exact hab.fit
  have hpendS := hab.tailStop -- `PendStopW`, read as `PendStopT` (`PendStopW.toT`)
  rw [hSs, hsplit] at hpendS
  rw [hsplit, List.take_append_of_le_length (by omega)]
  obtain ⟨-, -, h3, h4, -, h6, h7, h8⟩ := hTL
  generalize hS : segStream C Mr d lay.cuts lay.cuts.length = S at *
  generalize hc : chainEnd C 0#32 (recsOfSegs C Mr d.metadata (A ++ [Sl])) = c at *
  have hchE : ∀ es : List EntryM, ChainOk C c (chainRecs C c (pendDs Mr es)) := fun es =>
    chainOk_chainRecs hC _ _ (by intro q hq h; simp [pendDs] at hq; obtain ⟨e, -, rfl⟩ := hq; cases h)
  obtain ⟨es, hes, hfE, hpX, hendX⟩ : ∃ es : List EntryM, (es ≠ [] → lay.z0 = S.length) ∧
      RecsFit C (chainRecs C c (pendDs Mr es)) ∧
      recFrames C (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr es)) <+: segImg gL ∧
      StopAt C true (segImg gL)
        (recFrames C (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr es))).length
        (chainEnd C c (chainRecs C c (pendDs Mr es))) := by
    by_cases hz : lay.z0 < S.length
    · refine ⟨[], fun h => absurd rfl h, fun _ h => by simp [pendDs, chainRecs] at h, ?_, ?_⟩
      · simp only [pendDs, List.map_nil, chainRecs, List.append_nil]
        rw [himg, ← hstreamL]; exact List.prefix_append _ _
      · apply StopAt.of_ne
        intro r len c'
        simp only [pendDs, List.map_nil, chainRecs, List.append_nil]
        rw [← hstreamL]
        apply decStep_zeros_any C true (z := lay.old.length - S.length)
        rw [himg, List.drop_left]
        apply List.ext_getElem
        · simp
        · intro b hb1 hb2
          simp only [List.getElem_drop, List.getElem_replicate]
          have := h8 hz (S.length + b) (by omega) (by simp at hb1; omega)
          rwa [getD_of_lt _ _ _ (by simp at hb1; omega)] at this
    · have hz0 : lay.z0 = S.length := by omega
      have hold : segImg gL = lay.old := by
        rw [himg]
        have : S = lay.old.take S.length := by rw [← hz0, ← h7, hz0, List.take_length]
        conv => lhs; arg 1; rw [this]
        exact List.take_append_drop _ _
      obtain ⟨es, hfE, hpE, hrE⟩ := (hpendS hz0).toT
      have hSo : S = lay.old.take lay.z0 := by rw [hz0, ← hold, himg, List.take_left' rfl]
      refine ⟨es, fun _ => hz0, hfE, ?_, ?_⟩
      · rw [hold, recFrames_append, ← hstreamL]
        obtain ⟨t, ht⟩ := hpE
        refine ⟨t, ?_⟩
        rw [List.append_assoc, ht, hSo, List.take_append_drop]
      · rw [hold, recFrames_append, List.length_append, ← hstreamL, chainEnd_chainRecs, ← hz0]
        exact hrE
  subst hc
  have hE := walDecodeFiles_running_end hC Mr d.metadata A Sl (lay.first + kk) (by omega) (segImg gL) _
    hfit hfE (hchE es) hpX hendX
  obtain ⟨Z, hZd, hZ0, hrecs, hoc, hstE, hR⟩ := hE
  refine ⟨es, hes, Z, hZ0, hrecs, fun hZ => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [(hoc hZ).1, recFrames_append, List.length_append, ← hstreamL, hwr]
  · rw [(hoc hZ).2, chainEnd_chainRecs]
  · -- W1 Type bytes §15.4: the last file read from `wr`: the pending run, then `Z`
    intro hZ g hg
    rw [hgL'] at hg; cases hg
    rintro ⟨y, hy, h0⟩
    obtain ⟨t, ht⟩ := hpX
    have hrest : (segImg gL).drop lay.wr = recFrames C (chainRecs C (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (A ++ [Sl]))) (pendDs Mr es)) ++ t := by
      rw [← ht, recFrames_append, List.append_assoc, hwr, hstreamL, List.drop_left]
    rw [walDecodeFrom_pend hC hfE hrest] at hy
    rw [recFrames_append, List.length_append, ← hstreamL, ← hwr, chainEnd_chainRecs, hZ] at hZd
    rw [← hZd, List.append_nil] at hy
    have htk := typOk_chainRecs C _ (pendDs Mr es) (dsTyp_pendDs Mr es) y hy
    simp only [TypOk, h0] at htk
    simp at htk
  · -- F12 (D1): the last file read from `wr`: the pending run, then the reader's stop, the end
    intro hst g hg
    rw [hgL'] at hg; cases hg
    obtain ⟨t, ht⟩ := hpX
    have hrest : (segImg gL).drop lay.wr = recFrames C (chainRecs C (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (A ++ [Sl]))) (pendDs Mr es)) ++ t := by
      rw [← ht, recFrames_append, List.append_assoc, hwr, hstreamL, List.drop_left]
    refine not_hardRd_of_frames hC hfE (hchE es) hrest (.inl ?_)
    have h := hstE.symm.trans hst
    rw [recFrames_append, List.length_append, ← hstreamL, ← hwr] at h
    exact h
  · refine ⟨⟨[segImg gL], ?_⟩, ?_⟩
    · have h := hR
      rw [← hstreamL, ← hwr] at h
      exact h
    · intro g hg
      rw [hgL'] at hg; cases hg
      obtain ⟨t, ht⟩ := hpX
      have hrest : (segImg gL).drop lay.wr = recFrames C (chainRecs C (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (A ++ [Sl]))) (pendDs Mr es)) ++ t := by
        rw [← ht, recFrames_append, List.append_assoc, hwr, hstreamL, List.drop_left]
      have hfr := walDecodeFrom_frames hC (last := true) _ hfE (hchE es) hrest
      have hZd' := hZd
      rw [recFrames_append, List.length_append, ← hstreamL, ← hwr, chainEnd_chainRecs] at hZd'
      have hstE' := hstE
      rw [recFrames_append, List.length_append, ← hstreamL, ← hwr, chainEnd_chainRecs] at hstE'
      refine ⟨?_, ?_⟩
      · rw [hfr]; simp only [chainEnd_chainRecs]; rw [← hZd']
      · rw [hfr]; simp only [chainEnd_chainRecs]; rw [← hstE']

/-- **The write position is inside the last file** (`walReadFiles_running`'s premises): `lay.wr` is at
most the length of the last of the files read. -/
theorem walReadFiles_wr_le {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay}
    {ents : Ents} (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (kk : Nat) (gs : List SegG)
    (hgs : lay.segs.drop kk = gs) (g : SegG) (hg : gs.getLast? = some g) :
    lay.wr ≤ g.bs.length := by
  have hg' : lay.segs.getLast? = some g := by
    have hne : gs ≠ [] := by intro h; rw [h] at hg; simp at hg
    rw [← hgs] at hg hne
    rw [List.getLast?_drop, if_neg (by intro h; exact hne (List.drop_eq_nil_of_le h))] at hg
    exact hg
  have himg := tailLast_img (hab.lastEx hex g hg') hwr
  have := congrArg List.length himg
  simp only [segImg, List.length_map, List.length_append] at this
  omega

/-- **`walReadFiles_running_end` where no record read has type 0** (`ReadAll`'s fold succeeded:
`readAllFoldP_typ0`): no records past the pending run, and the decoder ends at its end. -/
theorem walReadFiles_running_end_no0 {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {d : WalDur} {lay : WalLay}
    {ents : Ents} (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (kk : Nat)
    (hkk : kk < lay.segs.length)
    (h0 : ∀ r ∈ (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).recs, r.typ ≠ 0#64) :
    ∃ es : List EntryM,
      (es ≠ [] → lay.z0 = (segStream C Mr d lay.cuts lay.cuts.length).length) ∧
      (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).recs =
        (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)).drop
          (recsOfSegs C Mr d.metadata ((segsOf (histM d) lay.cuts).take (lay.first + kk))).length ++
        chainRecs C (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))
          (pendDs Mr es) ∧
      (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).off = lay.wr +
        (recFrames C (chainRecs C (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))
          (pendDs Mr es))).length ∧
      (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).crc =
        crcAfter C (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))) (pendDs Mr es) ∧
      ∃ fl, Reach C ((lay.segs.drop kk).map segImg) 0 0#32 fl lay.wr
        (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))
        ((recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)).drop
          (recsOfSegs C Mr d.metadata ((segsOf (histM d) lay.cuts).take (lay.first + kk))).length).length := by
  obtain ⟨es, hes, Z, hZ0, hrec, hoc, -, -, hR, -⟩ := walReadFiles_running_end hC hab hex hwr kk hkk
  have hZ : Z = [] := by
    cases Z with
    | nil => rfl
    | cons z Z' => exact absurd (hZ0 z rfl) (h0 z (by rw [hrec]; simp))
  subst hZ
  exact ⟨es, hes, by simpa using hrec, (hoc rfl).1, (hoc rfl).2, hR⟩


end endpos

end WalFs
end EtcdGrove
end Perennial
