/- Lean-first (no Rocq counterpart).

# What `ReadAll`'s reader decodes from the running WAL's files (pure; W3/W5 of `notes/wal-fsext-plan.md`)

`ReadAll` (S/wal.go:512-596) reads, with a fresh decoder, the page-cache bytes of the WAL's segments
from the one `Open` selected (position `p` among the history's segments `A ++ [Sl]`) on: every
segment but the last holds exactly its frames (`WalAbsD.intact`), the last its frames then bytes
past them on which the reader accepts nothing (`hend`: zeros, or the frames found at the generation's
start ended there, `WalAbsD.tailStop`). Then the reader's records are exactly the WAL's records from
segment `p` on (`walDecodeFiles_running`), through `walDecodeFiles_core` (`p = 0`) and
`walDecodeFiles_suffix` (`p > 0`, a cut file: the decoder's CRC starts at 0 and the cut's CRC record
re-seeds it).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.SegPre
public import Proof.go_etcd_io.etcd.server.v3.storage.WalEncSuffix
public import Proof.go_etcd_io.etcd.server.v3.storage.WalEncSegsImg

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc go_etcd_io.raft.v3

section decode
variable [GooseExts]

theorem chainSegs_appendR (C : WalCodec) :
    ∀ (c : w32) (A B : List (List (w64 × List w8))),
      chainSegs C c (A ++ B) = chainSegs C c A ++ chainSegs C (crcAfter C c A.flatten) B
  | c, [], B => by simp [chainSegs, crcAfter]
  | c, D :: A, B => by
    simp only [List.cons_append, chainSegs, List.flatten_cons]
    rw [chainSegs_appendR C (crcAfter C c D) A B]
    simp [crcAfter, List.foldl_append]

/-- **A cut history keeping every operation's records is the history.** -/
theorem histCut_of_le (M : WalMarshal) : ∀ (H : WalHist) (n : Nat),
    (H.flatMap (opDs M)).length ≤ n → histCut M H n = H
  | [], _, _ => rfl
  | o :: H, n, h => by
    simp only [List.flatMap_cons, List.length_append] at h
    simp only [histCut]
    rw [if_pos (by omega), histCut_of_le M H _ (by omega)]

theorem histCutRest_of_le (M : WalMarshal) : ∀ (H : WalHist) (n : Nat),
    (H.flatMap (opDs M)).length ≤ n → histCutRest M H n = []
  | [], _, _ => rfl
  | o :: H, n, h => by
    simp only [List.flatMap_cons, List.length_append] at h
    simp only [histCutRest]
    rw [if_pos (by omega), histCutRest_of_le M H _ (by omega)]

/-- The records of the last segment of the WAL with segments `A ++ [Sl]`. -/
def lastRecs (C : WalCodec) (M : WalMarshal) (md : List w8) (A : List WalHist) (Sl : WalHist) :
    List WalRec :=
  chainRecs C (crcAfter C 0#32 (segsDs M md true [] A).flatten)
    (segHdrDs M md (if A = [] then true else false) A.flatten ++ Sl.flatMap (opDs M))

theorem chainSegs_snocR (C : WalCodec) (M : WalMarshal) (md : List w8) (A : List WalHist)
    (Sl : WalHist) :
    chainSegs C 0#32 (segsDs M md true [] (A ++ [Sl])) =
      chainSegs C 0#32 (segsDs M md true [] A) ++ [lastRecs C M md A Sl] := by
  rw [segsDs_snoc, chainSegs_snoc]; rfl

theorem recsOfSegs_snocR (C : WalCodec) (M : WalMarshal) (md : List w8) (A : List WalHist)
    (Sl : WalHist) :
    recsOfSegs C M md (A ++ [Sl]) = recsOfSegs C M md A ++ lastRecs C M md A Sl := by
  unfold recsOfSegs
  rw [← flatten_chainSegs, chainSegs_snocR, List.flatten_append, flatten_chainSegs]
  simp

theorem chainEnd_lastRecs (C : WalCodec) (M : WalMarshal) (md : List w8) (A : List WalHist)
    (Sl : WalHist) :
    chainEnd C (crcAfter C 0#32 (segsDs M md true [] A).flatten) (lastRecs C M md A Sl) =
      chainEnd C 0#32 (recsOfSegs C M md (A ++ [Sl])) := by
  rw [recsOfSegs_snocR, chainEnd_append]
  congr 1
  unfold recsOfSegs
  rw [chainEnd_chainRecs]

/-- **No collision on the running last file**: it starts with the last segment's frames and the
reader accepts nothing at their end. -/
theorem noCollision_running {C : WalCodec} {c0 : w32} {rs : List WalRec} {last : List w8}
    (hpre : recFrames C rs <+: last)
    (hend : ∀ r len c', decStep C true last (recFrames C rs).length (chainEnd C c0 rs) ≠ .accept r len c') :
    NoCollisionFrom C c0 rs last := by
  intro xs ys r len c' hxy hacc
  cases ys with
  | nil =>
    rw [List.append_nil] at hxy; subst hxy
    exact absurd hacc (hend r len c')
  | cons r' ys' =>
    refine ⟨r', ys', rfl, ?_⟩
    obtain ⟨t, ht⟩ := hpre
    rw [← hxy, recFrames_append, recFrames_cons] at ht
    rw [← ht]
    simp

/-- **The reader on a last file holding the frames of `chainRecs C c D ++ X`, then nothing it
accepts but a record of `Type` 0** (`StopAt`): all of `D`, then `X`, then what the reader goes on to read
there (`Y`: nothing, or a run headed by a `Type`-0 record, W1 step 2). -/
theorem lastDec_running {C : WalCodec} (hC : C.Ok) {c : w32} {D : List (w64 × List w8)}
    {X : List WalRec} {last : List w8} (hfit : RecsFit C (chainRecs C c D ++ X))
    (hch : ChainOk C c (chainRecs C c D ++ X)) (hpre : recFrames C (chainRecs C c D ++ X) <+: last)
    (hend : StopAt C true last (recFrames C (chainRecs C c D ++ X)).length
      (chainEnd C c (chainRecs C c D ++ X))) :
    (∀ y ∈ (walDecodeFrom C true last (recFrames C (chainRecs C c D ++ X)).length
        (chainEnd C c (chainRecs C c D ++ X))).recs.head?, y.typ = 0#64) ∧
    LastDec C c D D.length (X ++ (walDecodeFrom C true last (recFrames C (chainRecs C c D ++ X)).length
        (chainEnd C c (chainRecs C c D ++ X))).recs) last := by
  have hlen : (chainRecs C c D).take D.length = chainRecs C c D := by
    rw [List.take_of_length_le (by simp [length_chainRecs])]
  refine ⟨?_, ?_, D.length, Nat.le_refl _, ?_⟩
  · rw [walDecodeFrom_unfold]
    cases hd : decStep C true last (recFrames C (chainRecs C c D ++ X)).length
        (chainEnd C c (chainRecs C c D ++ X)) with
    | stop s => simp
    | accept r len c' =>
      intro y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact hend _ _ _ hd
  · rw [hlen]
    exact List.IsPrefix.trans (by rw [recFrames_append]; exact List.prefix_append _ _) hpre
  · obtain ⟨rest, hrest⟩ := hpre
    have h := walDecodeFrom_frames hC (last := true) (bs := last) (chainRecs C c D ++ X) (off := 0)
      (c := c) (rest := rest) hfit hch (by rw [List.drop_zero, hrest])
    rw [h, hlen]
    simp only [Nat.zero_add, List.append_assoc]

/-- **The reader on the running WAL's files from segment `p` on** (see the file header): the WAL's
segments `A ++ [Sl]`, the files from `p ≤ |A|` on the frames of each segment of `A`, then `last`,
the last segment's frames followed by the frames of records `X` (chained on: a torn `Save`'s entry
records, `PendStop`; `X = []` when nothing is pending), then bytes the reader accepts nothing on but a
record of `Type` 0 (`StopAt`): the reader reads those records, then `Y`, nothing or a run headed by a
`Type`-0 record (W1 step 2; `walDecodeFiles_running` hides `Y`). -/
theorem walDecodeFiles_running_recs {C : WalCodec} (hC : C.Ok) (M : WalMarshal) (md : List w8)
    (A : List WalHist) (Sl : WalHist) (p : Nat) (hp : p ≤ A.length) (last : List w8)
    (X : List WalRec)
    (hfit : RecsFit C (recsOfSegs C M md (A ++ [Sl]))) (hfitX : RecsFit C X)
    (hchX : ChainOk C (chainEnd C 0#32 (recsOfSegs C M md (A ++ [Sl]))) X)
    (hpre : recFrames C (lastRecs C M md A Sl ++ X) <+: last)
    (hend : StopAt C true last (recFrames C (lastRecs C M md A Sl ++ X)).length
      (chainEnd C (chainEnd C 0#32 (recsOfSegs C M md (A ++ [Sl]))) X)) :
    (∀ y ∈ (walDecodeFrom C true last (recFrames C (lastRecs C M md A Sl ++ X)).length
        (chainEnd C (chainEnd C 0#32 (recsOfSegs C M md (A ++ [Sl]))) X)).recs.head?, y.typ = 0#64) ∧
    (walDecodeFiles C (((chainSegs C 0#32 (segsDs M md true [] A)).drop p).map (recFrames C) ++ [last])
        0#32).recs =
      (recsOfSegs C M md (A ++ [Sl])).drop (recsOfSegs C M md (A.take p)).length ++ X ++
        (walDecodeFrom C true last (recFrames C (lastRecs C M md A Sl ++ X)).length
          (chainEnd C (chainEnd C 0#32 (recsOfSegs C M md (A ++ [Sl]))) X)).recs := by
  generalize hYdef : (walDecodeFrom C true last (recFrames C (lastRecs C M md A Sl ++ X)).length
      (chainEnd C (chainEnd C 0#32 (recsOfSegs C M md (A ++ [Sl]))) X)).recs = Y
  have hY0 : ∀ y ∈ Y.head?, y.typ = 0#64 := by
    rw [← hYdef, walDecodeFrom_unfold]
    cases hd : decStep C true last (recFrames C (lastRecs C M md A Sl ++ X)).length
        (chainEnd C (chainEnd C 0#32 (recsOfSegs C M md (A ++ [Sl]))) X) with
    | stop s => simp
    | accept r len c' =>
      intro y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact hend _ _ _ hd
  refine ⟨hY0, ?_⟩
  rw [List.append_assoc]
  have hfitL : RecsFit C (lastRecs C M md A Sl) := fun r hr => hfit r (by
    rw [recsOfSegs_snocR]; exact List.mem_append_right _ hr)
  have hchL : ChainOk C (crcAfter C 0#32 (segsDs M md true [] A).flatten) (lastRecs C M md A Sl) := by
    unfold lastRecs
    exact chainOk_chainRecs hC _ _ (by
      have := segsDs_crcOk M md true [] (A ++ [Sl])
      intro q hq; apply this
      rw [segsDs_snoc, List.flatten_append]; simp only [List.flatten_cons, List.flatten_nil,
        List.append_nil]
      exact List.mem_append_right _ hq)
  have hLD : ∀ first' P', lastRecs C M md A Sl =
      chainRecs C (crcAfter C 0#32 (segsDs M md true [] A).flatten)
        (segHdrDs M md first' P' ++ Sl.flatMap (opDs M)) →
      LastDec C (crcAfter C 0#32 (segsDs M md true [] A).flatten)
        (segHdrDs M md first' P' ++ Sl.flatMap (opDs M))
        ((segHdrDs M md first' P').length + ((Sl.take Sl.length).flatMap (opDs M)).length) (X ++ Y)
        last := by
    intro first' P' hL
    rw [List.take_length]
    have := (lastDec_running hC (D := segHdrDs M md first' P' ++ Sl.flatMap (opDs M)) (X := X)
      (last := last) (by rw [← hL]; intro r hr; rcases List.mem_append.1 hr with h | h
                         · exact hfitL r h
                         · exact hfitX r h)
      (by rw [← hL, chainOk_append, chainEnd_lastRecs]; exact ⟨hchL, hchX⟩)
      (by rw [← hL]; exact hpre)
      (by rw [← hL, chainEnd_append, chainEnd_lastRecs]; exact hend)).2
    rw [← hL, chainEnd_append, chainEnd_lastRecs, hYdef] at this
    simpa using this
  have hseg0 : ∀ (rs : List WalRec), segFile C rs 0 = recFrames C rs := by
    intro rs; simp [segFile]
  have hzip : ∀ (L : List (List WalRec)),
      List.zipWith (fun rs z => segFile C rs z) L (List.replicate L.length 0) = L.map (recFrames C) := by
    intro L
    induction L with
    | nil => rfl
    | cons x L ih => simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, ih, hseg0, List.map_cons]
  rcases Nat.eq_zero_or_pos p with hp0 | hp0
  · -- From the first file.
    subst hp0
    have hfit' : RecsFit C (chainRecs C 0#32 (segsDs M md true [] (A ++ [Sl])).flatten) := hfit
    obtain ⟨n, hn, hdec⟩ := walDecodeFiles_core hC M md Sl Sl.length (X ++ Y) last A
      (List.replicate A.length 0) true [] 0#32 (by simp) (by simp) hfit'
      (by simp only [List.nil_append]; exact hLD _ _ rfl)
    have hint : intactFiles C M md true [] 0#32 A (List.replicate A.length 0) =
        (chainSegs C 0#32 (segsDs M md true [] A)).map (recFrames C) := by
      unfold intactFiles
      have := hzip (chainSegs C 0#32 (segsDs M md true [] A))
      rwa [length_chainSegs, length_segsDs] at this
    rw [List.drop_zero, ← hint, hdec, histCut_of_le M Sl n (by simpa using hn),
      histCutRest_of_le M Sl n (by simpa using hn), List.append_nil]
    simp [recsOfSegs, segsDs, chainRecs]
  · -- From a cut file.
    have hpre' : A.take p ≠ [] := by
      intro h; rw [List.take_eq_nil_iff] at h
      rcases h with h | h
      · omega
      · subst h; simp at hp; omega
    have hA : A = A.take p ++ A.drop p := (List.take_append_drop p A).symm
    have hAne : A ≠ [] := fun h => hpre' (by rw [h]; simp)
    have hc0 : (chainSegs C 0#32 (segsDs M md true [] A)).drop p =
        chainSegs C (crcAfter C 0#32 (segsDs M md true [] (A.take p)).flatten)
          (segsDs M md false (A.take p).flatten (A.drop p)) := by
      have e1 : chainSegs C 0#32 (segsDs M md true [] A) =
          chainSegs C 0#32 (segsDs M md true [] (A.take p)) ++
          chainSegs C (crcAfter C 0#32 (segsDs M md true [] (A.take p)).flatten)
            (segsDs M md false (A.take p).flatten (A.drop p)) := by
        conv => lhs; rw [hA]
        rw [segsDs_append, if_neg hpre', chainSegs_appendR]
        simp
      rw [e1, List.drop_left' (by rw [length_chainSegs, length_segsDs]; simp; omega)]
    have hss : A.take p ++ A.drop p ++ [Sl] = A ++ [Sl] := by rw [← hA]
    have hfit' : RecsFit C (recsOfSegs C M md (A.take p ++ A.drop p ++ Sl :: [])) := by
      rw [hss]; exact hfit
    obtain ⟨n, hn, hdec⟩ := walDecodeFiles_suffix hC M md (A.take p) (A.drop p) Sl []
      (List.replicate (A.drop p).length 0) (X ++ Y) last Sl.length hpre' (by simp) (by simp) hfit'
      (by
        simp only [← hA]
        have e : (if A = [] then true else false) = false := if_neg hAne
        exact hLD _ _ (by unfold lastRecs; rw [e]))
    have hint : intactFiles C M md false (A.take p).flatten
        (crcAfter C 0#32 (segsDs M md true [] (A.take p)).flatten) (A.drop p)
        (List.replicate (A.drop p).length 0) =
        ((chainSegs C 0#32 (segsDs M md true [] A)).drop p).map (recFrames C) := by
      unfold intactFiles
      rw [hc0]
      have := hzip (chainSegs C (crcAfter C 0#32 (segsDs M md true [] (A.take p)).flatten)
        (segsDs M md false (A.take p).flatten (A.drop p)))
      rwa [length_chainSegs, length_segsDs] at this
    rw [← hint, hdec, histCut_of_le M Sl n (by simpa using hn),
      histCutRest_of_le M Sl n (by simpa using hn), List.append_nil, ← hss, List.append_assoc,
      recsOfSegs_append C M md hpre', List.drop_left]

/-- **`walDecodeFiles_running_recs` with `Y` hidden.** -/
theorem walDecodeFiles_running {C : WalCodec} (hC : C.Ok) (M : WalMarshal) (md : List w8)
    (A : List WalHist) (Sl : WalHist) (p : Nat) (hp : p ≤ A.length) (last : List w8)
    (X : List WalRec)
    (hfit : RecsFit C (recsOfSegs C M md (A ++ [Sl]))) (hfitX : RecsFit C X)
    (hchX : ChainOk C (chainEnd C 0#32 (recsOfSegs C M md (A ++ [Sl]))) X)
    (hpre : recFrames C (lastRecs C M md A Sl ++ X) <+: last)
    (hend : StopAt C true last (recFrames C (lastRecs C M md A Sl ++ X)).length
      (chainEnd C (chainEnd C 0#32 (recsOfSegs C M md (A ++ [Sl]))) X)) :
    ∃ Y : List WalRec, (∀ y ∈ Y.head?, y.typ = 0#64) ∧
    (walDecodeFiles C (((chainSegs C 0#32 (segsDs M md true [] A)).drop p).map (recFrames C) ++ [last])
        0#32).recs =
      (recsOfSegs C M md (A ++ [Sl])).drop (recsOfSegs C M md (A.take p)).length ++ X ++ Y :=
  have h := walDecodeFiles_running_recs hC M md A Sl p hp last X hfit hfitX hchX hpre hend
  ⟨_, h.1, h.2⟩

end decode

end WalFs
end EtcdGrove
end Perennial
