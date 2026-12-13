/- Lean-first (no Rocq counterpart).

# A fresh WAL's decode loop as `wal.Unsaved` runs it (hNS H7 N1, option 1)

What `Unsaved`'s `(true, nil)` on a fresh WAL needs of the decode loop beyond `UnsavedFresh`'s reader facts:

* `fresh_noGoFail`: the Go decoder's `proto.Unmarshal` does not fail (`GoFail`) on a file holding encoder
  frames then zeros, at any frame boundary (`FilesAt`): a boundary inside the frames is the start of one
  of them (`recFail_frame`), the frames' end is zeros, where `decodeRecord` reads a zero length word or
  less than one, so no frame (`decFrame_zeros`). The boundary is one of the file's frames
  (`frames_prefix_zeros`: encoder frames that are a prefix of encoder frames then zeros are a prefix of
  them, frame by frame, by `decFrame`, since `decRec` inverts `encRec`).
* `ueof_self`: `errors.Is(io.ErrUnexpectedEOF, io.ErrUnexpectedEOF)` is `true` (a leaf `*errorString`,
  `errors.wp_Is_leaf`): the short-tail case, which `Decode` returns as `io.ErrUnexpectedEOF`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.UnsavedFresh
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.FilesAt
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailCrashPure
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.DecDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.VseAttemptLemmas
public import Proof.errors.ErrTree
public import Perennial.Proof.errors.Results

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc

section pure
variable [GooseExts]

/-- **No frame in zeros**: `decodeRecord` reads no frame where the rest of the file is zeros. -/
theorem decFrame_zeros {bs : List w8} {off m : Nat} (h : bs.drop off = List.replicate m (0#8)) :
    decFrame bs off = none := by
  unfold decFrame
  simp only [h, List.length_replicate]
  by_cases h0 : m = 0
  · simp [h0]
  by_cases h8 : m < 8
  · simp [h0, h8]
  have ht : (List.replicate m (0#8)).take 8 = List.replicate 8 (0#8) := by
    rw [List.take_replicate]; congr 1; omega
  have hz : leToU64 [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] = 0#64 := leToU64_zero8
  simp [h0, h8, ht, hz]

/-- **Encoder frames that are a prefix of encoder frames then zeros are a prefix of them.** -/
theorem frames_prefix_zeros {C : WalCodec} (hC : C.Ok) :
    ∀ (xs R : List WalRec) (s : List w8) (n : Nat), RecsFit C xs → RecsFit C R →
      recFrames C xs ++ s = recFrames C R ++ List.replicate n (0#8) → xs <+: R
  | [], _, _, _, _, _, _ => List.nil_prefix
  | x :: xs, R, s, n, hx, hR, h => by
    have hfx := hx x List.mem_cons_self
    rw [recFrames_cons, List.append_assoc] at h
    obtain ⟨dx, hdx, htx⟩ := decFrame_ofFrame (bs := frame (C.encRec x) ++ (recFrames C xs ++ s))
      (off := 0) hC hfx (by rw [List.drop_zero])
    cases R with
    | nil =>
      rw [recFrames_nil, List.nil_append] at h
      rw [h, decFrame_zeros (off := 0) (m := n) (by rw [List.drop_zero])] at hdx
      cases hdx
    | cons r R =>
      have hfr := hR r List.mem_cons_self
      rw [recFrames_cons, List.append_assoc] at h
      obtain ⟨dr, hdr, htr⟩ := decFrame_ofFrame
        (bs := frame (C.encRec r) ++ (recFrames C R ++ List.replicate n (0#8))) (off := 0) hC hfr
        (by rw [List.drop_zero])
      rw [h, hdr] at hdx
      simp only [Option.some.injEq, Prod.mk.injEq] at hdx
      obtain ⟨rfl, hl⟩ := hdx
      have he : C.encRec x = C.encRec r := by rw [← htx, ← htr, hl]
      have hxr : x = r := by
        have h1 := hC.dec_enc x hfx
        rw [he, hC.dec_enc r hfr] at h1
        exact (Option.some.inj h1).symm
      subst hxr
      rw [he] at h
      have h' := List.append_cancel_left h
      exact List.cons_prefix_cons.2 ⟨rfl, frames_prefix_zeros hC xs R s n
        (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (fun y hy => hR y (List.mem_cons_of_mem _ hy)) h'⟩

/-- **No failed `proto.Unmarshal` on encoder frames then zeros** (see the file header). -/
theorem fresh_noGoFail {C : WalCodec} (hC : C.Ok) {R : List WalRec} {n : Nat} (hfit : RecsFit C R)
    {off : Nat} {c : w32} {s : WalStop} {fs' : List (List w8)} {off' : Nat} {c' : w32}
    (hA : FilesAt C [recFrames C R ++ List.replicate n (0#8)] off c) :
    ¬ GoFail C [recFrames C R ++ List.replicate n (0#8)] off c s fs' off' c' := by
  intro hg
  obtain ⟨c0, xs, ys, rss, R', last, hoff, -, hcase⟩ := hA
  rcases hcase with ⟨hfs, -⟩ | ⟨hfs, hfo⟩
  · have := congrArg List.length hfs
    simp at this
  · injection hfs with hl
    subst hl
    obtain ⟨hfit', -, hpre, -⟩ := hfo
    simp only [List.flatten_nil, List.nil_append] at hfit' hpre
    obtain ⟨t, ht⟩ := hpre
    rw [recFrames_append, List.append_assoc] at ht
    obtain ⟨zs, rfl⟩ := frames_prefix_zeros hC xs R _ n
      (fun y hy => hfit' y (List.mem_append_left _ hy)) hfit ht
    cases hg with
    | here hf =>
      cases zs with
      | nil =>
        obtain ⟨data, rb, hd, -, -⟩ := hf
        rw [decFrame_zeros (m := n) (by rw [hoff, List.append_nil, List.drop_left])] at hd
        cases hd
      | cons z zs =>
        refine recFail_frame hC _ (rest := recFrames C zs ++ List.replicate n (0#8)) (hfit z (by simp)) ?_ hf
        rw [hoff, recFrames_append, recFrames_cons, List.append_assoc, List.drop_left, List.append_assoc]

/-- `fresh_noGoFail` on a suffix of the one file. -/
theorem fresh_noGoFail_drop {C : WalCodec} (hC : C.Ok) {R : List WalRec} {n : Nat} (hfit : RecsFit C R)
    {L : List (List w8)} (hL : L = [recFrames C R ++ List.replicate n (0#8)]) (k : Nat)
    {off : Nat} {c : w32} (hA : FilesAt C (L.drop k) off c) (s : WalStop) (fs' : List (List w8))
    (off' : Nat) (c' : w32) : ¬ GoFail C (L.drop k) off c s fs' off' c' := by
  subst hL
  cases k with
  | zero => exact fresh_noGoFail hC hfit hA
  | succ k =>
    intro h
    simp only [List.drop_succ_cons, List.drop_nil] at h
    cases h

/-- **The fresh WAL's records' types**: `Create`'s CRC, metadata and snapshot records. -/
theorem fresh_typ {C : WalCodec} {Mr : WalMarshal} (md : List w8) :
    ∀ x ∈ recsOf C Mr md [], x.typ = crcType ∨ x.typ = metadataType ∨ x.typ = snapshotType := by
  intro x hx
  have hm : (x.typ, x.data) ∈ (recsOf C Mr md []).map (fun r => (r.typ, r.data)) :=
    List.mem_map_of_mem (f := fun r => (r.typ, r.data)) hx
  unfold recsOf at hm
  rw [chainRecs_map] at hm
  simp only [hdrDs, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with h | h | h <;> simp only [Prod.mk.injEq] at h <;> simp [h.1]

/-- **The fresh WAL's one file**: `Create`'s three records' frames, then zeros, the records fitting. -/
theorem fresh_files {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (hz : TailZeros lay) (hH : d.H = []) :
    ∃ n, lay.segs.map segImg = [recFrames C (recsOf C Mr d.metadata []) ++ List.replicate n (0#8)] ∧
      RecsFit C (recsOf C Mr d.metadata []) := by
  obtain ⟨g, n, hg, himg⟩ := fresh_img hab hex hwr hz hH
  have hfit : RecsFit C (recsOf C Mr d.metadata []) := by
    have h := hab.fit
    rw [fresh_cuts_nil hab hH, histM_nil hH] at h
    simpa [segsOf, recsOfSegs_single] using h
  exact ⟨n, by rw [hg, List.map_singleton, himg]; rfl, hfit⟩

end pure

section exitF
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [bufio_sem : _root_.Perennial.bufio.Assumptions]

open Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- **`vse_exit_streams` at a frame boundary, with the stop**: when `P` rules out a failed `Unmarshal`
(`fresh_noGoFail`), the error is the reader's stop's (`stopErr`). -/
theorem vse_exit_streamsF {C : WalCodec} (hC : C.Ok) (d rp : Loc) (IoE : GoInterface → Prop)
    (eof ueof : GoInterface) (fs fsD : List (DecFile GF)) (kD off : Nat) (c : w32) (e : GoInterface)
    (R0 : DecOut) (acc : List WalRec) (hL : VsLoop C R0 acc (fsD.map (·.bs)) off c)
    (hFA : FilesAt C (fsD.map (·.bs)) off c) (hLO : LaterOk C (fsD.map (·.bs)))
    (hkD : fsD = fs.drop kD) (he : e ≠ GoInterface.nil) (P : Prop)
    (hnf : P → ∀ s fs' off' c', ¬ GoFail C (fsD.map (·.bs)) off c s fs' off' c') :
    decPostB C d rp IoE eof ueof fsD off c e ∗ ([∗list] F ∈ fs.take kD, ∃ q, F.S q) ⊢
      ([∗list] F ∈ fs, ∃ q, F.S q) ∗
        (⌜(∃ rest, R0.recs = acc ++ rest ∧ ∀ y ∈ rest.head?, y.typ = 0#64) ∧
            (P → stopErr eof ueof R0.stop e)⌝ ∨ (⌜IoE e⌝ ∗ notUeof e)) := by
  iintro ⟨Hpb, Hleft⟩
  unfold decPostB
  icases Hpb with (⟨%k, Hk, Hm⟩ | ⟨%hio, #Hn, -, %k, %off', %c', Hk, Hdec⟩ |
    ⟨%k, %s, %off', %c', ⟨%hgf, -⟩, -, -, Hdec⟩)
  · generalize hgd : goDecode C (fsD.map (·.bs)) off c = gd
    rcases gd with ⟨r, fs', off', c'⟩ | ⟨sx, fs', off', c'⟩
    · icases Hm with ⟨%hst, -, -⟩
      exact absurd hst.1 he
    · icases Hm with ⟨%hst, -, -, Hdec⟩
      isplitl [Hleft Hk Hdec]
      · iapply vse_streams d IoE eof fs fsD kD k off' c' _ hkD
        iframe
      ileft
      ipureintro
      refine ⟨⟨[], by rw [vsLoop_stop hL hgd, List.append_nil], by simp⟩, fun _ => ?_⟩
      rw [hL.stop, (rdRest_stop hgd).2.1]
      exact hst.1
  · isplitl [Hleft Hk Hdec]
    · iapply vse_streams d IoE eof fs fsD kD k off' c' false hkD
      iframe
    iright
    iframe Hn
    ipureintro; exact hio
  · have htk := goFail_take hC hLO hgf
    ihave Hk : ([∗list] F ∈ fsD.take k, ∃ q, F.S q) $$ []
    · rw [htk]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
    isplitl [Hleft Hk Hdec]
    · iapply vse_streams d IoE eof fs fsD kD k off' c' false hkD
      iframe
    ileft
    ipureintro
    have h0 := filesAt_fail hC hFA hgf
    refine ⟨⟨(rdRest C (fsD.map (·.bs)) off c).recs, hL.recs, ?_⟩, fun hp => absurd hgf (hnf hp _ _ _ _)⟩
    intro y hy
    exact h0 y (by simpa using hy)

end exitF

end WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalEnc WalFs

section ueof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [_root_.Perennial.bufio.Assumptions] [_root_.Perennial.errors.Assumptions]

/-- **`errors.Is(io.ErrUnexpectedEOF, io.ErrUnexpectedEOF)` is `true`** (see the file header). -/
theorem ueof_self (IoE : GoInterface → Prop) (eof ueof : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.io ∗ isPkgInit (PROP := IProp GF) pkg_id.errors ∗
      decEnv (GF := GF) IoE eof ueof ⊢
    □ {{ (True : IProp GF) }}
      (App (App (Val (@! _root_.Perennial.errors.Is)) (Val #ueof)) (Val #ueof))
    {{ (b : Bool), RET #b; ⌜b = true⌝ }} := by
  iintro ⟨#Hio, #Herr, #Hde⟩
  ihave #Hi := _root_.Perennial.io.isInit_access $$ Hio
  icases Hi with ⟨-, -, -, -, -, #HU, -⟩
  iunfold _root_.Perennial.errors.newVar at HU
  icases HU with ⟨%xU, #GU, #SU, -⟩
  iunfold decEnv at Hde
  icases Hde with ⟨-, -, -, -, -, -, #Hueof, -⟩
  icombine GU Hueof gives %hU
  subst hU
  iintro !> %Φ !> - HΦ
  obtain ⟨hp, hleaf, hIs⟩ := EtcdGrove.errorString_leaf xU
  wp_apply +noauto (_root_.Perennial.errors.wp_Is_leaf _ _ hleaf hIs (fun tii h => by cases h; exact hp)
    (_root_.Perennial.errors.treeTyped_pointer _ _ hp)) $$ [$Herr]
  iapply HΦ
  ipureintro; simp

end ueof

end EtcdGrove
end Perennial

end
