/- Lean-first (no Rocq counterpart).
# Lemmas of the WAL decoder's vocabulary (W3a of `notes/wal-fsext-plan.md`)

What the proof of `decoder.decodeRecord` uses of `DecDefs`:
* `fbr_readerStream`: a decoder's `*fileutil.FileBufReader`, converted to `io.Reader`, reads its
  file's bytes as a stream (over `FileBufReader.Read`'s spec), its state the `*bufio.Reader`'s;
* `ownReader_prefix`: what a file's reader has delivered is a prefix of the file's bytes.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.DecDefs
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.FileBufReader__Read
public import Proof.errors.ErrorStringOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open WalEnc

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [bufio_sem : _root_.Perennial.bufio.Assumptions]

/-- A pure consequence, keeping what it was derived from. -/
theorem keep_pure {P : IProp GF} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ ⌜φ⌝ ∗ P :=
  (BI.and_intro h .rfl).trans BI.persistent_and_sep_mp

/-- See the file header. -/
theorem ownReader_prefix (IoE : GoInterface → Prop) (eof : GoInterface) (F : DecFile GF) (b : Loc)
    (E : List w8 → GoInterface → IProp GF) (r : List w8) :
    decFile IoE eof F ∗ bufio.ownReader b F.fr F.S E r ⊢
      ⌜r <+: F.bs⌝ ∗ bufio.ownReader b F.fr F.S E r := by
  refine (keep_pure ?_).trans (BI.sep_mono_right BI.sep_elim_right)
  iintro ⟨#HF, Hb⟩
  iunfold decFile at HF
  icases HF with ⟨-, #Hpre, -⟩
  iunfold bufio.ownReader at Hb
  icases Hb with ⟨-, %v, %bs, -, -, -, HS, -⟩
  ihave %h := Hpre $$ HS
  ipureintro
  exact (List.prefix_append _ _).trans h

/-- See the file header. -/
theorem fbr_readerStream
    (HRead : go_etcd_io.etcd.client.pkg.v3.fileutil.FileBufReader.Read.spec (GF := GF) (hG := hG))
    (IoE : GoInterface → Prop) (eof : GoInterface) (F : DecFile GF) (fbr b : Loc)
    (fi err : GoInterface) :
    (fbr ↦□ go_etcd_io.etcd.client.pkg.v3.fileutil.FileBufReader.mk b fi err : IProp GF) ∗
      decFile IoE eof F ⊢
      io.readerStream ⟨go.GoType.PointerType go_etcd_io.etcd.client.pkg.v3.fileutil.FileBufReader.ty, #fbr⟩
        (bufio.ownReader b F.fr F.S (decRdE F.bs eof IoE)) (decRdE F.bs eof IoE) := by
  iintro ⟨#Hf, #HF⟩
  iunfold decFile at HF
  icases HF with ⟨#Hrs, #Hpre, -, %HFp⟩
  iunfold io.readerStream
  imodintro
  iintro %r %p %xs
  imodintro
  iintro %Φ ⟨%Hrx, Hb, Hp⟩ HΦ
  wp_apply HRead fbr b fi err DFrac.discard F.fr F.S (decRdE F.bs eof IoE) r p xs $$ Hrs
    [] [Hb Hp] as %n %e ⟨%ys, %Hys, #He, Hp, -, Hb⟩
  · imodintro
    iintro %r' HS
    ihave %h := Hpre $$ HS
    ipureintro
    have := h.length_le
    omega
  · iframe
    isplitl []
    · ipureintro; exact Hrx
    iexact Hf
  iapply HΦ
  iexists ys
  iframe He
  iframe
  ipureintro
  exact Hys

theorem decFile_pure (IoE : GoInterface → Prop) (eof : GoInterface) (F : DecFile GF) :
    decFile IoE eof F ⊢
      ⌜F.fr.ty ≠ go.GoType.PointerType _root_.Perennial.bufio.Reader.ty ∧
        F.bs.length + 2 ^ 12 < 2 ^ 62⌝ := by
  iintro HF
  iunfold decFile at HF
  icases HF with ⟨-, -, -, %h⟩
  ipureintro; exact h

/-- A decoder's reader, from its parts (its `FileInfo` taken). -/
theorem ownFbr_intro (fbr b : Loc) (fi : GoInterface) (IoE : GoInterface → Prop) (eof : GoInterface)
    (F : DecFile GF) (r : List w8) :
    (fbr ↦□ go_etcd_io.etcd.client.pkg.v3.fileutil.FileBufReader.mk b fi GoInterface.nil : IProp GF) ∗
      decFile IoE eof F ∗ bufio.ownReader b F.fr F.S (decRdE F.bs eof IoE) r ∗
      fileInfoOk fi F.bs.length ⊢
      ownFbr fbr IoE eof F r := by
  iintro ⟨#Hf, #HF, Hb, #Hfi⟩
  iunfold ownFbr
  iexists b, fi, GoInterface.nil
  iframe
  iframe Hf HF
  isplitl []
  · ipureintro; intro h; exact absurd rfl h
  isplitl []
  · iunfold decAns; ileft; ipureintro; rfl
  isplitl []
  · iunfold ioUeof; ileft; ipureintro; exact .inl rfl
  · iintro -; iexact Hfi

/-- A decoder whose first reader has delivered `r`, the others nothing, from its parts. -/
theorem ownDecoder_intro (d : Loc) (IoE : GoInterface → Prop) (eof : GoInterface) (sl : GoSlice)
    (fbr : Loc) (fbrs : List Loc) (h : GoInterface) (F : DecFile GF) (fs : List (DecFile GF))
    (r : List w8) (off : Nat) (c : w32) (live : Bool) (hoff : off < 2 ^ 62)
    (hlive : live → r = F.bs.take off) :
    sync.isMutex (structFieldRef go_etcd_io.etcd.server.v3.storage.wal.decoder go!"mu" d) (BI.pure True : IProp GF) ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.decoder go!"brs" d ↦ sl ∗
      sl ↦*□ (fbr :: fbrs) ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.decoder go!"lastValidOff" d ↦ W64 off ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.decoder go!"crc" d ↦ h ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.decoder go!"continueOnCrcError" d ↦ false ∗
      ownDecCrc h c ∗ ownFbr fbr IoE eof F r ∗ ownFbrs IoE eof fbrs fs (fs.map (fun _ => [])) ⊢
      ownDecoder d IoE eof (F :: fs) off c live := by
  iintro ⟨#Hmu, Hbrs, #Hsl, Hoff, Hcrc, Hcont, Hdc, Hfbr, Hfbrs⟩
  iunfold ownDecoder
  iexists sl, fbr :: fbrs, h, (r :: fs.map (fun _ => []))
  iframe
  iframe Hmu Hsl
  isplitl [Hfbr Hfbrs]
  · simp only [ownFbrs]
    iframe
  ipureintro
  refine ⟨hoff, fun hl => ?_⟩
  simp [liveRs, hlive hl]

/-- An `errors.New` error variable's error is a well-behaved error (`errOk`). -/
theorem errOk_newVar (X msg : GoString) :
    errors.newVar (GF := GF) X msg ⊢
      ∃ x : Loc, globalAddr X ↦□ interface.mkOk (go.GoType.PointerType errors.errorString.ty) #x ∗
        errOk ⟨go.GoType.PointerType errors.errorString.ty, #x⟩ := by
  iintro H
  iunfold errors.newVar at H
  icases H with ⟨%x, #Hx, #_, #HE⟩
  iexists x
  iframe Hx
  iapply errorString_errOk
  iexact HE

/-- The readers, the files and what they delivered are lists of the same length. -/
theorem ownFbrs_len (IoE : GoInterface → Prop) (eof : GoInterface) :
    ∀ (fbrs : List Loc) (fs : List (DecFile GF)) (rs : List (List w8)),
    ownFbrs IoE eof fbrs fs rs ⊢ ⌜fbrs.length = fs.length ∧ fs.length = rs.length⌝
  | [], [], [] => by iintro -; ipureintro; simp
  | b :: bs, G :: gs, q :: qs => by
    simp only [ownFbrs]
    iintro ⟨-, H⟩
    ihave %h := ownFbrs_len IoE eof bs gs qs $$ H
    ipureintro
    simp [h.1, h.2]
  | [], _ :: _, _ | _ :: _, [], _ | _, [], _ :: _ | _, _ :: _, [] => by
    simp only [ownFbrs]; exact BI.false_elim

end lemmas

/-! ## Pure: the decoder's step by what the reads returned -/

section pure
variable [GooseExts]

/-- What a short `ReadFull` from a file's reader (`decRdErr`) says, when its error is not one of
`IoE`: the reader reached the end of the bytes, and the error is `io.EOF` if nothing came, else
`io.ErrUnexpectedEOF`. -/
theorem readFull_short {bs r ys : List w8} {m : Nat} {eof ueof err : GoInterface}
    {IoE : GoInterface → Prop} (h : io.readFullOk (decRdErr bs eof IoE) eof ueof r ys m err)
    (hio : ¬ IoE eof) (hnil : err ≠ GoInterface.nil) (hnI : ¬ IoE err) :
    ys.length < m ∧ r ++ ys = bs ∧ ((err = eof ∧ ys = []) ∨ (err = ueof ∧ ys ≠ [])) := by
  rcases h with ⟨_, h⟩ | ⟨hlt, e, _, hE, h1, h2⟩
  · exact absurd h hnil
  · by_cases hc : e = eof ∧ ys ≠ []
    · rcases hE with ⟨hr, _⟩ | hI
      · exact ⟨hlt, hr, Or.inr ⟨h1 hc, hc.2⟩⟩
      · exact absurd (hc.1 ▸ hI) hio
    · rw [h2 hc] at hnI ⊢
      rcases hE with ⟨hr, he⟩ | hI
      · refine ⟨hlt, hr, Or.inl ⟨he, ?_⟩⟩
        by_cases hy : ys = []
        · exact hy
        · exact absurd ⟨he, hy⟩ hc
      · exact absurd hI hnI

/-- The errors a `ReadFull` from a file's reader returns. -/
theorem readFull_err_cases {bs r ys : List w8} {m : Nat} {eof ueof err : GoInterface}
    {IoE : GoInterface → Prop} (h : io.readFullOk (decRdErr bs eof IoE) eof ueof r ys m err) :
    err = GoInterface.nil ∨ err = eof ∨ err = ueof ∨ IoE err := by
  rcases h with ⟨_, h⟩ | ⟨_, e, _, hE, h1, h2⟩
  · exact Or.inl h
  · by_cases hc : e = eof ∧ ys ≠ []
    · exact Or.inr (Or.inr (Or.inl (h1 hc)))
    · rw [h2 hc]
      rcases hE with ⟨_, he⟩ | hI
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (Or.inr hI))

/-- What follows the delivered prefix `bs.take off` in `bs`. -/
theorem take_append_prefix {bs ys : List w8} {off : Nat} (hp : bs.take off ++ ys <+: bs)
    (hne : ys ≠ []) : off + ys.length ≤ bs.length ∧ ys <+: bs.drop off := by
  obtain ⟨t, ht⟩ := hp
  have hlen := congrArg List.length ht
  simp only [List.length_append, List.length_take] at hlen
  have hy : 0 < ys.length := List.length_pos_iff.mpr hne
  have hoff : off ≤ bs.length := by omega
  refine ⟨by rw [Nat.min_eq_left hoff] at hlen; omega, ?_⟩
  refine ⟨t, ?_⟩
  conv => rhs; rw [← ht]
  rw [List.append_assoc, List.drop_left' (by simp [Nat.min_eq_left hoff])]

theorem take_append_eq {bs ys : List w8} {off : Nat} (h : bs.take off ++ ys = bs)
    (hne : ys ≠ []) : off + ys.length = bs.length ∧ bs.drop off = ys := by
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_take] at hlen
  have hy : 0 < ys.length := List.length_pos_iff.mpr hne
  have hoff : off ≤ bs.length := by omega
  refine ⟨by rw [Nat.min_eq_left hoff] at hlen; omega, ?_⟩
  conv => lhs; rw [← h]
  rw [List.drop_left' (by simp [Nat.min_eq_left hoff])]

theorem decodeFrameSize_fst_lt (l : w64) : (decodeFrameSize l).1 < 2 ^ 56 := by
  simp only [decodeFrameSize]
  have hm : (~~~(0xff#64 <<< 56) : w64).toNat = 2 ^ 56 - 1 := by decide
  have : (l &&& ~~~(0xff#64 <<< 56)).toNat < 2 ^ 56 := by
    rw [BitVec.toNat_and, hm]
    have := @Nat.and_le_right l.toNat (2 ^ 56 - 1)
    omega
  exact this

theorem decodeFrameSize_snd_lt (l : w64) : (decodeFrameSize l).2 < 8 := by
  simp only [decodeFrameSize]
  split
  · have : ((l >>> 56) &&& 7#64).toNat ≤ 7 := by
      rw [BitVec.toNat_and]; exact Nat.and_le_right
    show ((l >>> 56) &&& 7#64).toNat < 8
    omega
  · omega

/-- The rest of `decRecStep` once the frame's data `data` is read. -/
def decRecData (C : WalCodec) (last : Bool) (off : Nat) (c : w32) (rb pad : Nat)
    (data : List w8) : RecStep :=
  match C.decRec (data.take rb) with
  | none => .stop (.badRec (isTorn last off data)) c
  | some r =>
    if r.typ ≠ crcType then
      if r.crc = C.crc32c c r.data then .accept r (8 + rb + pad) (C.crc32c c r.data)
      else .stop (.crcErr (isTorn last off data)) (C.crc32c c r.data)
    else .accept r (8 + rb + pad) c

theorem decRecStep_end {C : WalCodec} {last : Bool} {bs : List w8} {off : Nat} {c : w32}
    (h : bs.length ≤ off) : decRecStep C last bs off c = .eof := by
  unfold decRecStep
  simp [List.length_drop, show bs.length - off = 0 by omega]

theorem decRecStep_shortLen {C : WalCodec} {last : Bool} {bs : List w8} {off : Nat} {c : w32}
    (h1 : 0 < (bs.drop off).length) (h2 : (bs.drop off).length < 8) :
    decRecStep C last bs off c = .stop .shortLen c := by
  unfold decRecStep
  simp only
  rw [ite_eq_right (by omega), ite_eq_left h2]

theorem decRecStep_zero {C : WalCodec} {last : Bool} {bs : List w8} {off : Nat} {c : w32}
    (h1 : 8 ≤ (bs.drop off).length) (h : leToU64 ((bs.drop off).take 8) = 0#64) :
    decRecStep C last bs off c = .eof := by
  unfold decRecStep
  simp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]

theorem decRecStep_frame {C : WalCodec} {last : Bool} {bs : List w8} {off : Nat} {c : w32}
    (h1 : 8 ≤ (bs.drop off).length) (h : leToU64 ((bs.drop off).take 8) ≠ 0#64) :
    decRecStep C last bs off c =
      let l := leToU64 ((bs.drop off).take 8)
      let rb := (decodeFrameSize l).1
      let pad := (decodeFrameSize l).2
      if bs.length < off + pad + rb then .stop .tooLarge c
      else if (bs.drop off).length < 8 + rb + pad then .stop .shortData c
      else decRecData C last off c rb pad (((bs.drop off).drop 8).take (rb + pad)) := by
  unfold decRecStep decRecData
  simp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h]
  rfl

theorem decFrame_frame {bs : List w8} {off : Nat}
    (h1 : 8 ≤ (bs.drop off).length) (h : leToU64 ((bs.drop off).take 8) ≠ 0#64) :
    decFrame bs off =
      let l := leToU64 ((bs.drop off).take 8)
      let rb := (decodeFrameSize l).1
      let pad := (decodeFrameSize l).2
      if bs.length < off + pad + rb then none
      else if (bs.drop off).length < 8 + rb + pad then none
      else some (((bs.drop off).drop 8).take (rb + pad), rb) := by
  unfold decFrame
  simp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h]

theorem goDecode_eof_next {C : WalCodec} {f : List w8} {fs : List (List w8)} {off : Nat} {c : w32}
    (h : decRecStep C fs.isEmpty f off c = .eof) (hfs : fs ≠ []) :
    goDecode C (f :: fs) off c = goDecode C fs 0 c := by
  rcases fs with _ | ⟨g, gs⟩
  · exact absurd rfl hfs
  · rw [goDecode, h]

theorem goDecode_eof_last {C : WalCodec} {f : List w8} {off : Nat} {c : w32}
    (h : decRecStep C true f off c = .eof) : goDecode C [f] off c = .stop .eof [] off c := by
  rw [goDecode, List.isEmpty_nil, h]

end pure

section post
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [bufio_sem : _root_.Perennial.bufio.Assumptions]

/-- The end of a file that is not the last: `decodeRecord` goes on in the next from offset 0. -/
theorem decPost_cons_eof (C : WalCodec) (d rp : Loc) (IoE : GoInterface → Prop)
    (eof ueof : GoInterface) (F : DecFile GF) (fs : List (DecFile GF)) (off : Nat) (c : w32)
    (err : GoInterface) (h : decRecStep C fs.isEmpty F.bs off c = .eof) (hfs : fs ≠ []) :
    (∃ q, F.S q) ∗ decPostB C d rp IoE eof ueof fs 0 c err ⊢
      decPostB C d rp IoE eof ueof (F :: fs) off c err := by
  have hg : goDecode C ((F :: fs).map (·.bs)) off c = goDecode C (fs.map (·.bs)) 0 c := by
    simp only [List.map_cons]
    exact goDecode_eof_next (by simpa using h) (by simpa using hfs)
  unfold decPostB
  rw [hg]
  iintro ⟨HF, (⟨%k, Hk, H⟩ | H | ⟨%k, %s, %off', %c', %hf, H⟩)⟩
  · ileft
    iexists (k + 1)
    simp only [List.drop_succ_cons, List.take_succ_cons]
    isplitl [HF Hk]
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
      iframe
    iexact H
  · iright; ileft
    icases H with ⟨%hI, #Hn, Hr, %k, %off', %c', Hk, Hd⟩
    isplitl []
    · ipureintro; exact hI
    iframe Hn Hr
    iexists (k + 1), off', c'
    simp only [List.drop_succ_cons, List.take_succ_cons]
    iframe Hd
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    iframe
  · icases H with ⟨Hk, Hd⟩
    iright; iright
    iexists (k + 1), s, off', c'
    simp only [List.drop_succ_cons, List.take_succ_cons]
    iframe Hd
    isplitr
    · ipureintro
      refine ⟨?_, hf.2⟩
      obtain ⟨G, gs, rfl⟩ : ∃ G gs, fs = G :: gs := by
        cases fs with
        | nil => exact absurd rfl hfs
        | cons G gs => exact ⟨G, gs, rfl⟩
      exact GoFail.next (by simpa using h) hf.1
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    iframe

/-- A stop in the first file (`stopUe`: `errors.Is(err, io.ErrUnexpectedEOF)`'s answer there). -/
theorem decPost_stop (C : WalCodec) (d rp : Loc) (IoE : GoInterface → Prop)
    (eof ueof : GoInterface) (F : DecFile GF) (fs : List (DecFile GF)) (off : Nat) (c c' : w32)
    (err : GoInterface) (s : WalStop) (h : decRecStep C fs.isEmpty F.bs off c = .stop s c')
    (herr : stopErr eof ueof s err) :
    stopUe ueof s err ∗ ownRecAny rp ∗ ownDecoder d IoE eof (F :: fs) off c' (decide (s = .eof)) ⊢
      decPostB C d rp IoE eof ueof (F :: fs) off c err := by
  have hg : goDecode C ((F :: fs).map (·.bs)) off c = .stop s ((F :: fs).map (·.bs)) off c' := by
    have h' : decRecStep C (fs.map (·.bs)).isEmpty F.bs off c = .stop s c' := by simpa using h
    simp only [List.map_cons]; unfold goDecode; rw [h']
  unfold decPostB
  rw [hg]
  iintro ⟨#Hu, Hr, Hd⟩
  ileft
  iexists 0
  simp only [List.drop_zero, List.take_zero]
  isplitl []
  · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
  iframe
  iframe Hu
  ipureintro
  exact ⟨herr, trivial⟩

/-- `stopUe` at a stop whose error wraps `io.ErrUnexpectedEOF`: `ueTrue`. -/
theorem stopUe_of_ueTrue (ueof : GoInterface) (s : WalStop) (err : GoInterface)
    (h : s = .tooLarge ∨ s = .crcErr true) : ueTrue (GF := GF) err ueof ⊢ stopUe ueof s err := by
  rcases h with rfl | rfl <;> (simp only [stopUe]; iintro H; iexact H)

/-- `stopUe` at a stop whose error does not wrap `io.ErrUnexpectedEOF`: nothing. -/
theorem stopUe_of_ne (ueof : GoInterface) (s : WalStop) (err : GoInterface) (h1 : s ≠ .tooLarge)
    (h2 : s ≠ .crcErr true) : ⊢ stopUe (GF := GF) ueof s err := by
  unfold stopUe
  split
  · exact absurd rfl h1
  · exact absurd rfl h2
  · iempintro

/-- A record accepted in the first file. -/
theorem decPost_accept (C : WalCodec) (d rp : Loc) (IoE : GoInterface → Prop)
    (eof ueof : GoInterface) (F : DecFile GF) (fs : List (DecFile GF)) (off : Nat) (c c' : w32)
    (r : WalRec) (len : Nat) (h : decRecStep C fs.isEmpty F.bs off c = .accept r len c') :
    ownRec rp r ∗ ownDecoder d IoE eof (F :: fs) (off + len) c' true ⊢
      decPostB C d rp IoE eof ueof (F :: fs) off c GoInterface.nil := by
  have hg : goDecode C ((F :: fs).map (·.bs)) off c = .ok r ((F :: fs).map (·.bs)) (off + len) c' := by
    have h' : decRecStep C (fs.map (·.bs)).isEmpty F.bs off c = .accept r len c' := by simpa using h
    simp only [List.map_cons]; unfold goDecode; rw [h']
  unfold decPostB
  rw [hg]
  iintro ⟨Hr, Hd⟩
  ileft
  iexists 0
  simp only [List.drop_zero, List.take_zero]
  isplitl []
  · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
  iframe
  ipureintro
  exact ⟨trivial, trivial⟩

/-- An I/O error's `ioUeof` is `notUeof`. -/
theorem ioUeof_io (IoE : GoInterface → Prop) (e : GoInterface) (h : IoE e) (hn : e ≠ GoInterface.nil) :
    ioUeof (GF := GF) IoE e ⊢ notUeof e := by
  iintro H
  iunfold ioUeof at H
  icases H with (%h' | #H)
  · rcases h' with h' | h'
    · exact absurd h' hn
    · exact absurd h h'
  · iexact H

/-- An I/O error. -/
theorem decPost_ioe (C : WalCodec) (d rp : Loc) (IoE : GoInterface → Prop)
    (eof ueof : GoInterface) (fs : List (DecFile GF)) (off off' : Nat) (c c' : w32)
    (err : GoInterface) (hI : IoE err) :
    notUeof err ∗ ownRecAny rp ∗ ownDecoder d IoE eof fs off' c' false ⊢
      decPostB C d rp IoE eof ueof fs off c err := by
  iintro ⟨#Hn, Hr, Hd⟩
  unfold decPostB
  iright; ileft
  isplitl []
  · ipureintro; exact hI
  iframe Hn Hr
  iexists 0, off', c'
  simp only [List.take_zero, List.drop_zero]
  iframe Hd
  iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro

/-- A blank record is a record. -/
theorem blank_ownRecAny (l : Loc) : (pbRecordC (GF := GF)).data.blank l ⊢ ownRecAny l := by
  rw [pbRecordC_blank]
  unfold ownRecAny
  iintro H
  iexists _
  iexact H

/-- A failed `proto.Unmarshal` in the first file. -/
theorem decPost_fail (C : WalCodec) (d rp : Loc) (IoE : GoInterface → Prop)
    (eof ueof : GoInterface) (F : DecFile GF) (fs : List (DecFile GF)) (off : Nat) (c : w32)
    (err : GoInterface) (s : WalStop) (h : RecFail C fs.isEmpty F.bs off s)
    (herr : stopErr eof ueof s err) :
    ownDecoder d IoE eof (F :: fs) off c false ⊢ decPostB C d rp IoE eof ueof (F :: fs) off c err := by
  iintro Hd
  unfold decPostB
  iright; iright
  iexists 0, s, off, c
  simp only [List.drop_zero, List.take_zero]
  iframe
  isplitr
  · ipureintro
    refine ⟨?_, herr⟩
    simp only [List.map_cons]
    exact GoFail.here (by simpa using h)
  iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro

/-! ### The answer of `errors.Is(err, io.EOF)` (`decAns`) -/

/-- `decPost` from its body and the answers. -/
theorem decPost_mk (C : WalCodec) (d rp : Loc) (IoE : GoInterface → Prop)
    (eof ueof : GoInterface) (fs : List (DecFile GF)) (off : Nat) (c : w32) (err : GoInterface) :
    decUe err ∗ decAns eof err ∗ decPostB C d rp IoE eof ueof fs off c err ⊢
      decPost C d rp IoE eof ueof fs off c err := by
  unfold decPost
  iintro ⟨#Hu, #Ha, H⟩
  iframe
  iframe Ha Hu

/-- `nil`'s answer. -/
theorem decAns_nil (eof : GoInterface) : ⊢ decAns (GF := GF) eof GoInterface.nil := by
  unfold decAns
  ileft
  ipureintro
  rfl

/-- The answer on `nil`, `io.EOF` and `io.ErrUnexpectedEOF` (`isEofOk`). -/
theorem decAns_of_eofOk (IoE : GoInterface → Prop) (eof ueof e : GoInterface)
    (h : e = GoInterface.nil ∨ e = eof ∨ e = ueof) :
    isEofOk IoE eof ueof ⊢ decAns (GF := GF) eof e := by
  unfold isEofOk decAns isEofAns
  iintro ⟨-, #H⟩
  iright
  ihave #H2 := H $$ %e %h
  imodintro
  iexact H2

/-- The answer on an error that is not `io.EOF` (`errIsNot`). -/
theorem decAns_of_not (e eof : GoInterface) : errIsNot e eof ⊢ decAns (GF := GF) eof e := by
  unfold errIsNot decAns isEofAns
  iintro ⟨%hne, #H⟩
  iright
  imodintro
  imodintro
  iintro %Φ - HΦ
  wp_apply H
  rw [show false = decide (e = eof) from (decide_eq_false hne).symm]
  iapply HΦ
  ipureintro
  rfl

/-- `io.ErrUnexpectedEOF` is not `io.EOF` (`isEofOk`). -/
theorem errIsNot_ueof (IoE : GoInterface → Prop) (eof ueof : GoInterface) :
    isEofOk IoE eof ueof ⊢ errIsNot (GF := GF) ueof eof := by
  unfold isEofOk errIsNot
  iintro ⟨%hne, #H⟩
  isplitr
  · ipureintro; exact fun h => hne.1 h.symm
  ihave #H2 := H $$ %ueof %(Or.inr (Or.inr rfl))
  imodintro
  imodintro
  iintro %Φ - HΦ
  wp_apply H2 as %b %hb
  rw [hb, decide_eq_false (fun h => hne.1 h.symm)]
  iapply HΦ
  itrivial

/-- An answer is a `decAns`. -/
theorem decAns_of_ans (e eof : GoInterface) : isEofAns e eof ⊢ decAns (GF := GF) eof e := by
  unfold decAns
  iintro #H
  iright
  iexact H

/-- **What a `ReadFull` from a file's reader returns** (`io.readFullRes` over `decRdE`): its pure
shadow over `decRdErr`, and `errors.Is(err, io.EOF)`'s answer on the error (from `isEofOk` on `nil`
and `io.ErrUnexpectedEOF`, from the reader's evidence on the reader's error). -/
theorem readFull_ans (IoE : GoInterface → Prop) (eof ueof : GoInterface) (bs r ys : List w8)
    (m : Nat) (err : GoInterface) :
    isEofOk IoE eof ueof ∗ io.readFullRes (decRdE bs eof IoE) eof ueof r ys m err ⊢
      ⌜io.readFullOk (decRdErr bs eof IoE) eof ueof r ys m err⌝ ∗ isEofAns (GF := GF) err eof ∗
        ioUeof IoE err := by
  iintro ⟨#Hok, #Hrf⟩
  ihave %h := (io.readFullRes_pure (P := decRdErr bs eof IoE) (fun r e => by
    unfold decRdE; iintro ⟨%h, -⟩; ipureintro; exact h)) $$ Hrf
  isplitl []
  · ipureintro; exact h
  iunfold isEofOk at Hok
  icases Hok with ⟨%hne, #Hq⟩
  iunfold io.readFullRes at Hrf
  icases Hrf with (%h1 | ⟨%e, %h1, #HE⟩)
  · ihave #H2 := Hq $$ %err %(Or.inl h1.2)
    isplitl []
    · iunfold isEofAns
      imodintro
      iexact H2
    iunfold ioUeof; ileft; ipureintro; exact .inl h1.2
  · by_cases hc : e = eof ∧ ys ≠ []
    · ihave #H2 := Hq $$ %err %(Or.inr (Or.inr (h1.2.2.1 hc)))
      isplitl []
      · iunfold isEofAns
        imodintro
        iexact H2
      iunfold ioUeof; ileft; ipureintro; exact .inr (h1.2.2.1 hc ▸ hne.2.2)
    · rw [h1.2.2.2 hc]
      iunfold decRdE at HE
      icases HE with ⟨-, #HA, #HU⟩
      iframe HA HU

/-- `errIsNot`'s pure part. -/
theorem errIsNot_ne (e t : GoInterface) : errIsNot (GF := GF) e t ⊢ ⌜e ≠ t⌝ := by
  unfold errIsNot
  iintro ⟨%h, -⟩
  ipureintro
  exact h

end post

end WalFs
end EtcdGrove
end Perennial
