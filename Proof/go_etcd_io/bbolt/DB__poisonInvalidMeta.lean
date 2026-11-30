/-
The proof of `Spec/go_etcd_io/bbolt/DB__poisonInvalidMeta.lean` (T1b, the fork's c7bf5a9): the two
meta pages read into fresh buffers and validated (`Page.Meta`, `Meta.Validate` over the buffer's
typed view, as `Open/PageSize`'s `getPageSizeFromFirstMeta`); if exactly one validates, the other
buffer's meta checksum set to the complement of its sum (`Meta.Sum64`, `Meta.SetChecksum`) and the
buffer written back at its slot by `db.ops.writeAt` (`os.File.WriteAt.spec`).
-/
module

public import Spec.go_etcd_io.bbolt.DB__poisonInvalidMeta
public import Spec.go_etcd_io.bbolt.DB__pageInBuffer
public import Spec.go_etcd_io.bbolt.internal.common.Page__Meta
public import Spec.go_etcd_io.bbolt.internal.common.Meta__Validate
public import Spec.go_etcd_io.bbolt.internal.common.Meta__Sum64
public import Spec.go_etcd_io.bbolt.internal.common.Meta__SetChecksum
public import Proof.go_etcd_io.bbolt.internal.common.Lemmas.Layout
public import Proof.go_etcd_io.bbolt.internal.common.Lemmas.Bytes
public import Perennial.Proof.io

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

/-- A list padded to `n` with `z`, its first pad set to `v`. -/
theorem pad_set {A : Type} (l : List A) (z v : A) (n k : Nat) (hl : l.length = k) (h : k < n) :
    (l ++ List.replicate (n - k) z).set k v = (l ++ [v]) ++ List.replicate (n - (k + 1)) z := by
  subst hl
  obtain ⟨r, hr⟩ : ∃ r, n - l.length = r + 1 := ⟨n - l.length - 1, by omega⟩
  rw [hr, show n - (l.length + 1) = r by omega, List.set_append_right _ _ (Nat.le_refl _),
    Nat.sub_self, List.replicate_succ, List.set_cons_zero, List.append_assoc, List.singleton_append]

set_option hygiene false in
/-- The loop's last statement, `valid[i] = b` (`hb`: `b` is whether slot `k` validates), and the
loop invariant at `k + 1`. -/
macro "poison_store_valid" b:term:max hb:term:max : tactic => `(tactic| (
  rw [hkZ, ite_eq_left_of_eq_true _ _
    (eq_true (⟨by omega, by omega⟩ : (0 : Int) ≤ k ∧ (k : Int) < 2))]
  icases array_acc valid_ptr (k : Int) (DFrac.own 1) 2
    (array.mk 2 ((List.range k).map (fun j =>
        decide (metaValid (metaOf (bytesAt X (4096 * j) 4096)))) ++
      List.replicate (2 - k) false) : GoArray Bool 2) false (by omega) hlookv $$ valid
    with ⟨Hv, Hvback⟩
  try wp_auto
  ihave valid := Hvback $$ %($b) [Hv]
  · iexact Hv
  wp_for_post
  iframe
  iexists k + 1, sls ++ [sl]
  simp only [named]
  rw [show W64 ((k + 1 : Nat) : Int) = W64 (k : Int) + W64 1 by word]
  iframe i Hps Hf Hfo Hfd Hxs
  isplitr
  · ipureintro; exact ⟨by omega, by simp [hsl]⟩
  isplitl [bufs]
  · rw [Int.toNat_natCast, pad_set sls _ _ 2 k hsl (by omega)] at *
    iexact bufs
  isplitl [valid]
  · rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ← ($hb),
      ← pad_set _ _ _ 2 k (by simp) (by omega)]
    rw [Int.toNat_natCast] at *
    iexact valid
  iapply BigSepL.bigSepL_snoc.2
  iframe Hsls
  rw [hsl]
  iexact Hsl))

section lemmas
variable [GooseExts]

/-- **A `pwrite` that wrote all of `data`** (as `DB__init.pwOut_full`, a lemma of a proof module):
the range's bytes are `data`. -/
theorem poison_pwOut_full {m : OsMeta} {off : Nat} {data : List w8} {xs ys : List ByteG}
    (h : os.PwOut m off data data.length xs ys) (h0 : 0 < data.length) :
    ys.length = data.length ∧ ys.map Prod.fst = data := by
  obtain ⟨hl, hv⟩ := h
  have hl' : ys.length = data.length := by
    rw [hl]; unfold pwSize; simp only [show ¬ data.length = 0 by omega, ↓reduceIte]; omega
  refine ⟨hl', ?_⟩
  apply List.ext_getElem (by simp [hl'])
  intro i h1 h2
  simp only [List.getElem_map]
  rw [(hv i (by simpa using h1)).1]
  have hi : i < data.length := by simpa [hl'] using h1
  simp only [pwByte, show off + i < off + data.length by omega, ↓reduceIte, Nat.add_sub_cancel_left,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

omit [GooseExts] in
/-- A list cut around a page at `a`. -/
theorem take_drop_page {α : Type} (xs : List α) (a : Nat) :
    xs.take a ++ ((xs.drop a).take 4096 ++ xs.drop (a + 4096)) = xs := by
  have e : xs.drop (a + 4096) = (xs.drop a).drop 4096 := by rw [List.drop_drop]
  rw [e, List.take_append_drop, List.take_append_drop]

/-- The bytes `poisonInvalidMeta` leaves around a written slot at `a`, as `poisonAt`. -/
theorem poison_bytes (X Y : List w8) (j a : Nat) (ha : a = 4096 * j) (hj : a + 4096 ≤ X.length)
    (hY : Y = poisonImg (bytesAt X a 4096)) :
    X.take a ++ (Y ++ X.drop (a + 4096)) = poisonAt X j := by
  subst ha
  unfold poisonAt replaceBytes
  rw [poisonImg_slot_length X j hj, ← hY, List.append_assoc]

end lemmas

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

omit go_gctx sem in
/-- A file's page-cache bytes, cut in two (as `DB__init.osBytes_app`). -/
theorem poison_osBytes_app (i : Ino) (off : Nat) (dq : DFrac) (xs ys : List ByteG) :
    osBytes (GF := GF) i off dq (xs ++ ys) ⊣⊢
      osBytes (GF := GF) i off dq xs ∗ osBytes (GF := GF) i (off + xs.length) dq ys := by
  unfold osBytes; exact bytesG_append _ _ _ _ _ _

omit go_gctx sem in
/-- A file's bytes from 0, cut around a page at `a`. -/
theorem poison_osBytes_3 (i : Ino) (dq : DFrac) (A B D : List ByteG) (a : Nat) (hA : A.length = a)
    (hB : B.length = 4096) :
    osBytes (GF := GF) i 0 dq (A ++ (B ++ D)) ⊣⊢
      osBytes (GF := GF) i 0 dq A ∗ osBytes (GF := GF) i a dq B ∗
        osBytes (GF := GF) i (a + 4096) dq D := by
  have h1 := poison_osBytes_app (GF := GF) i 0 dq A (B ++ D)
  have h2 := poison_osBytes_app (GF := GF) i (0 + A.length) dq B D
  rw [hA, Nat.zero_add] at h1 h2
  rw [hB] at h2
  refine h1.trans ⟨?_, ?_⟩
  · iintro ⟨HA, HBD⟩
    icases h2.1 $$ HBD with ⟨HB, HD⟩
    iframe
  · iintro ⟨HA, HB, HD⟩
    iframe HA
    iapply h2.2
    iframe

end proof

set_option hygiene false in
/-- The poisoning of slot `jn` (at byte `a`, its buffer `s` held as `Hs`, loaded through the
persistent element `Hbj`): `pageInBuffer`, `Meta`, `Sum64`, `SetChecksum` over the buffer's typed
view, the write at `a`, and `poisonInvalidMeta`'s post (`hpf`: the file it leaves is
`poisonAt X jn`). -/
macro "poison_write" jn:term:max a:term:max s:term:max : tactic => `(tactic| (
  have hbl : (bytesAt X $a 4096).length = 4096 := bytesAt_slot_length X $jn (by omega)
  have hpl : (poisonImg (bytesAt X $a 4096)).length = 4096 := by
    rw [poisonImg_length _ (by rw [hbl]; omega), hbl]
  ihave %Hp := ownSlice_ptr_pos _ _ _ (by intro h; rw [h] at hbl; simp at hbl) $$ Hs
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have hslen : ($s).len.toNat = 4096 := by
    have h1 := Hlen.1; have h2 := Hlen.2
    rw [hbl] at h1; simp only [sint.nat] at h1
    word
  wp_apply hPIB db $s (W64 0) dqp (by simp [hslen]) (by simp [hslen]) Hp $$ [Hps] as Hps
  · iframe
  icases ownSlice_bytes_acc go.uint8 (.scalar _ _ .isPlainScalar_uint8) _ _ _ Hp $$ Hs
    with ⟨Hbs, Hback⟩
  rw [flatMap_encode_w8]
  icases persistent_entails_left (internal.common.bytesPointsto_in_bounds _ _ _
    (by intro h; rw [h] at hbl; simp at hbl)) $$ Hbs with ⟨Hbs, %Hib⟩
  simp only [hbl] at Hib
  wp_apply hMeta (($s).ptr +ₗ ((0 : Nat) : Int)) (by simpa [Loc.add] using Hp)
    (by simp [Loc.add]; omega)
  try wp_auto
  have e16 : ($s).ptr +ₗ ((0 : Nat) : Int) +ₗ 16 = ($s).ptr +ₗ ((16 : Nat) : Int) := by
    simp [Loc.add]
  rw [e16]
  icases bytesPointsto_view (V := Meta) ($s).ptr (DFrac.own 1) _ 16 (by rw [hbl]; omega) Hp $$ Hbs
    with ⟨HM, HMb⟩
  wp_apply hSum _ _ _ (by simp [Loc.add]; omega) $$ [HM] as HM
  · iframe
  try wp_auto
  wp_apply hSetC $$ [HM] as HM
  · iframe
  try wp_auto
  have hdm : (decode (List.take 64 (List.drop 16 (bytesAt X $a 4096))) : Meta) =
      metaOf (bytesAt X $a 4096) := rfl
  rw [hdm]
  ihave Hbs := HMb $$ %({ metaOf (bytesAt X $a 4096) with
    checksum' := ~~~ metaSum (metaOf (bytesAt X $a 4096)) } : Meta) [HM]
  · iexact HM
  rw [show replaceBytes (bytesAt X $a 4096) 16 (encode ({ metaOf (bytesAt X $a 4096) with
    checksum' := ~~~ metaSum (metaOf (bytesAt X $a 4096)) } : Meta)) =
      poisonImg (bytesAt X $a 4096) from rfl]
  ihave Hs := Hback $$ %(poisonImg (bytesAt X $a 4096))
    %(by rw [poisonImg_length _ (by rw [hbl]; omega)]) [Hbs]
  · rw [flatMap_encode_w8]; iexact Hbs
  try wp_auto
  -- the write
  rw [show W64 ($jn : Int) * W64 4096 = W64 ($a : Int) by word]
  have hoff : (W64 ($a : Int)).toNat = $a := by word
  have hoffI : 0 ≤ (W64 ($a : Int)).toInt := by word
  ihave Hxs : osBytes p.ino 0 (DFrac.own 1)
      (xs.take $a ++ ((xs.drop $a).take 4096 ++ xs.drop ($a + 4096))) $$ [Hxs]
  · rw [take_drop_page]; iexact Hxs
  icases (poison_osBytes_3 p.ino (DFrac.own 1) _ _ _ $a (by simp only [List.length_take]; omega)
      (by simp only [List.length_take, List.length_drop]; omega)).1
    $$ Hxs with ⟨HA, HB, HD⟩
  wp_apply hWriteAt f fd p.path (DFrac.own 1) $s (poisonImg (bytesAt X $a 4096)) (DFrac.own 1)
    (W64 ($a : Int)) (DFrac.own 1) (dbFd p.ino) m ((xs.drop $a).take 4096) rfl
    hoffI (by rw [hoff]; omega) (by rw [hpl, hoff]; omega) (by rw [hpl]; decide)
    (by rw [hpl]; decide) (by rw [hpl, hoff]; simp; omega)
    $$ [Hfo Hs Hfd Hm HB] as %n %err ⟨Hfo, Hs, Hfd, %j', %ys, %Hj, Hm, Hys, Hc, Herr⟩
  · iframe #
    rw [hoff]
    iframe Hfo Hs Hfd Hm HB
    rw [hmaps]; unfold mcellsAny; iapply BigSepM.bigSepM_empty.2; iempintro
  rw [hoff] at Hj
  obtain ⟨hjle, hysp, -, hres⟩ := Hj
  cases err with
  | ok ei =>
    -- the write failed: returned
    have hfs : ¬ FsNoErr := by
      rcases hres with ⟨-, -, h⟩ | ⟨-, -, h⟩
      · cases h
      · exact h.resolve_right (by
          first | (unfold maxBytes; omega) | (rw [hpl]; unfold maxBytes; omega))
    simp only [fmtErrorOkOrNil]
    try wp_auto
    iapply HΦ
    iframe Hf Hps Hwa Hfo Hfd
    iright
    isplitr
    · ipureintro; exact ⟨(fun h => nomatch h), hfs⟩
    iframe Herr
    iexists _; iexact Hm
  | nil =>
    have hj : j' = (poisonImg (bytesAt X $a 4096)).length := by
      rcases hres with ⟨h1, -, -⟩ | ⟨-, h2⟩
      · exact h1
      · exact absurd rfl h2.1
    subst hj
    obtain ⟨hysl, hysv⟩ := poison_pwOut_full hysp (by rw [hpl]; decide)
    rw [hpl] at hysl
    try wp_auto
    iapply HΦ
    iframe Hf Hps Hwa Hfo Hfd
    ileft
    isplitr
    · ipureintro; rfl
    iexists _, xs.take $a ++ (ys ++ xs.drop ($a + 4096))
    iframe Hm
    isplitl [HA Hys HD]
    · iapply (poison_osBytes_3 p.ino (DFrac.own 1) _ _ _ $a (by simp only [List.length_take]; omega) hysl).2
      iframe
    ipureintro
    refine ⟨by simp only [pwPost, announce_maps]; exact hmaps, ?_, ?_, ?_⟩
    · simp only [pwPost, pwSize, List.length_append, List.length_take, List.length_drop, hysl, hpl, hoff]
      split <;> omega
    · simp only [pwPost, pwSize, hpl, hoff]
      split <;> omega
    · rw [hpf, List.map_append, List.map_append, List.map_take, List.map_drop, hX]
      exact poison_bytes X _ $jn $a rfl (by omega) hysv))

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

set_option maxRecDepth 20000 in
theorem DB.poisonInvalidMeta.wp_proof
    (hRead : os.File.ReadAt.specRacyLt (GF := GF) (hG := hG))
    (hPIB : DB.pageInBuffer.spec_own (GF := GF) (hG := hG))
    (hMeta : internal.common.Page.Meta.spec (GF := GF) (hG := hG))
    (hValidate : internal.common.Meta.Validate.spec (GF := GF) (hG := hG))
    (hSum : internal.common.Meta.Sum64.spec (GF := GF) (hG := hG))
    (hSetC : internal.common.Meta.SetChecksum.spec (GF := GF) (hG := hG))
    (hWriteAt : os.File.WriteAt.spec (GF := GF) (hG := hG)) :
    DB.poisonInvalidMeta.spec (GF := GF) (hG := hG) := by
  intro db f fd p dqf dqp dqw m xs hx8 hxl hsz hmaps
  wp_start as ⟨#Hos, Hf, Hps, Hwa, Hfo, Hfd, Hm, Hxs⟩
  ihave #Hio : (isPkgInit (PROP := IProp GF) pkg_id.io) $$ []
  · iPkgInit
  ihave #Hn := io.eof_of_init $$ Hio
  isimp only [_root_.Perennial.errors.newVar] at Hn
  icases Hn with ⟨%eofl, #Heof, -⟩
  ihave #Hpkc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt.internal.common $$ []
  · iPkgInit
  wp_auto
  rw [fileOwn_eq]
  have hXl : (xs.map Prod.fst).length = xs.length := by simp
  generalize hX : xs.map Prod.fst = X at hXl ⊢
  -- the two meta pages read and validated
  ihave IH : (∃ (k : Nat) (sls : List GoSlice),
      "i" ∷ i_ptr ↦ W64 (k : Int) ∗
      "%Hk" ∷ ⌜k ≤ 2 ∧ sls.length = k⌝ ∗
      "bufs" ∷ bufs_ptr ↦ (array.mk 2 (sls ++ List.replicate (2 - k) (zero_val GoSlice)) :
        GoArray GoSlice 2) ∗
      "valid" ∷ valid_ptr ↦ (array.mk 2 ((List.range k).map (fun j =>
          decide (metaValid (metaOf (bytesAt X (4096 * j) 4096)))) ++
        List.replicate (2 - k) false) : GoArray Bool 2) ∗
      "Hsls" ∷ ([∗list] j ↦ s ∈ sls, s ↦* bytesAt X (4096 * j) 4096) ∗
      "Hps" ∷ db.[DB, go!"pageSize"] ↦{dqp} W64 4096 ∗ "Hf" ∷ db.[DB, go!"file"] ↦{dqf} f ∗
      "Hfo" ∷ os.ownFile f fd p.path (DFrac.own 1) ∗ "Hfd" ∷ osFd fd (DFrac.own 1) (dbFd p.ino) ∗
      "Hxs" ∷ osBytes p.ino 0 (DFrac.own 1) xs : IProp GF) $$ [i bufs valid Hps Hf Hfo Hfd Hxs]
  · iexists 0, []
    simp only [named]
    iframe i Hps Hf Hfo Hfd Hxs
    isplitr
    · ipureintro; exact ⟨by omega, rfl⟩
    isplitl [bufs]
    · rw [show (zero_val (GoArray GoSlice 2) : GoArray GoSlice 2) =
        array.mk 2 ([] ++ List.replicate (2 - 0) (zero_val GoSlice)) from rfl]
      iexact bufs
    isplitl [valid]
    · rw [show (zero_val (GoArray Bool 2) : GoArray Bool 2) =
        array.mk 2 ((List.range 0).map (fun j =>
          decide (metaValid (metaOf (bytesAt X (4096 * j) 4096)))) ++
          List.replicate (2 - 0) false) from rfl]
      iexact valid
    iapply BigSepL.bigSepL_nil.2; iempintro
  wp_for IH
  wp_if_destruct
  · have hk2 : k < 2 := by word
    try wp_auto
    wp_apply wp_slice_make2 (V := w8) (W64 4096) as %sl ⟨Hsl, -⟩
    · ipureintro; decide
    try rw [show sint.nat (W64 4096) = 4096 from rfl]
    try wp_auto
    obtain ⟨hk, hsl⟩ := Hk
    have hkZ : sint.Z (W64 (k : Int)) = (k : Int) := by word
    have hoff : (W64 (k : Int) * W64 4096).toNat = 4096 * k := by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
    have hoffI : 0 ≤ (W64 (k : Int) * W64 4096).toInt := by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> decide
    wp_apply os.File.ReadAt.wp_heldW hRead f fd p.path (DFrac.own 1) sl
      (List.replicate 4096 (zero_val w8)) (W64 (k : Int) * W64 4096) (DFrac.own 1) (DFrac.own 1)
      (dbFd p.ino) xs _ rfl hoffI (by rw [List.length_replicate]; decide)
      (by rw [List.length_replicate, hoff]; omega) (by omega) $$ [Hfo Hsl Hfd Hxs] as %n %err
      ⟨Hfo, Hfd, Hxs, %vs', Hsl, %hr, #Hek⟩
    · iframe; iframe #
    rw [List.length_replicate, hoff, hX] at hr
    rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨pe, rfl, hne⟩
    rotate_left
    · -- a read error: returned
      have hty : (go.GoType.PointerType io.fs.PathError.ty = go.GoType.PointerType
          _root_.Perennial.errors.errorString.ty) = False := by
        apply propext; constructor
        · intro h; unfold io.fs.PathError.ty _root_.Perennial.errors.errorString.ty at h; simp at h
        · intro h; exact h.elim
      wp_auto
      iapply wp_for_post_return
      wp_auto
      iapply HΦ
      iframe Hf Hps Hwa Hfo Hfd
      iright
      isplitr
      · ipureintro; exact ⟨(fun h => by cases h), hne⟩
      isplitl []
      · iapply fmtErrorOkOrNil_ne (interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe)
          (by intro h; cases h) $$ Hek
      iexists m; iexact Hm
    wp_auto
    rw [show List.take 4096 (List.drop (4096 * k) X) = bytesAt X (4096 * k) 4096 from rfl]
    have hbl : (bytesAt X (4096 * k) 4096).length = 4096 := bytesAt_slot_length X k (by omega)
    -- `bufs[i] = buf`
    have hlook : (sls ++ List.replicate (2 - k) (zero_val GoSlice))[((k : Int)).toNat]? =
        some (zero_val GoSlice) := by
      rw [Int.toNat_natCast, List.getElem?_append_right (by omega), hsl, Nat.sub_self,
        List.getElem?_replicate, if_pos (by omega)]
    rw [hkZ, ite_eq_left_of_eq_true _ _ (eq_true (⟨by omega, by omega⟩ : (0 : Int) ≤ k ∧ (k : Int) < 2))]
    icases array_acc bufs_ptr (k : Int) (DFrac.own 1) 2
      (array.mk 2 (sls ++ List.replicate (2 - k) (zero_val GoSlice)) : GoArray GoSlice 2)
      (zero_val GoSlice) (by omega) hlook $$ bufs with ⟨Hb, Hbback⟩
    wp_auto
    ihave bufs := Hbback $$ %sl [Hb]
    · iexact Hb
    -- `valid[i] = db.pageInBuffer(buf, 0).Meta().Validate() == nil`
    ihave %Hp := ownSlice_ptr_pos _ _ _ (by intro h; rw [h] at hbl; simp at hbl) $$ Hsl
    ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
    have hslen : sl.len.toNat = 4096 := by
      have h1 := Hlen.1; have h2 := Hlen.2
      rw [hbl] at h1; simp only [sint.nat] at h1
      word
    wp_apply hPIB db sl (W64 0) dqp (by simp [hslen]) (by simp [hslen]) Hp $$ [Hps] as Hps
    · iframe
    icases ownSlice_bytes_acc go.uint8 (.scalar _ _ .isPlainScalar_uint8) _ _ _ Hp $$ Hsl
      with ⟨Hbs, Hback⟩
    rw [flatMap_encode_w8]
    icases persistent_entails_left (internal.common.bytesPointsto_in_bounds _ _ _
      (by intro h; rw [h] at hbl; simp at hbl)) $$ Hbs with ⟨Hbs, %Hib⟩
    simp only [hbl] at Hib
    wp_apply hMeta (sl.ptr +ₗ ((0 : Nat) : Int)) (by simpa [Loc.add] using Hp)
      (by simp [Loc.add]; omega)
    try wp_auto
    have e16 : sl.ptr +ₗ ((0 : Nat) : Int) +ₗ 16 = sl.ptr +ₗ ((16 : Nat) : Int) := by
      simp [Loc.add]
    rw [e16]
    icases bytesPointsto_view_read (V := Meta) sl.ptr (DFrac.own 1) _ 16 _ rfl
      (by rw [hbl]; omega) Hp $$ Hbs with ⟨HM, HMb⟩
    wp_apply hValidate _ _ _ (by simp [Loc.add]; omega) $$ [HM] as %e1 ⟨HM, %He1⟩
    · iframe
    ihave Hbs := HMb $$ HM
    ihave Hsl := Hback $$ %(bytesAt X (4096 * k) 4096) %rfl [Hbs]
    · rw [flatMap_encode_w8]; iexact Hbs
    have hmeta : (decode ((bytesAt X (4096 * k) 4096).drop 16 |>.take 64) : Meta) =
        metaOf (bytesAt X (4096 * k) 4096) := rfl
    rw [hmeta] at He1
    have hlookv : ((List.range k).map (fun j =>
        decide (metaValid (metaOf (bytesAt X (4096 * j) 4096)))) ++
        List.replicate (2 - k) false)[((k : Int)).toNat]? = some false := by
      rw [Int.toNat_natCast, List.getElem?_append_right (by simp), List.length_map,
        List.length_range, Nat.sub_self, List.getElem?_replicate, if_pos (by omega)]
    cases e1 with
    | nil =>
      try wp_auto
      poison_store_valid true (decide_eq_true (He1.1 rfl)).symm
    | ok ei =>
      try wp_auto
      poison_store_valid false (decide_eq_false (fun h => nomatch He1.2 h)).symm
  · -- both pages read: `sls` their buffers, `valid` whether each validates
    obtain ⟨hk, hsl⟩ := Hk
    have hk2 : k = 2 := by have : ¬ k < 2 := by word
                           omega
    subst hk2
    obtain ⟨s0, s1, rfl⟩ : ∃ s0 s1, sls = [s0, s1] := by
      match sls, hsl with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    have hva : ((List.range 2).map (fun j =>
        decide (metaValid (metaOf (bytesAt X (4096 * j) 4096)))) ++
        List.replicate (2 - 2) false) = [decide (metaValid (metaOf (bytesAt X 0 4096))),
          decide (metaValid (metaOf (bytesAt X 4096 4096)))] := rfl
    have hba : ([s0, s1] ++ List.replicate (2 - 2) (zero_val GoSlice)) = [s0, s1] := rfl
    rw [hva, hba]
    icases BigSepL.bigSepL_cons.1 $$ Hsls with ⟨H0, Hsls⟩
    icases BigSepL.bigSepL_singleton.1 $$ Hsls with H1
    ihave H0 : s0 ↦* bytesAt X 0 4096 $$ [H0]
    · iexact H0
    ihave H1 : s1 ↦* bytesAt X 4096 4096 $$ [H1]
    · iexact H1
    ipersist valid
    ipersist bufs
    icases array_acc valid_ptr (sint.Z (W64 0)) DFrac.discard 2
      (array.mk 2 [decide (metaValid (metaOf (bytesAt X 0 4096))),
          decide (metaValid (metaOf (bytesAt X 4096 4096)))] : GoArray Bool 2)
      _ (by decide) rfl $$ valid with ⟨#Hv0, -⟩
    icases array_acc valid_ptr (sint.Z (W64 1)) DFrac.discard 2
      (array.mk 2 [decide (metaValid (metaOf (bytesAt X 0 4096))),
          decide (metaValid (metaOf (bytesAt X 4096 4096)))] : GoArray Bool 2)
      _ (by decide) rfl $$ valid with ⟨#Hv1, -⟩
    icases array_acc bufs_ptr (sint.Z (W64 0)) DFrac.discard 2
      (array.mk 2 [s0, s1] : GoArray GoSlice 2) _ (by decide) rfl $$ bufs with ⟨#Hb0, -⟩
    icases array_acc bufs_ptr (sint.Z (W64 1)) DFrac.discard 2
      (array.mk 2 [s0, s1] : GoArray GoSlice 2) _ (by decide) rfl $$ bufs with ⟨#Hb1, -⟩
    try wp_auto
    by_cases hv : decide (metaValid (metaOf (bytesAt X 0 4096))) =
        decide (metaValid (metaOf (bytesAt X 4096 4096)))
    · -- both valid or neither: nothing written
      rw [decide_eq_true hv]
      wp_auto
      iapply HΦ
      iframe Hf Hps Hwa Hfo Hfd
      ileft
      isplitr
      · ipureintro; rfl
      iexists m, xs
      iframe Hm Hxs
      ipureintro
      exact ⟨hmaps, hxl, rfl, by rw [hX]; unfold poisonFile; rw [if_pos hv]⟩
    rw [decide_eq_false hv]
    try wp_auto
    by_cases hv0 : metaValid (metaOf (bytesAt X 0 4096))
    · -- slot 0 valid, slot 1 not: slot 1 poisoned
      have hv1 : ¬ metaValid (metaOf (bytesAt X 4096 4096)) := by
        intro h'; exact hv (by simp [hv0, h'])
      have hpf : poisonFile X = poisonAt X 1 := by
        unfold poisonFile; rw [if_neg hv, if_pos hv0]
      rw [decide_eq_true hv0]
      try wp_auto
      icases H1 with Hs
      poison_write 1 4096 s1
    · -- slot 1 valid, slot 0 not: slot 0 poisoned
      have hv1 : metaValid (metaOf (bytesAt X 4096 4096)) := by
        refine Classical.byContradiction fun h' => ?_; exact hv (by simp [hv0, h'])
      have hpf : poisonFile X = poisonAt X 0 := by
        unfold poisonFile; rw [if_neg hv, if_neg hv0]
      rw [decide_eq_false hv0]
      try wp_auto
      icases H0 with Hs
      poison_write 0 0 s0

end proof

end bbolt
end EtcdGrove
end Perennial
