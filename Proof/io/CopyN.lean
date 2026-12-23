/-
`io.CopyN` of a `*SectionReader` (see `Spec/io/CopyN.lean`), proved over Perennial's translation of
Go's `CopyN`, `Copy`, `copyBuffer`, `LimitReader` and the `Read`s of `LimitedReader` and
`SectionReader`, from the `ReaderAt` and `Writer` contracts (`io.readerAtOk`, `io.writerOkLe`).
An axiom until 2026-11-21 (S4, 2026-11-18).

`CopyN.wp_proofIf` establishes the section byte relation before each `Write` call so a
concurrent reader can use it while the writer is still blocked.
-/
module

public import Spec.io.CopyNIf
public import Proof.io.LimitedReader

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.io.Assumptions]

/-- The section reader of `r` from `off`, `n` bytes long, `W` bytes into it. -/
abbrev io.secAt (r : GoInterfaceOk) (off n W : w64) : _root_.Perennial.io.SectionReader :=
  { r' := GoInterface.ok r, base' := off, off' := off + W, limit' := off + n, n' := n }

/-- A call of `ReadAt`, with `readerAtOk` kept folded in the caller's context. -/
theorem io.wp_readerAt_ReadAt (r : GoInterfaceOk) (P : IProp GF) (Hd : Nat → w8 → Prop)
    (E : GoInterface → IProp GF) (b : GoSlice) (vs : List w8) (o : w64)
    (h : 0 ≤ sint.Z o ∧ vs.length ≤ 32768 ∧ o.toNat + vs.length < 2 ^ 63) :
    {{ io.readerAtOk r P Hd E ∗ P ∗ b ↦* vs }}
      (App (App (Val #(methods r.ty go!"ReadAt" r.v)) (Val #b)) (Val #o))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        P ∗ ∃ vs' : List w8, b ↦* vs' ∗
          ⌜vs'.length = vs.length ∧ n.toNat ≤ vs.length ∧
            (∀ i x, vs'[i]? = some x → i < n.toNat → Hd (o.toNat + i) x) ∧
            _root_.Perennial.io.ptrTyped err⌝ ∗ (⌜err = GoInterface.nil⌝ ∨ E err) }} := by
  iintro %Φ ⟨#Hr, HP, Hb⟩ HΦ
  unfold io.readerAtOk
  iapply Hr $$ %b %vs %o [HP Hb] HΦ
  iframe HP Hb
  ipureintro; exact h

/-- `sr.Read(p)` with `W < n` bytes of the section read and `len(p) ≤ n - W`: one `ReadAt(p, off + W)`. -/
theorem io.wp_secReader_Read (sr : Loc) (r : GoInterfaceOk) (off n W : w64) (P : IProp GF)
    (Hd : Nat → w8 → Prop) (E : GoInterface → IProp GF) (p : GoSlice) (vs : List w8)
    (hsum : off.toNat + n.toNat < 2 ^ 63) (hW : W.toNat < n.toNat)
    (hvs : vs.length ≤ n.toNat - W.toNat) (hvs' : vs.length ≤ 32768) :
    {{ sr ↦ io.secAt r off n W ∗ io.readerAtOk r P Hd E ∗ P ∗ p ↦* vs }}
      (App (Val #(methods (go.GoType.PointerType _root_.Perennial.io.SectionReader.ty) go!"Read"
        #sr)) (Val #p))
    {{ (k : w64) (err : GoInterface), RET (PairV #k #err);
        sr ↦ io.secAt r off n (W + k) ∗ P ∗ ∃ vs' : List w8, p ↦* vs' ∗
          ⌜vs'.length = vs.length ∧ k.toNat ≤ vs.length ∧
            (∀ i x, vs'[i]? = some x → i < k.toNat → Hd (off.toNat + W.toNat + i) x) ∧
            _root_.Perennial.io.ptrTyped err⌝ ∗ (⌜err = GoInterface.nil⌝ ∨ E err) }} := by
  wp_start as ⟨Hsr, #Hr, HP, Hp⟩
  ihave %Hlen := ownSlice_len $$ Hp
  wp_auto
  have hz : ∀ x : w64, x.toNat < 2 ^ 63 → sint.Z x = x.toNat := by
    intro x hx; simp only [sint.Z]; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hon : (off + n).toNat = off.toNat + n.toNat := by
    rw [BitVec.toNat_add]; omega
  have how : (off + W).toNat = off.toNat + W.toNat := by
    rw [BitVec.toNat_add]; omega
  wp_if_destruct
  · exfalso
    rw [hz _ (by omega), hz _ (by omega)] at Hif
    omega
  have hmax : (off + n - (off + W)).toNat = n.toNat - W.toNat := by
    rw [BitVec.toNat_sub, hon, how]; omega
  wp_if_destruct
  · exfalso
    rw [hz _ (by omega), hmax] at Hif
    have : sint.Z p.len = vs.length := by
      have h1 := Hlen.1; have h2 := Hlen.2; simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
    omega
  wp_apply io.wp_readerAt_ReadAt r P Hd E p vs (off + W) ⟨by rw [hz _ (by omega)]; omega, hvs',
      by rw [how]; omega⟩ $$ [HP Hp] as %k %err ⟨HP, %vs', Hp, %Hk, HE⟩
  · iframe Hr HP Hp
  try wp_auto
  iapply HΦ
  rw [show off + W + k = off + (W + k) by word]
  iframe Hsr HP
  iexists vs'
  iframe Hp HE
  ipureintro
  obtain ⟨h1, h2, h3, h4⟩ := Hk
  rw [how] at h3
  exact ⟨h1, h2, h3, h4⟩

/-- The limited reader over the section reader at `sr`, `W` of its `n` bytes read. -/
abbrev io.limAt (sr : Loc) (n W : w64) : _root_.Perennial.io.LimitedReader :=
  { R' := interface.mkOk (go.GoType.PointerType _root_.Perennial.io.SectionReader.ty) #sr,
    N' := n - W }

/-- A `nil`-or-`E` error is `errStrOk` or `E`. -/
theorem io.nilOr_errStrOk (E : GoInterface → IProp GF) (e : GoInterface) :
    (⌜e = GoInterface.nil⌝ ∨ E e) ⊢ (http.errStrOk e ∨ E e : IProp GF) := by
  iintro (%h | HE)
  · subst h; ileft; iapply http.errStrOk_nil
  · iright; iexact HE

/-- `l.Read(p)` of the limited reader over the section reader, `W ≤ n` bytes read: at most
`n - W` bytes of the section from `off + W`. -/
theorem io.wp_limReader_Read (l sr : Loc) (r : GoInterfaceOk) (off n W : w64) (P : IProp GF)
    (Hd : Nat → w8 → Prop) (E : GoInterface → IProp GF) (p : GoSlice) (vs : List w8)
    (eof : GoInterface)
    (hsum : off.toNat + n.toNat < 2 ^ 63) (hW : W.toNat ≤ n.toNat) (hvs' : vs.length ≤ 32768)
    (heof : _root_.Perennial.io.ptrTyped eof) :
    {{ globalAddr _root_.Perennial.io.EOF ↦□ eof ∗ http.errStrOk eof ∗ l ↦ io.limAt sr n W ∗
        sr ↦ io.secAt r off n W ∗ io.readerAtOk r P Hd E ∗ P ∗ p ↦* vs }}
      (App (Val #(methods (go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty) go!"Read"
        #l)) (Val #p))
    {{ (k : w64) (err : GoInterface), RET (PairV #k #err);
        l ↦ io.limAt sr n (W + k) ∗ sr ↦ io.secAt r off n (W + k) ∗ P ∗ ∃ vs' : List w8, p ↦* vs' ∗
          ⌜vs'.length = vs.length ∧ k.toNat ≤ vs.length ∧ W.toNat + k.toNat ≤ n.toNat ∧
            (∀ i x, vs'[i]? = some x → i < k.toNat → Hd (off.toNat + W.toNat + i) x) ∧
            _root_.Perennial.io.ptrTyped err⌝ ∗ (http.errStrOk err ∨ E err) }} := by
  wp_start as ⟨#Heof, #HeofOk, Hl, Hsr, #Hr, HP, Hp⟩
  ihave %Hlen := ownSlice_len $$ Hp
  ihave %Hwf := ownSlice_wf $$ Hp
  have hz : ∀ x : w64, x.toNat < 2 ^ 63 → sint.Z x = x.toNat := by
    intro x hx; simp only [sint.Z]; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hnw : (n - W).toNat = n.toNat - W.toNat := by
    rw [BitVec.toNat_sub]; omega
  have hpl : sint.Z p.len = vs.length := by
    have h1 := Hlen.1; have h2 := Hlen.2; simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
  wp_auto
  wp_if_destruct
  · -- nothing left: `0, EOF`
    have hWn : W = n := by
      rw [hz _ (by omega), hnw, show sint.Z (W64 0) = 0 from rfl] at Hif
      apply BitVec.eq_of_toNat_eq; omega
    subst hWn
    try wp_auto
    iapply HΦ
    rw [show W + W64 0 = W by word]
    iframe Hl Hsr HP
    iexists vs
    iframe Hp
    isplitr
    · ipureintro
      refine ⟨rfl, by simp, by simp, fun i x _ hi => by simp at hi, heof⟩
    ileft; iexact HeofOk
  rw [hz _ (by omega), hnw, show sint.Z (W64 0) = 0 from rfl] at Hif
  wp_if_destruct
  · -- `len(p) > N`: `p = p[0:N]`
    rw [hz _ (by omega), hnw, hpl] at Hif
    have hN : sint.Z (n - W) = (n.toNat - W.toNat : Nat) := by rw [hz _ (by omega), hnw]
    have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (n - W) ∧ sint.Z (n - W) ≤ sint.Z p.cap := by
      rw [show sint.Z (W64 0) = 0 from rfl, hN]; omega
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_auto
    icases (ownSlice_split_all (n - W) p _ _ ⟨by omega, by omega⟩).1 $$ Hp with ⟨Hp1, Hp2⟩
    have hsn : sint.nat (n - W) = n.toNat - W.toNat := by
      have : sint.nat (n - W) = (sint.Z (n - W)).toNat := rfl
      rw [this, hN]; simp
    rw [hsn]
    wp_apply io.wp_secReader_Read sr r off n W P Hd E _ (vs.take (n.toNat - W.toNat)) hsum (by omega)
        (by simp only [List.length_take]; omega) (by simp only [List.length_take]; omega)
      $$ [Hsr HP Hp1] as %k %err ⟨Hsr, HP, %vs', Hp1, %Hk, HE⟩
    · iframe Hsr Hr HP Hp1
    try wp_auto
    iapply HΦ
    rw [show n - W - k = n - (W + k) by word]
    iframe Hl Hsr HP
    obtain ⟨h1, h2, h3, h4⟩ := Hk
    have htl : (vs.take (n.toNat - W.toNat)).length = n.toNat - W.toNat := by
      simp only [List.length_take]; omega
    iexists vs' ++ vs.drop (n.toNat - W.toNat)
    isplitl [Hp1 Hp2]
    · have e := ownSlice_combine (GF := GF) (V := w8) (n - W) p (DFrac.own 1) vs'
        (vs.drop (sint.nat (n - W))) (W64 0) p.len ⟨by rw [h1, htl, hsn]; rfl, by decide, by omega, by omega⟩
      rw [hsn] at e
      iapply ownSlice_trivial_slice_2
      iapply e $$ Hp1 Hp2
    isplitr [HE]
    rotate_left
    · iapply io.nilOr_errStrOk $$ HE
    ipureintro
    refine ⟨by simp only [List.length_append, List.length_drop]; omega, by omega, by omega,
      fun i x hx hi => ?_, h4⟩
    have hi' : i < vs'.length := by omega
    rw [List.getElem?_append_left hi'] at hx
    exact h3 i x hx hi
  · rw [hz _ (by omega), hnw, hpl] at Hif
    wp_apply io.wp_secReader_Read sr r off n W P Hd E p vs hsum (by omega) (by omega) hvs'
      $$ [Hsr HP Hp] as %k %err ⟨Hsr, HP, %vs', Hp, %Hk, HE⟩
    · iframe Hsr Hr HP Hp
    try wp_auto
    iapply HΦ
    rw [show n - W - k = n - (W + k) by word]
    iframe Hl Hsr HP
    iexists vs'
    iframe Hp
    isplitr [HE]
    rotate_left
    · iapply io.nilOr_errStrOk $$ HE
    ipureintro
    obtain ⟨h1, h2, h3, h4⟩ := Hk
    exact ⟨h1, h2, by omega, h3, h4⟩

-- (`io.LimitReader.wp_proof`: in `Proof/io/LimitedReader.lean` since 2026-12-05)

/-- A call of `Write`, with `writerOkLe` kept folded in the caller's context. -/
theorem io.wp_writer_Write (w : GoInterfaceOk) (L : Nat) (Wr : Bool → List w8 → IProp GF)
    (B : List w8 → List w8 → IProp GF) (E : GoInterface → IProp GF) (p : GoSlice) (dq : DFrac)
    (chunk bs : List w8) (c : Bool) (hL : bs.length + chunk.length ≤ L) :
    {{ io.writerOkLe w L Wr B E ∗ p ↦*{dq} chunk ∗ Wr c bs }}
      (App (Val #(methods w.ty go!"Write" w.v)) (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); p ↦*{dq} chunk ∗
        ((⌜err = GoInterface.nil ∧ sint.Z n = chunk.length⌝ ∗ Wr true (bs ++ chunk)) ∨
         (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOkOrNil err ∗ E err ∗
          ((⌜sint.Z n < chunk.length⌝ ∗ B bs chunk) ∨
           (⌜sint.Z n = chunk.length⌝ ∗ Wr true (bs ++ chunk))))) }} := by
  iintro %Φ ⟨#Hw, Hp, HWr⟩ HΦ
  unfold io.writerOkLe
  iapply Hw $$ %p %dq %chunk %bs %c %hL [Hp HWr] HΦ
  iframe Hp HWr

/-- A call of `Write`, with `writerOkLeIf` kept folded in the caller's context. -/
theorem io.wp_writer_WriteIf (w : GoInterfaceOk) (L : Nat) (Wr : Bool → List w8 → IProp GF)
    (B : List w8 → List w8 → IProp GF) (E : GoInterface → IProp GF) (ok : List w8 → Prop)
    (p : GoSlice) (dq : DFrac) (chunk bs : List w8) (c : Bool)
    (hL : bs.length + chunk.length ≤ L ∧ ok (bs ++ chunk)) :
    {{ io.writerOkLeIf w L Wr B E ok ∗ p ↦*{dq} chunk ∗ Wr c bs }}
      (App (Val #(methods w.ty go!"Write" w.v)) (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); p ↦*{dq} chunk ∗
        ((⌜err = GoInterface.nil ∧ sint.Z n = chunk.length⌝ ∗ Wr true (bs ++ chunk)) ∨
         (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOkOrNil err ∗ E err ∗
          ((⌜sint.Z n < chunk.length⌝ ∗ B bs chunk) ∨
           (⌜sint.Z n = chunk.length⌝ ∗ Wr true (bs ++ chunk))))) }} := by
  iintro %Φ ⟨#Hw, Hp, HWr⟩ HΦ
  unfold io.writerOkLeIf
  iapply Hw $$ %p %dq %chunk %bs %c %hL [Hp HWr] HΦ
  iframe Hp HWr

theorem io.sintZ_of_nonneg (x : w64) (h : 0 ≤ sint.Z x) : sint.Z x = x.toNat := by
  have hc := BitVec.toInt_eq_toNat_cond x
  simp only [sint.Z] at h ⊢; split at hc <;> omega

theorem io.sintZ_add_nat (W x : w64) (h : W.toNat + x.toNat < 2 ^ 63) :
    sint.Z (W + x) = (W.toNat + x.toNat : Nat) := by
  have hs : (W + x).toNat = W.toNat + x.toNat := by rw [BitVec.toNat_add]; omega
  have hc := BitVec.toInt_eq_toNat_cond (W + x)
  simp only [sint.Z]; split at hc <;> omega

/-- The size of `copyBuffer`'s buffer for a limited reader of `n` bytes. -/
def io.copySize (n : w64) : w64 :=
  if sint.Z n < 32768 then (if sint.Z n < 1 then W64 1 else n) else W64 32768

theorem io.copySize_bounds (n : w64) (hn : 0 ≤ sint.Z n) :
    1 ≤ sint.Z (io.copySize n) ∧ sint.Z (io.copySize n) ≤ 32768 ∧
      (sint.Z n < 1 ∨ sint.Z (io.copySize n) ≤ sint.Z n) := by
  unfold io.copySize
  split
  · split
    · exact ⟨by decide, by decide, Or.inl (by omega)⟩
    · refine ⟨by omega, by omega, Or.inr (Int.le_refl _)⟩
  · exact ⟨by decide, by decide, Or.inr (by rw [show sint.Z (W64 32768) = 32768 from rfl]; omega)⟩

/-- `copyBuffer(w, l, nil)` of the limited reader over a fresh section reader, `n` bytes long, and
a writer without `ReadFrom`: it appends at most `n` bytes of the section, in order. -/
theorem io.copyBuffer.wp_proofIf (w : GoInterfaceOk) (Wr : Bool → List w8 → IProp GF)
    (B : List w8 → List w8 → IProp GF) (c : Bool)
    (bs₀ : List w8) (l sr : Loc) (r : GoInterfaceOk) (off n : w64) (P : IProp GF)
    (Hd : Nat → w8 → Prop) (E : GoInterface → IProp GF) (hplain : io.writerPlain w)
    (hn : 0 ≤ sint.Z n) (hsum : off.toNat + n.toNat < 2 ^ 63) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗
        io.writerOkLeIf w (bs₀.length + n.toNat) Wr B E
          (fun bs => ∃ ys, bs = bs₀ ++ ys ∧ ∀ j x, ys[j]? = some x → Hd (off.toNat + j) x) ∗
        Wr c bs₀ ∗ l ↦ io.limAt sr n (W64 0) ∗ sr ↦ io.secAt r off n (W64 0) ∗
        io.readerAtOk r P Hd E ∗ P }}
      (App (App (App (Val (@! _root_.Perennial.io.copyBuffer)) (Val #(GoInterface.ok w)))
        (Val #(interface.mkOk (go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty) #l)))
        (Val #(slice.nil)))
    {{ (written : w64) (err : GoInterface), RET (PairV #written #err);
        P ∗ (http.errStrOk err ∨ E err) ∗
        ((∃ (c' : Bool) (bs : List w8), Wr c' (bs₀ ++ bs) ∗
          ⌜sint.Z written = bs.length ∧ bs.length ≤ n.toNat ∧
            (∀ j x, bs[j]? = some x → Hd (off.toNat + j) x) ∧
            (c' = true ∨ (c' = c ∧ bs = []))⌝) ∨
         (⌜err ≠ GoInterface.nil ∧ sint.Z written < sint.Z n⌝ ∗ ∃ out xs : List w8, B out xs)) }} := by
  wp_start as ⟨#Hw, HWr, Hl, Hsr, #Hr, HP⟩
  ihave Hi := _root_.Perennial.io.isInit_access $$ Hpkg
  icases Hi with ⟨-, #HSW, #HIW, -, #HEOF, -⟩
  iunfold errors.newVar at HSW HIW HEOF
  icases HSW with ⟨%xsw, #HSW, -⟩
  icases HIW with ⟨%xiw, #HIW, -⟩
  icases HEOF with ⟨%xeof, #HEOF, #HEOFm⟩
  icases HEOFm with ⟨-, #HEOFm⟩
  ihave #HeofOk := http.errorString_errStrOk xeof _ $$ HEOFm
  have heof : _root_.Perennial.io.ptrTyped
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xeof) := by
    intro ii T h _; cases h; exact ⟨xeof, rfl⟩
  have hwt : go.typeSetContains (go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty)
      _root_.Perennial.io.WriterTo.ty = false := by
    rw [go.typeSetContains_underlying, go.typeSetElemsContains_cons,
      go.typeSetElemContains_method_none _ (by
        simp only [go.methodSetLookup_cons, go.methodSetLookup_nil]; decide)]
  have hrf : go.typeSetContains w.ty _root_.Perennial.io.ReaderFrom.ty = false := by
    rw [go.typeSetContains_underlying, go.typeSetElemsContains_cons]
    unfold io.writerPlain at hplain
    simp [go.typeSetElemContains, hplain]
  wp_auto
  simp only [hwt]
  wp_auto
  simp only [hrf]
  wp_auto
  rw [show n - W64 0 = n by word]
  have hsz := io.copySize_bounds n hn
  have h32 : sint.Z (W64 32768) = 32768 := rfl
  have h1 : sint.Z (W64 1) = 1 := rfl
  wp_if_destruct
  have hc1 := Hif
  rw [h32] at hc1
  wp_if_destruct
  -- `n < 1`: a buffer of 1 byte
  rw [show n - W64 0 = n by word, h1] at Hif
  rw [show W64 1 = io.copySize n by unfold io.copySize; simp only [hc1, Hif, ↓reduceIte]]
  rename_i h0
  clear Hif hc1 h0
  rotate_left
  -- `1 ≤ n < 32 KiB`: a buffer of `n` bytes
  rw [show n - W64 0 = n by word, h1] at Hif
  rw [show n - W64 0 = io.copySize n by
    unfold io.copySize; simp only [hc1, Hif, ↓reduceIte]; word]
  rename_i h0
  clear Hif hc1 h0
  rotate_left
  -- a buffer of 32 KiB
  rw [h32] at Hif
  rw [show W64 32768 = io.copySize n by unfold io.copySize; simp only [Hif, ↓reduceIte]]
  clear Hif
  rotate_left
  all_goals (
    wp_apply (wp_slice_make2 (V := w8) (io.copySize n)) as %sl ⟨Hsl, -⟩
    · ipureintro; omega
    ihave HI : (∃ (W : w64) (bs : List w8) (c' : Bool) (bv : List w8),
        "written" ∷ written_ptr ↦ W ∗ "err" ∷ err_ptr ↦ GoInterface.nil ∗ "buf" ∷ buf_ptr ↦ sl ∗
        "Hsl" ∷ sl ↦* bv ∗ "Hl" ∷ l ↦ io.limAt sr n W ∗ "Hsr" ∷ sr ↦ io.secAt r off n W ∗
        "HWr" ∷ Wr c' (bs₀ ++ bs) ∗ "HP" ∷ P ∗
        "%Hinv" ∷ ⌜bv.length = sint.nat (io.copySize n) ∧ W.toNat = bs.length ∧
          bs.length ≤ n.toNat ∧ (∀ j x, bs[j]? = some x → Hd (off.toNat + j) x) ∧
          (c' = true ∨ (c' = c ∧ bs = []))⌝ : IProp GF) $$ [written err buf Hsl Hl Hsr HWr HP]
    · iexists W64 0, [], c, _
      simp only [List.append_nil]
      iframe
      ipureintro
      refine ⟨by simp, by simp, by simp, fun j x h => by simp at h, by simp⟩
    wp_for HI
    try simp only [_root_.decide_true, ↓reduceIte]
    try wp_auto
    obtain ⟨hbv, hWb, hbn, hHd, hc'⟩ := Hinv
    have hszn : sint.nat (io.copySize n) ≤ 32768 := by
      have : sint.nat (io.copySize n) = (sint.Z (io.copySize n)).toNat := rfl
      omega
    wp_apply io.wp_limReader_Read l sr r off n W P Hd E sl bv _ hsum (by omega) (by omega) heof
      $$ [Hl Hsr HP Hsl] as %k %er ⟨Hl, Hsr, HP, %bv', Hsl, %Hk, HEr⟩
    · iframe; iframe #
    obtain ⟨hbv', hkb, hWk, hHdk, hter⟩ := Hk
    ihave %Hwf := ownSlice_wf $$ Hsl
    ihave %Hlen := ownSlice_len $$ Hsl
    have hkz : sint.Z k = k.toNat := by
      simp only [sint.Z]; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hsll : sint.Z sl.len = bv'.length := by
      have h1 := Hlen.1; have h2 := Hlen.2; simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
    wp_if_destruct
    · -- `nr > 0`: write `buf[0:nr]`
      rw [show sint.Z (W64 0) = 0 from rfl, hkz] at Hif
      have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z k ∧ sint.Z k ≤ sint.Z sl.cap := by
        rw [show sint.Z (W64 0) = 0 from rfl, hkz]; omega
      simp only [hb, _root_.and_self, ↓reduceIte]
      wp_auto
      icases (ownSlice_split_all k sl _ _ ⟨by omega, by omega⟩).1 $$ Hsl with ⟨Hs1, Hs2⟩
      have hsk0 : sint.nat k = k.toNat := by
        have : sint.nat k = (sint.Z k).toNat := rfl
        rw [this, hkz]; simp
      have htk : (bv'.take k.toNat).length = k.toNat := by simp only [List.length_take]; omega
      have hbk : (bs₀ ++ bs).length + (bv'.take k.toNat).length ≤ bs₀.length + n.toNat := by
        rw [htk]; simp only [List.length_append]; omega
      rw [hsk0]
      have hlen' : (bs ++ bv'.take k.toNat).length = bs.length + k.toNat := by
        simp only [List.length_append, htk]
      have hbn' : (bs ++ bv'.take k.toNat).length ≤ n.toNat := by rw [hlen']; omega
      have hHd' : ∀ j x, (bs ++ bv'.take k.toNat)[j]? = some x → Hd (off.toNat + j) x := by
        intro j x hx
        by_cases hj : j < bs.length
        · rw [List.getElem?_append_left hj] at hx; exact hHd j x hx
        · rw [List.getElem?_append_right (by omega), List.getElem?_take] at hx
          split at hx
          · have := hHdk (j - bs.length) x hx (by omega)
            rw [show off.toNat + W.toNat + (j - bs.length) = off.toNat + j by omega] at this
            exact this
          · simp at hx
      wp_apply io.wp_writer_WriteIf w (bs₀.length + n.toNat) Wr B E
          (fun bs => ∃ ys, bs = bs₀ ++ ys ∧ ∀ j x, ys[j]? = some x → Hd (off.toNat + j) x)
          _ (DFrac.own 1) (bv'.take k.toNat) (bs₀ ++ bs) c'
          ⟨hbk, _, List.append_assoc _ _ _, hHd'⟩ $$ [Hs1 HWr] as %nw %ew ⟨Hs1, Hres⟩
      · iframe Hw Hs1 HWr
      rw [htk]
      have hWk : (W + k).toNat = W.toNat + k.toNat := by rw [BitVec.toNat_add]; omega
      have hWz' : sint.Z (W + k) = (bs ++ bv'.take k.toNat).length := by
        rw [hlen']; simp only [sint.Z]; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      icases Hres with (⟨%hok, HWr⟩ | ⟨%hne, -, HEw, Hres⟩)
      · -- the write succeeded: all `k` bytes
        obtain ⟨hew, hnw⟩ := hok
        subst hew
        have hnwk : nw = k := by apply BitVec.eq_of_toInt_eq; simp only [sint.Z] at hnw hkz; omega
        subst hnwk
        wp_if_destruct
        · exfalso; rw [show sint.Z (W64 0) = 0 from rfl] at Hif; omega
        wp_if_destruct
        · exfalso; omega
        try wp_auto
        rcases er with ei | _
        · -- `er != nil`: the loop ends
          obtain ⟨ty, v⟩ := ei
          wp_auto
          by_cases hty : ty = go.GoType.PointerType _root_.Perennial.errors.errorString.ty
          · obtain ⟨l', hl'⟩ := hter ⟨ty, v⟩ _ rfl hty
            simp only at hl'
            subst hty hl'
            simp only [↓reduceIte]
            wp_auto
            wp_if_destruct
            · wp_for_post
              iapply HΦ
              iframe HP
              isplitr
              · ileft; iapply http.errStrOk_nil
              ileft
              iexists true, (bs ++ bv'.take nw.toNat)
              rw [← List.append_assoc]
              iframe HWr
              ipureintro; exact ⟨hWz', hbn', hHd', Or.inl rfl⟩
            · wp_for_post
              iapply HΦ
              iframe HP HEr
              ileft
              iexists true, (bs ++ bv'.take nw.toNat)
              rw [← List.append_assoc]
              iframe HWr
              ipureintro; exact ⟨hWz', hbn', hHd', Or.inl rfl⟩
          · simp only [hty, ↓reduceIte]
            wp_auto
            wp_for_post
            iapply HΦ
            iframe HP HEr
            ileft
            iexists true, (bs ++ bv'.take nw.toNat)
            rw [← List.append_assoc]
            iframe HWr
            ipureintro; exact ⟨hWz', hbn', hHd', Or.inl rfl⟩
        · -- `er == nil`: next iteration
          wp_auto
          wp_for_post
          iframe
          iexists (W + nw), (bs ++ bv'.take nw.toNat), true, bv'
          rw [← List.append_assoc]
          iframe
          isplitl [Hs1 Hs2]
          · have e := ownSlice_combine (GF := GF) (V := w8) nw sl (DFrac.own 1)
              (bv'.take nw.toNat) (bv'.drop nw.toNat) (W64 0) sl.len
              ⟨by rw [htk, ← hsk0]; rfl, by decide, by omega, by omega⟩
            rw [List.take_append_drop] at e
            iapply ownSlice_trivial_slice_2
            iapply e $$ Hs1 Hs2
          ipureintro
          exact ⟨by omega, by rw [hWk, hlen']; omega, hbn', hHd', Or.inl rfl⟩
      · rcases ew with ei | _
        rotate_left
        · exact absurd rfl hne
        icases Hres with (⟨%hlt, HB⟩ | ⟨%heq, HWr⟩)
        · -- the write failed, the writer broken: the loop ends
          have hW0 : sint.Z W = bs.length := by
            simp only [sint.Z]; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
          have hnz : sint.Z n = n.toNat := by
            simp only [sint.Z]; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
          wp_if_destruct
          · -- `nw < 0`: counted as `0`
            try wp_auto
            wp_for_post
            iapply HΦ
            iframe HP
            isplitl [HEw]
            · iright; iexact HEw
            iright
            isplitr
            · ipureintro
              refine ⟨(by intro h; cases h), ?_⟩
              rw [show W + W64 0 = W by word, hW0, hnz]; omega
            iexists _, _
            iexact HB
          have h0 : 0 ≤ sint.Z nw := by rw [show sint.Z (W64 0) = 0 from rfl] at Hif; omega
          have hnwN : sint.Z nw = nw.toNat := io.sintZ_of_nonneg nw h0
          wp_if_destruct
          · exfalso; omega
          try wp_auto
          wp_for_post
          iapply HΦ
          iframe HP
          isplitl [HEw]
          · iright; iexact HEw
          iright
          isplitr
          · ipureintro
            refine ⟨(by intro h; cases h), ?_⟩
            rw [io.sintZ_add_nat W nw (by omega), hnz]; omega
          iexists _, _
          iexact HB
        · -- the write failed after all `k` bytes: the loop ends
          have hnwk : nw = k := by apply BitVec.eq_of_toInt_eq; simp only [sint.Z] at heq hkz; omega
          subst hnwk
          wp_if_destruct
          · exfalso; rw [show sint.Z (W64 0) = 0 from rfl] at Hif; omega
          wp_if_destruct
          · exfalso; omega
          try wp_auto
          wp_for_post
          iapply HΦ
          iframe HP
          isplitl [HEw]
          · iright; iexact HEw
          ileft
          iexists true, (bs ++ bv'.take nw.toNat)
          rw [← List.append_assoc]
          iframe HWr
          ipureintro; exact ⟨hWz', hbn', hHd', Or.inl rfl⟩
    · -- `nr == 0`: nothing written
      rw [show sint.Z (W64 0) = 0 from rfl, hkz] at Hif
      have hk0 : k = W64 0 := by apply BitVec.eq_of_toNat_eq; simp; omega
      subst hk0
      rcases er with ei | _
      · -- `er != nil`: the loop ends
        have hWz : sint.Z W = bs.length := by
          simp only [sint.Z]; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
        obtain ⟨ty, v⟩ := ei
        wp_auto
        by_cases hty : ty = go.GoType.PointerType _root_.Perennial.errors.errorString.ty
        · obtain ⟨l', hl'⟩ := hter ⟨ty, v⟩ _ rfl hty
          simp only at hl'
          subst hty hl'
          simp only [↓reduceIte]
          wp_auto
          wp_if_destruct
          · wp_for_post
            iapply HΦ
            iframe HP
            isplitr
            · ileft; iapply http.errStrOk_nil
            ileft
            iexists c', bs
            iframe HWr
            ipureintro; exact ⟨hWz, hbn, hHd, hc'⟩
          · wp_for_post
            iapply HΦ
            iframe HP HEr
            ileft
            iexists c', bs
            iframe HWr
            ipureintro; exact ⟨hWz, hbn, hHd, hc'⟩
        · simp only [hty, ↓reduceIte]
          wp_auto
          wp_for_post
          iapply HΦ
          iframe HP HEr
          ileft
          iexists c', bs
          iframe HWr
          ipureintro; exact ⟨hWz, hbn, hHd, hc'⟩
      · -- `er == nil`: next iteration
        wp_auto
        wp_for_post
        iframe
        iexists W, bs, c', bv'
        rw [show W + W64 0 = W by word]
        iframe
        ipureintro
        exact ⟨by omega, hWb, hbn, hHd, hc'⟩
    done)

/-- `Copy(w, l)` is `copyBuffer(w, l, nil)` (`io.copyBuffer.wp_proofIf`). -/
theorem io.Copy.wp_proofIf (w : GoInterfaceOk) (Wr : Bool → List w8 → IProp GF)
    (B : List w8 → List w8 → IProp GF) (c : Bool)
    (bs₀ : List w8) (l sr : Loc) (r : GoInterfaceOk) (off n : w64) (P : IProp GF)
    (Hd : Nat → w8 → Prop) (E : GoInterface → IProp GF) (hplain : io.writerPlain w)
    (hn : 0 ≤ sint.Z n) (hsum : off.toNat + n.toNat < 2 ^ 63) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗
        io.writerOkLeIf w (bs₀.length + n.toNat) Wr B E
          (fun bs => ∃ ys, bs = bs₀ ++ ys ∧ ∀ j x, ys[j]? = some x → Hd (off.toNat + j) x) ∗
        Wr c bs₀ ∗ l ↦ io.limAt sr n (W64 0) ∗ sr ↦ io.secAt r off n (W64 0) ∗
        io.readerAtOk r P Hd E ∗ P }}
      (App (App (Val (@! _root_.Perennial.io.Copy)) (Val #(GoInterface.ok w)))
        (Val #(interface.mkOk (go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty) #l)))
    {{ (written : w64) (err : GoInterface), RET (PairV #written #err);
        P ∗ (http.errStrOk err ∨ E err) ∗
        ((∃ (c' : Bool) (bs : List w8), Wr c' (bs₀ ++ bs) ∗
          ⌜sint.Z written = bs.length ∧ bs.length ≤ n.toNat ∧
            (∀ j x, bs[j]? = some x → Hd (off.toNat + j) x) ∧
            (c' = true ∨ (c' = c ∧ bs = []))⌝) ∨
         (⌜err ≠ GoInterface.nil ∧ sint.Z written < sint.Z n⌝ ∗ ∃ out xs : List w8, B out xs)) }} := by
  wp_start as ⟨#Hw, HWr, Hl, Hsr, #Hr, HP⟩
  wp_auto
  wp_apply io.copyBuffer.wp_proofIf w Wr B c bs₀ l sr r off n P Hd E hplain hn hsum
    $$ [HWr Hl Hsr HP] as %wr %e H
  · iframe; iframe #
  try wp_auto
  iapply HΦ $$ H

theorem io.CopyN.wp_proofIf : io.CopyN.specIf (GF := GF) (hG := hG) := by
  intro w Wr B c bs₀ sr r off n P Hd E hplain hn
  wp_start as ⟨#Hw, HWr, Hsr, #Hr, HP⟩
  unfold io.secReader
  icases Hsr with ⟨%hsec, Hsr⟩
  obtain ⟨hoff0, hn0, hsum⟩ := hsec
  ihave HEOF := _root_.Perennial.io.eof_of_init $$ Hpkg
  iunfold errors.newVar at HEOF
  icases HEOF with ⟨%xeof, #HEOF, #HEOFm⟩
  icases HEOFm with ⟨-, #HEOFm⟩
  ihave #HeofOk := http.errorString_errStrOk xeof _ $$ HEOFm
  wp_auto
  wp_apply io.LimitReader.wp_proof as %l Hl
  ihave Hl : (l ↦ io.limAt sr n (W64 0) : IProp GF) $$ [Hl]
  · rw [show io.limAt sr n (W64 0) =
        { R' := interface.mkOk (go.GoType.PointerType _root_.Perennial.io.SectionReader.ty) #sr,
          N' := n } by
      simp only [io.limAt, show n - W64 0 = n by word]]
    iexact Hl
  ihave Hsr : (sr ↦ io.secAt r off n (W64 0) : IProp GF) $$ [Hsr]
  · rw [show io.secAt r off n (W64 0) =
        { r' := GoInterface.ok r, base' := off, off' := off, limit' := off + n, n' := n } by
      simp only [io.secAt, show off + W64 0 = off by word]]
    iexact Hsr
  wp_apply io.Copy.wp_proofIf w Wr B c bs₀ l sr r off n P Hd E hplain hn hsum
    $$ [HWr Hl Hsr HP] as %wr %e ⟨HP, HE, Hres⟩
  · iframe; iframe #
  have hnz : sint.Z n = n.toNat := by
    simp only [sint.Z]; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  icases Hres with (⟨%c', %bs, HWr, %H⟩ | ⟨%hB, HB⟩)
  rotate_left
  · -- a `Write` failed and broke the writer: `written < n` and the error passed on
    obtain ⟨hne, hlt⟩ := hB
    try wp_auto
    wp_if_destruct
    · exfalso; subst Hif; omega
    rcases e with ei | _
    rotate_left
    · exact absurd rfl hne
    try wp_auto
    wp_if_destruct
    all_goals (
      try wp_auto
      iapply HΦ
      iframe HP HE
      iright
      iframe HB
      ipureintro; exact hne)
  obtain ⟨hwr, hbn, hHd, hc'⟩ := H
  try wp_auto
  wp_if_destruct
  · -- `written == n`: `(n, nil)`
    try wp_auto
    iapply HΦ
    iframe HP
    isplitr
    · ileft; iapply http.errStrOk_nil
    ileft
    iexists c', bs
    iframe HWr
    ipureintro
    have : bs.length = n.toNat := by subst Hif; omega
    exact ⟨by omega, hbn, hHd, by simp [this], hc'⟩
  · have hne : bs.length ≠ n.toNat := by
      intro h; apply Hif; apply BitVec.eq_of_toNat_eq
      have : wr.toNat = bs.length := by
        have : sint.Z wr = wr.toInt := rfl
        rw [BitVec.toInt_eq_toNat_cond] at this; split at this <;> omega
      omega
    rcases e with ei | _
    · try wp_auto
      wp_if_destruct
      · try wp_auto
        iapply HΦ
        iframe HP HE
        ileft
        iexists c', bs
        iframe HWr
        ipureintro; exact ⟨by omega, hbn, hHd, by simp [hne], hc'⟩
      · try wp_auto
        iapply HΦ
        iframe HP HE
        ileft
        iexists c', bs
        iframe HWr
        ipureintro; exact ⟨by omega, hbn, hHd, by simp [hne], hc'⟩
    · try wp_auto
      wp_if_destruct
      · try wp_auto
        iapply HΦ
        iframe HP
        isplitr
        · ileft; iexact HeofOk
        ileft
        iexists c', bs
        iframe HWr
        ipureintro; exact ⟨by omega, hbn, hHd, by simp [hne, interface.mkOk], hc'⟩
      · exfalso
        have : wr.toNat = bs.length := by
          have : sint.Z wr = wr.toInt := rfl
          rw [BitVec.toInt_eq_toNat_cond] at this; split at this <;> omega
        omega

/-! The original contracts follow by ignoring the evidence at each call. -/

theorem io.copyBuffer.wp_proof (w : GoInterfaceOk) (Wr : Bool → List w8 → IProp GF)
    (B : List w8 → List w8 → IProp GF) (c : Bool)
    (bs₀ : List w8) (l sr : Loc) (r : GoInterfaceOk) (off n : w64) (P : IProp GF)
    (Hd : Nat → w8 → Prop) (E : GoInterface → IProp GF) (hplain : io.writerPlain w)
    (hn : 0 ≤ sint.Z n) (hsum : off.toNat + n.toNat < 2 ^ 63) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ io.writerOkLe w (bs₀.length + n.toNat) Wr B E ∗ Wr c bs₀ ∗
        l ↦ io.limAt sr n (W64 0) ∗ sr ↦ io.secAt r off n (W64 0) ∗ io.readerAtOk r P Hd E ∗ P }}
      (App (App (App (Val (@! _root_.Perennial.io.copyBuffer)) (Val #(GoInterface.ok w)))
        (Val #(interface.mkOk (go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty) #l)))
        (Val #(slice.nil)))
    {{ (written : w64) (err : GoInterface), RET (PairV #written #err);
        P ∗ (http.errStrOk err ∨ E err) ∗
        ((∃ (c' : Bool) (bs : List w8), Wr c' (bs₀ ++ bs) ∗
          ⌜sint.Z written = bs.length ∧ bs.length ≤ n.toNat ∧
            (∀ j x, bs[j]? = some x → Hd (off.toNat + j) x) ∧
            (c' = true ∨ (c' = c ∧ bs = []))⌝) ∨
         (⌜err ≠ GoInterface.nil ∧ sint.Z written < sint.Z n⌝ ∗ ∃ out xs : List w8, B out xs)) }} := by
  iintro %Φ ⟨#Hpkg, #Hw, HWr, Hl, Hsr, #Hr, HP⟩ HΦ
  iapply io.copyBuffer.wp_proofIf w Wr B c bs₀ l sr r off n P Hd E hplain hn hsum
    $$ [HWr Hl Hsr HP] HΦ
  iframe Hpkg HWr Hl Hsr Hr HP
  iapply io.writerOkLe.writerOkLeIf $$ Hw

theorem io.Copy.wp_proof (w : GoInterfaceOk) (Wr : Bool → List w8 → IProp GF)
    (B : List w8 → List w8 → IProp GF) (c : Bool)
    (bs₀ : List w8) (l sr : Loc) (r : GoInterfaceOk) (off n : w64) (P : IProp GF)
    (Hd : Nat → w8 → Prop) (E : GoInterface → IProp GF) (hplain : io.writerPlain w)
    (hn : 0 ≤ sint.Z n) (hsum : off.toNat + n.toNat < 2 ^ 63) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ io.writerOkLe w (bs₀.length + n.toNat) Wr B E ∗ Wr c bs₀ ∗
        l ↦ io.limAt sr n (W64 0) ∗ sr ↦ io.secAt r off n (W64 0) ∗ io.readerAtOk r P Hd E ∗ P }}
      (App (App (Val (@! _root_.Perennial.io.Copy)) (Val #(GoInterface.ok w)))
        (Val #(interface.mkOk (go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty) #l)))
    {{ (written : w64) (err : GoInterface), RET (PairV #written #err);
        P ∗ (http.errStrOk err ∨ E err) ∗
        ((∃ (c' : Bool) (bs : List w8), Wr c' (bs₀ ++ bs) ∗
          ⌜sint.Z written = bs.length ∧ bs.length ≤ n.toNat ∧
            (∀ j x, bs[j]? = some x → Hd (off.toNat + j) x) ∧
            (c' = true ∨ (c' = c ∧ bs = []))⌝) ∨
         (⌜err ≠ GoInterface.nil ∧ sint.Z written < sint.Z n⌝ ∗ ∃ out xs : List w8, B out xs)) }} := by
  iintro %Φ ⟨#Hpkg, #Hw, HWr, Hl, Hsr, #Hr, HP⟩ HΦ
  iapply io.Copy.wp_proofIf w Wr B c bs₀ l sr r off n P Hd E hplain hn hsum
    $$ [HWr Hl Hsr HP] HΦ
  iframe Hpkg HWr Hl Hsr Hr HP
  iapply io.writerOkLe.writerOkLeIf $$ Hw

theorem io.CopyN.wp_proof : io.CopyN.spec (GF := GF) (hG := hG) := by
  intro w Wr B c bs₀ sr r off n P Hd E hplain hn
  iintro %Φ ⟨#Hpkg, #Hw, HWr, Hsr, #Hr, HP⟩ HΦ
  iapply io.CopyN.wp_proofIf w Wr B c bs₀ sr r off n P Hd E hplain hn $$ [HWr Hsr HP] HΦ
  iframe Hpkg HWr Hsr Hr HP
  iapply io.writerOkLe.writerOkLeIf $$ Hw

end proof

end EtcdGrove
end Perennial
