/-
**`io.LimitReader` over any `io.Reader`** (ttlhttp, 2026-12-05): `LimitReader(r, n)` and the `Read`
of the `*LimitedReader` it returns, proved over Perennial's translation of Go's `io`
(`io.LimitReader`, `(*LimitedReader).Read`). Lean-first.

* `io.LimitReader.wp_proof`: a fresh `*LimitedReader{R: r, N: n}` (here since 2026-12-05, from
  `Proof/io/CopyN.lean`, which reads it over a `*SectionReader`).
* `io.limReaderOkPre`: over a reader `ri` keeping a contract `Pre`, `S`, `E` (`io.readerOk`), from `S r0`, the
  limited reader keeps the contract `io.limPre`, `io.limS`, `io.limE`: it has delivered `r` with `len(r) ≤ n` (what a
  reader of it, `io.ReadAll`, needs as a bound), `ri` at `S (r0 ++ r)`, and its errors are `ri`'s, with their
  evidence, or its own `io.EOF` once `n` bytes are read. Its calls need what the call of `ri` they make needs
  (`io.limPre`; none once `n` bytes are read). `io.limReaderOk`: over an `ri` without a condition on its calls.
-/
module

public import Perennial.Proof.io
public import Perennial.Code.io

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

/-- `LimitReader(src, n)`: a fresh `*LimitedReader`. -/
theorem io.LimitReader.wp_proof (src : GoInterface) (n : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val (@! _root_.Perennial.io.LimitReader)) (Val #src)) (Val #n))
    {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty)
        #l); l ↦ ({ R' := src, N' := n } : _root_.Perennial.io.LimitedReader) }} := by
  wp_start
  wp_auto
  wp_alloc l as Hl
  wp_auto
  iapply HΦ
  iexact Hl

/-- The limited reader at `l` over `ri`, `n` bytes long, having delivered `r`: `ri` at `S (r0 ++ r)`. -/
def io.limS (l : Loc) (ri : GoInterfaceOk) (n : w64) (S : List w8 → IProp GF) (r0 r : List w8) :
    IProp GF :=
  iprop(l ↦ ({ R' := interface.ok ri, N' := n - W64 (r.length : Int) } :
      _root_.Perennial.io.LimitedReader) ∗ S (r0 ++ r) ∗ ⌜r.length ≤ n.toNat⌝)

/-- What an error of the limited reader means: its own `io.EOF` (`eof`) once `n` bytes are read, or
`ri`'s error, with `E`'s evidence. -/
def io.limE (eof : GoInterface) (n : w64) (E : List w8 → GoInterface → IProp GF) (r0 r : List w8)
    (err : GoInterface) : IProp GF :=
  iprop(⌜err = eof ∧ r.length = n.toNat⌝ ∨ E (r0 ++ r) err)

/-- What a call `Read(p)`, `m = len(p)`, of the limited reader needs after `r`: `Pre` for the call of the underlying
reader it makes, with at most the bytes left, if any are. -/
def io.limPre (Pre : List w8 → Nat → Prop) (n : w64) (r0 r : List w8) (m : Nat) : Prop :=
  r.length < n.toNat → Pre (r0 ++ r) (min m (n.toNat - r.length))

/-- `l.Read(p)` of the limited reader (see the file header), from `limS … r`. -/
theorem io.wp_limitedReader_Read (Pre : List w8 → Nat → Prop) (l : Loc) (ri : GoInterfaceOk) (n : w64) (S : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (r0 : List w8) (eof : GoInterface)
    (hn : n.toNat < 2 ^ 63) (heof : _root_.Perennial.io.ptrTyped eof)
    (r : List w8) (p : GoSlice) (xs : List w8) (hPre : io.limPre Pre n r0 r xs.length) :
    {{ _root_.Perennial.io.readerOk ri Pre S E ∗
        globalAddr _root_.Perennial.io.EOF ↦□ eof ∗ io.limS l ri n S r0 r ∗ p ↦* xs }}
      (App (Val #(methods (go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty) go!"Read"
        #l)) (Val #p))
    {{ (k : w64) (err : GoInterface), RET (PairV #k #err);
        ∃ ys : List w8, ⌜sint.Z k = ys.length ∧ ys.length ≤ xs.length⌝ ∗
          p ↦* (ys ++ xs.drop ys.length) ∗ io.limS l ri n S r0 (r ++ ys) ∗
          _root_.Perennial.io.errAt (io.limE eof n E r0) (r ++ ys) err ∗
          ⌜_root_.Perennial.io.ptrTyped err⌝ }} := by
  wp_start as ⟨#Hr, #Heof, HS, Hp⟩
  unfold io.limS
  icases HS with ⟨Hl, HS, %Hrn⟩
  ihave %Hlen := ownSlice_len $$ Hp
  ihave %Hwf := ownSlice_wf $$ Hp
  have hz : ∀ x : w64, x.toNat < 2 ^ 63 → sint.Z x = x.toNat := by
    intro x hx; simp only [sint.Z]; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hrl : (W64 (r.length : Int)).toNat = r.length := by
    simp only [W64]; rw [BitVec.toNat_ofInt]; omega
  have hnw : (n - W64 (r.length : Int)).toNat = n.toNat - r.length := by
    rw [BitVec.toNat_sub, hrl]; omega
  have hpl : sint.Z p.len = xs.length := by
    have h1 := Hlen.1; have h2 := Hlen.2; simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
  have hcons : ∀ ys : List w8, ys.length ≤ n.toNat - r.length →
      n - W64 (r.length : Int) - W64 (ys.length : Int) = n - W64 ((r ++ ys).length : Int) := by
    intro ys hy
    apply BitVec.eq_of_toNat_eq
    simp only [List.length_append, W64]
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofInt,
      BitVec.toNat_ofInt]
    omega
  have h0 : sint.nat (W64 0) = 0 := rfl
  have hkw : ∀ (k : w64) (ys : List w8), sint.Z k = ys.length → ys.length < 2 ^ 63 →
      k = W64 (ys.length : Int) := by
    intro k ys hk hl
    have hlt := k.isLt
    have hkn : k.toNat = ys.length := by
      simp only [sint.Z] at hk; rw [BitVec.toInt_eq_toNat_cond] at hk
      split at hk <;> omega
    apply BitVec.eq_of_toNat_eq
    rw [hkn]; simp only [W64]; rw [BitVec.toNat_ofInt]; omega
  wp_auto
  wp_if_destruct
  · -- nothing left: `0, EOF`
    rw [hz _ (by omega), hnw, show sint.Z (W64 0) = 0 from rfl] at Hif
    try wp_auto
    iapply HΦ
    iexists []
    simp only [List.append_nil, List.length_nil, List.drop_zero, List.nil_append]
    iframe Hp
    isplitr
    · ipureintro; refine ⟨rfl, by simp⟩
    isplitl [Hl HS]
    · iframe; ipureintro; exact Hrn
    isplitl
    · unfold _root_.Perennial.io.errAt; iright; imodintro; unfold io.limE; ileft; ipureintro
      exact ⟨rfl, by omega⟩
    · ipureintro; exact heof
  rw [hz _ (by omega), hnw, show sint.Z (W64 0) = 0 from rfl] at Hif
  have hN : sint.Z (n - W64 (r.length : Int)) = (n.toNat - r.length : Nat) := by
    rw [hz _ (by omega), hnw]
  wp_if_destruct
  · -- `len(p) > N`: `p = p[0:N]`
    rw [hN, hpl] at Hif
    have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (n - W64 (r.length : Int)) ∧
        sint.Z (n - W64 (r.length : Int)) ≤ sint.Z p.cap := by
      rw [show sint.Z (W64 0) = 0 from rfl, hN]; omega
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_auto
    icases (ownSlice_split_all (n - W64 (r.length : Int)) p _ _ ⟨by omega, by omega⟩).1 $$ Hp
      with ⟨Hp1, Hp2⟩
    have hsn : sint.nat (n - W64 (r.length : Int)) = n.toNat - r.length := by
      have : sint.nat (n - W64 (r.length : Int)) = (sint.Z (n - W64 (r.length : Int))).toNat := rfl
      rw [this, hN]; simp
    rw [hsn]
    have htl : (xs.take (n.toNat - r.length)).length = n.toNat - r.length := by
      simp only [List.length_take]; omega
    have hP : Pre (r0 ++ r) (xs.take (n.toNat - r.length)).length := by
      have := hPre (by omega); rwa [Nat.min_eq_right (by omega), ← htl] at this
    wp_apply _root_.Perennial.io.wp_reader_Read ri Pre S E (r0 ++ r) _
        (xs.take (n.toNat - r.length)) hP $$ [HS Hp1] as %k %err
        ⟨%ys, %Hk, Hp1, HS, #HE, %Hty⟩
    · iframe Hr HS Hp1
    try wp_auto
    have hys : ys.length ≤ n.toNat - r.length := by rw [← htl]; exact Hk.2
    have hk : k = W64 (ys.length : Int) := hkw k ys Hk.1 (by omega)
    subst hk
    iapply HΦ
    iexists ys
    isplitr
    · ipureintro; exact ⟨Hk.1, by omega⟩
    isplitl [Hp1 Hp2]
    · have e := ownSlice_combine (GF := GF) (V := w8) (n - W64 (r.length : Int)) p (DFrac.own 1)
        (ys ++ (xs.take (n.toNat - r.length)).drop ys.length)
        (xs.drop (sint.nat (n - W64 (r.length : Int)))) (W64 0) p.len
        ⟨by simp only [List.length_append, List.length_drop]; rw [htl, hsn]; omega, by decide,
          by omega, by omega⟩
      rw [hsn] at e
      have hxs : ys ++ (xs.take (n.toNat - r.length)).drop ys.length ++ xs.drop (n.toNat - r.length) =
          ys ++ xs.drop ys.length := by
        rw [List.append_assoc, List.drop_take]
        congr 1
        have e2 : xs.drop (n.toNat - r.length) =
            (xs.drop ys.length).drop (n.toNat - r.length - ys.length) := by
          rw [List.drop_drop]; congr 1; omega
        rw [e2, List.take_append_drop]
      rw [hxs] at e
      iapply ownSlice_trivial_slice_2
      iapply e $$ Hp1 Hp2
    isplitl [Hl HS]
    · rw [← hcons ys hys, ← List.append_assoc]
      iframe HS
      isplitl [Hl]
      · iexact Hl
      ipureintro; simp only [List.length_append]; omega
    isplitl
    · unfold _root_.Perennial.io.errAt
      icases HE with (%h | #h)
      · ileft; ipureintro; exact h
      · iright; imodintro; unfold io.limE; iright; rw [List.append_assoc]; iexact h
    · ipureintro; exact Hty
  · rw [hN, hpl] at Hif
    have hP : Pre (r0 ++ r) xs.length := by
      have := hPre (by omega); rwa [Nat.min_eq_left (by omega)] at this
    wp_apply _root_.Perennial.io.wp_reader_Read ri Pre S E (r0 ++ r) p xs hP
        $$ [HS Hp] as %k %err ⟨%ys, %Hk, Hp, HS, #HE, %Hty⟩
    · iframe Hr HS Hp
    try wp_auto
    have hys : ys.length ≤ n.toNat - r.length := by have := Hk.2; omega
    have hk : k = W64 (ys.length : Int) := hkw k ys Hk.1 (by omega)
    subst hk
    iapply HΦ
    iexists ys
    iframe Hp
    isplitr
    · ipureintro; exact Hk
    isplitl [Hl HS]
    · rw [← hcons ys hys, ← List.append_assoc]
      iframe HS
      isplitl [Hl]
      · iexact Hl
      ipureintro; simp only [List.length_append]; omega
    isplitl
    · unfold _root_.Perennial.io.errAt
      icases HE with (%h | #h)
      · ileft; ipureintro; exact h
      · iright; imodintro; unfold io.limE; iright; rw [List.append_assoc]; iexact h
    · ipureintro; exact Hty


/-- **The limited reader keeps the contract `limPre`, `limS`, `limE`** (see the file header). -/
theorem io.limReaderOkPre (Pre : List w8 → Nat → Prop) (l : Loc) (ri : GoInterfaceOk) (n : w64) (S : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (r0 : List w8) (eof : GoInterface)
    (hn : n.toNat < 2 ^ 63) (heof : _root_.Perennial.io.ptrTyped eof) :
    _root_.Perennial.io.readerOk ri Pre S E ∗
      globalAddr _root_.Perennial.io.EOF ↦□ eof ⊢
    _root_.Perennial.io.readerOk
      ⟨go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty, #l⟩ (io.limPre Pre n r0)
      (io.limS l ri n S r0) (io.limE eof n E r0) := by
  iintro ⟨#Hr, #Heof⟩
  unfold _root_.Perennial.io.readerOk
  imodintro
  iintro %r %p %xs %Φ
  imodintro
  iintro ⟨%hP, HS, Hp⟩ HΦ
  iapply (io.wp_limitedReader_Read Pre l ri n S E r0 eof hn heof r p xs hP) $$ [HS Hp] HΦ
  iframe HS Hp
  isplitl
  · unfold _root_.Perennial.io.readerOk; iexact Hr
  · iexact Heof

/-- The same over a reader without a condition on its calls. -/
theorem io.limReaderOk (l : Loc) (ri : GoInterfaceOk) (n : w64) (S : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (r0 : List w8) (eof : GoInterface)
    (hn : n.toNat < 2 ^ 63) (heof : _root_.Perennial.io.ptrTyped eof) :
    _root_.Perennial.io.readerOk ri (fun _ _ => True) S E ∗
      globalAddr _root_.Perennial.io.EOF ↦□ eof ⊢
    _root_.Perennial.io.readerOk
      ⟨go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty, #l⟩ (fun _ _ => True)
      (io.limS l ri n S r0) (io.limE eof n E r0) := by
  iintro H
  ihave #Hr := io.limReaderOkPre (fun _ _ => True) l ri n S E r0 eof hn heof $$ H
  unfold _root_.Perennial.io.readerOk
  imodintro
  iintro %r %p %xs %Φ
  imodintro
  iintro ⟨-, HS, Hp⟩ HΦ
  iapply Hr $$ %r %p %xs [HS Hp] HΦ
  iframe HS Hp
  ipureintro; intro _; trivial

end proof

end EtcdGrove
end Perennial
