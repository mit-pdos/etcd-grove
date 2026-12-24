/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/snapshot__WriteTo.lean` (S4b, 2026-11-18;
until then a trust-boundary axiom, D22 S-f): `snapshot.WriteTo` is bbolt's `Tx.WriteTo`, promoted
(`s.Tx.WriteTo(w)`), over the snapshot's read transaction (`snapOpenQ`'s `txLive`); bbolt's
`boltImage` is the backend's. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.snapshot__WriteTo
public import Spec.go_etcd_io.bbolt.Tx__WriteTo

@[expose] public section

set_option linter.iris.dupNamespace false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [go_etcd_io.bbolt.Assumptions]

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- bbolt's `Tx.WriteTo` in the backend's vocabulary, at `theFs`. -/
private theorem bbolt.kvGlue_TxWriteTo (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.WriteTo.spec (GF := GF) (hG := hG)) :
  ∀ (tx : Loc) (γ : DBNames) (q : Qp) (D : backend.Data) (w : GoInterfaceOk)
    (Wr : Bool → List w8 → IProp GF) (c : Bool) (bs₀ : List w8) (T : Nat),
  io.writerPlain w →
  {{ txLive (GF := GF) tx γ q (bbolt.TxView.ro D) ∗ onFs (bbolt.boltTxLe tx γ T) ∗
      writerOk w Wr http.errStrOk ∗ Wr c bs₀ }}
    (App (Val (tx @!! go.GoType.PointerType go_etcd_io.bbolt.Tx.ty @!! go!"WriteTo")) (Val #(GoInterface.ok w)))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      ∃ bs : List w8, txLive tx γ q (bbolt.TxView.ro D) ∗ Wr true (bs₀ ++ bs) ∗
        ⌜err = GoInterface.nil → backend.boltImage bs D ∧ backend.boltImageLe bs T⌝ ∗
        http.errStrOk err }} := by
  intro tx γ q D w Wr c bs₀ T hw
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.txLive, onFs_none hfs]
    iintro %Φ ⟨H, -⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.txLive, onFs_some hfs]
    iintro %Φ ⟨Hl, #Hle, #Hw, HW⟩ HΦ
    -- (#88 W3e) bbolt's `Tx.WriteTo` takes the writer bounded by the image's size: an unbounded one is
    -- (`io.writerOk_le`), its state kept past `bs₀` (`io.writerOk_pre`) so that a failed `Write`'s broken
    -- state, a prefix of the chunk written after some `out`, is a write after `bs₀`
    ihave #Hw := io.writerOk_pre w Wr http.errStrOk bs₀ $$ Hw
    ihave #Hw := io.writerOk_le w (bs₀.length + bbolt.boltMaxMapSize) _ http.errStrOk $$ Hw
    ihave HW : (Wr c bs₀ ∗ ⌜bs₀ <+: bs₀⌝ : IProp GF) $$ [HW]
    · iframe HW; ipureintro; exact List.prefix_refl _
    wp_apply (h tx γ q D w _ _ c bs₀ T hw) $$ [$Hl $Hle $Hw $HW] as %n %err ⟨Hl, Hr⟩
    iapply HΦ
    icases Hr with (⟨%bs, ⟨HW, -⟩, %He⟩ | ⟨%He, #HE, Hr⟩)
    · iexists bs
      iframe Hl HW
      isplitr
      · ipureintro; intro _; exact ⟨He.2.1, He.2.2.1⟩
      rw [He.1]; iapply http.errStrOk_nil
    · ihave ⟨%bs, HW⟩ : (∃ bs : List w8, Wr true (bs₀ ++ bs)) $$ [Hr]
      · icases Hr with (⟨%bs, HW, -⟩ | ⟨%out, %xs, %k, %hk, HW, %hpre⟩)
        · iexists bs; iexact HW
        · obtain ⟨t, ht⟩ := hpre
          iexists t
          rw [ht]
          iexact HW
      iexists bs
      iframe Hl HW
      isplitr
      · ipureintro; intro h0; exact absurd h0 He
      iexact HE

/-- `s.WriteTo(w)`: `s.Tx.WriteTo(w)` of the snapshot's read transaction. -/
theorem backend.snapshot.WriteTo.wp_proof
    (hWT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.WriteTo.spec (GF := GF) (hG := hG)) :
    backend.snapshot.WriteTo.spec (GF := GF) (hG := hG) := by
  replace hWT := bbolt.kvGlue_TxWriteTo hWT
  intro sp D γ q w Wr c bs₀ T hw
  wp_start as ⟨Hs, #Hw, HW⟩
  iunfold snapOpenLe at Hs
  icases Hs with ⟨%tx, %γd, #Ha, Hg, Hl, #Hle⟩
  ihave #Ha' := Ha
  iunfold snapAt at Ha'
  icases Ha' with ⟨%sc, %dc, %γsc, %γdc, #Htx, -, -, -, -, -⟩
  wp_auto
  wp_apply (hWT tx γd q D w Wr c bs₀ T hw) $$ [$Hl $Hle $Hw $HW] as %n %err ⟨%bs, Hl, HW, %Himg, #HE⟩
  iapply HΦ
  iexists bs
  iframe HW HE %Himg
  unfold snapOpenLe
  iexists tx, γd
  iframe Ha Hg Hl Hle

/-- Carry a transaction measurement through all writes, including a failed write. -/
private theorem writer_frame (w : GoInterfaceOk) (size : Nat)
    (Wr : Bool → List w8 → IProp GF) (B : List w8 → List w8 → IProp GF)
    (ok : List w8 → Prop) (P : IProp GF) :
    io.writerOkLeIf w size Wr B http.errStrOk ok ⊢
      io.writerOkLeIf w size (fun c bs => iprop(Wr c bs ∗ P))
        (fun out xs => iprop(B out xs ∗ P)) http.errStrOk ok := by
  unfold io.writerOkLeIf
  iintro #Hw !> %p %dq %chunk %bs %c %h %Φ !> ⟨Hp, HWr, HP⟩ HΦ
  iapply Hw $$ %p %dq %chunk %bs %c %h [Hp HWr]
  · iframe Hp HWr
  inext
  iintro %n %err ⟨Hp, Hr⟩
  iapply HΦ
  try dsimp only
  iframe Hp
  icases Hr with (⟨%hs, HWr⟩ | ⟨%hne, Hfmt, HE, Hr⟩)
  · ileft; iframe HWr HP %hs
  iright
  iframe Hfmt HE %hne
  icases Hr with (⟨%hlt, HB⟩ | ⟨%heq, HWr⟩)
  · ileft; iframe HB HP %hlt
  iright; iframe HWr HP %heq

/-- The reserved size is fixed before forking. Use it once when the writer sees
the first offer, then again to recover the exact length on return. -/
theorem backend.snapshot.WriteTo.wp_proofExact
    (hWT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.WriteTo.specExact (GF := GF) (hG := hG))
    (F : IProp GF := threadTokFrom 1) :
    backend.snapshot.WriteTo.specExact (GF := GF) (hG := hG) F := by
  intro sp D γ q T size w Wr B hw
  wp_start as ⟨Hs, #Hw, HW⟩
  iunfold measuredShare at Hs
  icases Hs with ⟨%tx, %γd, #Ha, Hg, Hl, Hm, #Hle⟩
  ihave #Ha' := Ha
  iunfold snapAt at Ha'
  icases Ha' with ⟨%sc, %dc, %γsc, %γdc, #Htx, -, -, -, -, -⟩
  wp_auto
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [txLive, onFs_none hfs]
    iexfalso; iexact Hl
  · have hs := (txLive_split_half (GF := GF) tx γd q (bbolt.TxView.ro D)).2
    simp only [txLive, onFs_some hfs] at hs ⊢
    let M := bbolt.Tx.Size.specExact.measured tx size
      (bbolt.boltTx (GF := GF) tx γd q.half (bbolt.TxView.ro D))
    wp_apply (hWT tx γd q.half D w (fun c bs => iprop(Wr c bs ∗ M))
        (fun out xs => iprop(B out xs ∗ M)) false [] T hw)
      $$ [$Hl $Hle Hm HW] as %n %err ⟨%s, Hs, Hr⟩
    · iintro %s %P %_ Hs
      icases bbolt.Tx.Size.specExact.measured.agree_keep tx s size _ _ $$ [$Hs $Hm] with
        ⟨Hs, Hm, %he⟩
      subst s
      ihave HP := bbolt.Tx.Size.specExact.measured.release tx size P $$ Hs
      simp only [List.length_nil, Nat.zero_add, List.drop_zero, M]
      iframe HP HW Hm
      simp only [backend.boltImage, backend.boltImageLe]
      iapply writer_frame w size Wr B _ M $$ Hw
    simp only [List.nil_append, List.length_nil, Nat.zero_add]
    ihave ⟨Hm, Hr⟩ : (M ∗
        ((∃ bs : List w8, Wr true bs ∗
          ⌜err = GoInterface.nil ∧ boltImage bs D ∧ boltImageLe bs T ∧ bs.length = s⌝) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ http.errStrOk err ∗
          ((∃ bs : List w8, Wr true bs ∗ ⌜bs.length < s⌝) ∨
           (∃ out xs : List w8, B out xs ∗ ⌜out.length + xs.length ≤ s⌝)))) : IProp GF) $$ [Hr]
    · icases Hr with (⟨%bs, ⟨HW, Hm⟩, %h⟩ | ⟨%hne, HE, Hr⟩)
      · iframe Hm; ileft; iexists bs
        iframe HW
        ipureintro; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      icases Hr with (⟨%bs, ⟨HW, Hm⟩, %hlt⟩ | ⟨%out, %xs, ⟨HB, Hm⟩, %hle⟩)
      · iframe Hm; iright; iframe HE %hne
        ileft; iexists bs; iframe HW %hlt
      · iframe Hm; iright; iframe HE %hne
        iright; iexists out, xs; iframe HB %hle
    icases bbolt.Tx.Size.specExact.measured.agree tx s size _ _ $$ [$Hs $Hm] with
      ⟨Hl, Hm, %he⟩
    subst s
    iapply HΦ
    iframe Hr
    unfold snapOpenLe
    iexists tx, γd
    simp only [txLive, onFs_some hfs]
    iframe Ha Hg Hle
    iapply hs; iframe Hl Hm

end proof

end EtcdGrove
end Perennial
