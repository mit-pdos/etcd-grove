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

end proof

end EtcdGrove
end Perennial
