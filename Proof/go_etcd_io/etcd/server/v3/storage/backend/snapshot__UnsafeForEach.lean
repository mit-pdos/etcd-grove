/- Snapshot reads use the open bbolt read transaction even after the writer commits. -/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.snapshot__UnsafeForEach
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.unsafeForEach
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt
public import Spec.go_etcd_io.bbolt.Tx__Bucket

@[expose] public section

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
/-- bbolt's canonical `Tx.Bucket` in the backend's vocabulary, at `theFs`, at any view. -/
private theorem bbolt.kvGlue_Tx__Bucket (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Bucket.spec (GF := GF) (hG := hG)) :
  ∀ (tx : Loc) (γ : DBNames) (q : Qp) (T : bbolt.TxView) (name : GoSlice) (n : GoString) (dq : DFrac),
  (T.rw = true → q = 1) →
  {{ txLive (GF := GF) tx γ q T ∗ name ↦*{dq} n }}
    (App (Val (tx @!! go.GoType.PointerType go_etcd_io.bbolt.Tx.ty @!! go!"Bucket")) (Val #name))
  {{ (b : Loc), RET #b; txLive tx γ q T ∗ name ↦*{dq} n ∗
      ((⌜T.cur.lookup n = none ∧ b = Loc.null⌝) ∨
       (⌜T.cur.lookup n ≠ none ∧ b ≠ Loc.null⌝ ∗ wBkt tx γ b n (T.gen n))) }} := by
  intro tx γ q T name n dq hq
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.txLive, backend.wBkt, onFs_none hfs]
    iintro %Φ ⟨H, -⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.txLive, backend.wBkt, onFs_some hfs]
    iintro %Φ ⟨Hl, Hn⟩ HΦ
    wp_apply (h tx γ q T name n dq) $$ [$Hl $Hn] as %b ⟨Hl, Hn, Hr⟩
    · ipureintro; exact hq
    iapply HΦ; iframe Hl Hn
    iexact Hr


theorem backend.snapshot.UnsafeForEach.wp_proof
    (hB : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Bucket.spec (GF := GF) (hG := hG))
    (visit : backend.unsafeForEach.spec (GF := GF) (hG := hG)) :
    backend.snapshot.UnsafeForEach.spec (GF := GF) (hG := hG) := by
  replace hB := bbolt.kvGlue_Tx__Bucket hB
  intro sp tx γ γd q D bk bi fn I E
  wp_start as ⟨#Ha, Hl, #Hb, HI, #Hf⟩
  iunfold snapAt at Ha
  icases Ha with ⟨%sc, %dc, %γsc, %γdc, #Htx, -⟩
  unfold isBucket
  icases Hb with ⟨%bo, %Hbo, #-, #HName, #-⟩
  subst Hbo
  wp_auto
  wp_apply HName as %ns #Hns
  wp_apply (hB tx γd q (bbolt.TxView.ro D) ns bi.name DFrac.discard (by simp [bbolt.TxView.ro])) $$ [$Hl $Hns]
    as %bkv ⟨Hl, -, Hbr⟩
  wp_apply (visit tx γd q (bbolt.TxView.ro D) bkv bi.name fn I E) $$ [$Hl $HI Hbr]
    as %err ⟨Hl, Hres⟩
  · isplitl [Hbr]
    · simp only [bbolt.TxView.ro.proj_cur, bbolt.TxView.ro.proj_gen]
      iexact Hbr
    rw [show (bbolt.TxView.ro D).cur = D from rfl]
    iframe #
  iapply HΦ
  iframe

end proof
end EtcdGrove
end Perennial
