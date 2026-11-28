/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/batchTx__UnsafeForEach.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__UnsafeForEach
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
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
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


theorem backend.batchTx.UnsafeForEach.wp_proof
    (hB : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Bucket.spec (GF := GF) (hG := hG))
    (hfe : backend.unsafeForEach.spec (GF := GF) (hG := hG)) :
    backend.batchTx.UnsafeForEach.spec (GF := GF) (hG := hG) := by
  replace hB := bbolt.kvGlue_Tx__Bucket hB
  intro γ P W Pk b t st bk bi fn I E
  wp_start as ⟨#Hb, #Ht, Hw, #Hbk, HI, #Hf⟩
  unfold btW
  icases Hw with ⟨Htx, Hpend, ⟨%G, Hwtx⟩⟩
  iunfold ownWTxG at Hwtx
  unfold isBucket
  icases Hbk with ⟨%bo, %Hbo, #-, #HName, #-⟩
  subst Hbo
  wp_auto
  wp_apply HName as %ns #Hns
  wp_apply (hB st.tx γ.db 1 (wView st.C st.S G) ns bi.name DFrac.discard (fun _ => rfl)) $$ [$Hwtx $Hns]
    as %bkv ⟨Hwtx, -, Hbr⟩
  wp_apply (hfe st.tx γ.db 1 (wView st.C st.S G) bkv bi.name fn I E) $$ [Hwtx Hbr HI]
    as %err ⟨Hwtx, Hres⟩
  · iframe Hwtx HI
    isplitl [Hbr]
    · simp only [wView.proj_cur, wView.proj_gen]
      iexact Hbr
    iintro !> %i %e %k %v %He
    ihave #H := Hf $$ %G %i %e %k %v %He
    iunfold ownWTxG at H
    iexact H
  iapply HΦ
  iframe
  iexists G
  iunfold ownWTxG
  iexact Hwtx

end proof

end EtcdGrove
end Perennial
