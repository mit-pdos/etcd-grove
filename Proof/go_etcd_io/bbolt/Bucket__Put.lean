/-
The proof of `Spec/go_etcd_io/bbolt/Bucket__Put.lean` (U7k, `notes/bbolt-proof-plan.md`): a write
transaction's `Put`, `Write/PutWp`'s `wp_writer`. Its premise `hD1` (`gensOK`'s third clause,
maintainer 14) is discharged by `Inv/Tx`'s `gensOK_handle_bktLoc` (`gensOK`'s third clause).
-/
module

public import Spec.go_etcd_io.bbolt.Bucket__Put
public import Proof.go_etcd_io.bbolt.Write.PutWp
public import Proof.go_etcd_io.bbolt.Inv.Tx

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

theorem Bucket.Put_storage.wp_proof (hclone : cloneBytes.spec (GF := GF) (hG := hG))
    (hcur : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], Bucket.Cursor_i.spec (GF := GF) (hG := hG))
    (hseek : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], Cursor.seek_w.spec (GF := GF) (hG := hG))
    (hnode : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], Cursor.node.spec (GF := GF) (hG := hG))
    (hput : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], node.put.spec (GF := GF) (hG := hG))
    (hEq : bytes.Equal.spec (GF := GF) (hG := hG)) :
    Bucket.Put_storage.spec (GF := GF) (hG := hG) := by
  intro _ _ _ tx γ T b n m key value kb vb dk dv
  exact Write.Bucket.Put.wp_proofWriter hclone hcur hseek hnode hput hEq tx γ T b n m key value kb vb dk dv
    (fun X h => gensOK_handle_bktLoc T X h)

theorem Bucket.Put_fmt.wp_proof (hPut : Bucket.Put_storage.spec (GF := GF) (hG := hG)) :
    Bucket.Put_fmt.spec (GF := GF) (hG := hG) := by
  intro _ _ _ tx γ T b n m key value kb vb dk dv
  wp_start_folded as Hpre
  wp_apply hPut tx γ T b n m key value kb vb dk dv $$ Hpre as %err ⟨Hkey, Hres⟩
  iapply HΦ
  iframe Hkey
  split
  · next h =>
    icases Hres with ⟨%he, #Hstorage, H⟩
    iframe H
    isplitr
    · ipureintro; exact he
    iapply storageErr_fmt _ $$ Hstorage
  · next h => iexact Hres

theorem Bucket.Put.wp_proof (hPut : Bucket.Put_fmt.spec (GF := GF) (hG := hG)) :
    Bucket.Put.spec (GF := GF) (hG := hG) := by
  intro _ _ _ tx γ T b n m key value kb vb dk dv
  wp_start_folded as Hpre
  wp_apply hPut tx γ T b n m key value kb vb dk dv $$ Hpre as %err ⟨Hkey, Hres⟩
  iapply HΦ
  iframe Hkey
  split
  · next h =>
    icases Hres with ⟨%he, -, H⟩
    iframe H
    ipureintro; exact he
  · next h =>
    iexact Hres

end proof

end bbolt
end EtcdGrove
end Perennial
