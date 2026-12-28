/-
The proof of `Spec/go_etcd_io/bbolt/DB__Begin.lean` (U5, `notes/bbolt-proof-plan.md`): the
internal `DB.Begin_err.spec` (the same function), its read post's synced mark sealed as `boltSynced` (B9).
-/
module

public import Spec.go_etcd_io.bbolt.DB__Begin
public import Proof.go_etcd_io.bbolt.DB__Begin_err
import all Spec.go_etcd_io.bbolt.ApiCrash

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

theorem DB.Begin_storage.wp_proof
    (wp_Begin_err : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], DB.Begin_err.spec (GF := GF) (hG := hG)) :
    DB.Begin_storage.spec (GF := GF) (hG := hG) := by
  intro _ _ _ nc db γ w Q q s m cl
  wp_start_folded as Hpre
  wp_apply wp_Begin_err false nc db γ w Q q s m cl $$ [Hpre] as %tx %err Hpost
  · cases w
    · isimp only [readGuard, Bool.false_eq_true, ↓reduceIte]
      isimp only [Bool.false_eq_true, ↓reduceIte] at Hpre
      icases Hpre with ⟨#Hb, Ht, Hau⟩
      iframe Hb Ht Hau
    · isimp only [↓reduceIte] at Hpre
      isimp only [↓reduceIte]
      iexact Hpre
  iapply HΦ
  cases w
  · isimp only [Bool.false_eq_true, ↓reduceIte] at Hpost
    isimp only [Bool.false_eq_true, ↓reduceIte]
    icases Hpost with (⟨%He, #Htd, %D, Ht, -, %ν, HQ, #Hsy⟩ | ⟨%he, #Hst, -, Herr⟩)
    · ileft
      isplitr
      · ipureintro; exact He
      iframe Htd
      iexists D
      iframe Ht
      iexists ν
      iframe HQ
      unfold boltSynced; iexact Hsy
    · iright; iframe %he Hst Herr
  · isimp only [↓reduceIte] at Hpost
    isimp only [↓reduceIte]
    iexact Hpost

theorem DB.Begin.wp_proof
    (hBegin : DB.Begin_storage.spec (GF := GF) (hG := hG)) :
    DB.Begin.spec (GF := GF) (hG := hG) := by
  intro _ _ _ nc db γ w Q q s m cl
  wp_start_folded as Hpre
  wp_apply hBegin nc db γ w Q q s m cl $$ Hpre as %tx %err Hpost
  iapply HΦ
  icases Hpost with (Hok | ⟨%he, #Hstorage, Hrest⟩)
  · ileft; iexact Hok
  iright; iframe Hrest
  isplitr
  · ipureintro; exact he
  iapply storageErr_fmt _ $$ Hstorage

end proof

end bbolt
end EtcdGrove
end Perennial
