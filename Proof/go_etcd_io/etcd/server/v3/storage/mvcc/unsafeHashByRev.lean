/-
The proof of `Spec/.../mvcc/unsafeHashByRev.lean` (#85, 2026-12-04): the hasher `newKVHasher` makes,
the walk's visitor writing each entry to it (`kvHasher.WriteKeyValue`, the key decoded: `bucketKeyOk`),
its `Hash()`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.unsafeHashByRev
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.newKVHasher
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.kvHasher__WriteKeyValue
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.kvHasher__Hash

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

theorem mvcc.unsafeHashByRev.wp_proof (hNew : mvcc.newKVHasher.spec (GF := GF) (hG := hG))
    (hWKV : mvcc.kvHasher.WriteKeyValue.spec (GF := GF) (hG := hG))
    (hHash : mvcc.kvHasher.Hash.spec (GF := GF) (hG := hG)) :
    mvcc.unsafeHashByRev.spec (GF := GF) (hG := hG) := by
  intro tx Tok es prev rev keep exactKeep dq K
  wp_start as ⟨#Hfe, %Hks, Htok, Hkeep⟩
  iunfold mvcc.keyForEach at Hfe
  icases Hfe with ⟨%ti, %Htx, #Hfe⟩
  subst Htx
  wp_auto
  wp_apply hNew as %hv0 ⟨Hok, %Hhv0⟩
  (try wp_auto)
  -- Setting exactKeep preserves the empty digest.
  ihave Hok : mvcc.kvHasherAt ({ hv0 with exactKeep' := exactKeep } : kvHasher) [] $$ [Hok]
  · iExactEq Hok; rfl
  have Hhv : ({ hv0 with exactKeep' := exactKeep } : kvHasher).keep' = keep := Hhv0.2.2
  generalize hinit : ({ hv0 with exactKeep' := exactKeep } : kvHasher) = hv at Hhv ⊢
  ihave #Hsch : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave Hsi : (go_etcd_io.etcd.server.v3.storage.schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hsch
  icases Hsi with ⟨-, -, -, ⟨%bK, #HKeyG, -⟩, -⟩
  wp_auto
  -- Before callback i, the hasher has digested exactly the first i entries.
  ihave #Hfe2 := Hfe $$ %bK %(fun i : Nat => iprop(h_ptr ↦ hv ∗
    mvcc.kvHasherAt hv (mvcc.kvHashBytes hv K (es.take i)) ∗ ownMap keep dq K))
    %(fun (_ : Nat) (_ : GoInterface) => iprop(⌜False⌝))
  wp_apply Hfe2 $$ [$HKeyG $Htok h Hok Hkeep] as %err ⟨Htok, Hr⟩
  · simp only [List.take_zero, mvcc.kvHashBytes_nil]
    iframe
    iintro !> %i %k %v %ks %vs %dk %dv %Hi
    iclear Hfe Hfe2
    wp_start as ⟨⟨Hh, Hok, Hkeep⟩, Hk, Hv⟩
    have Hkb : mvcc.bucketKeyOk k := Hks (k, v) (List.mem_of_getElem? Hi)
    wp_auto
    wp_apply (hWKV h_ptr hv keep dq K ks vs k v dk dv (mvcc.kvHashBytes hv K (es.take i)))
      $$ [$Hh $Hok $Hkeep $Hk $Hv]
      as ⟨Hh, Hok, Hkeep, Hk, Hv⟩
    · ipureintro; exact ⟨Hkb, Hhv⟩
    (try wp_auto)
    iapply HΦ
    iframe Hk Hv
    ileft
    isplitr
    · ipureintro; rfl
    rw [mvcc.kvHashBytes_take_succ Hi]
    iframe
  -- the visitor never fails (its error `nil`), so neither does the walk
  icases Hr with (⟨%Herr, Hh, Hok, Hkeep⟩ | ⟨%i, -, %hf⟩)
  rotate_left
  · exact hf.elim
  iclear Hfe Hfe2
  (try wp_auto)
  simp only [List.take_length] at *
  wp_apply (hHash h_ptr hv (mvcc.kvHashBytes hv K es)) $$ [$Hh $Hok] as %r ⟨-, -, %Hhash⟩
  (try wp_auto)
  iapply HΦ
  isplitr
  · ipureintro; exact Herr
  iframe Htok Hkeep
  ipureintro
  have hc : hv.compactRevision' = prev := by rw [← hinit]; exact Hhv0.1
  have hr : hv.revision' = rev := by rw [← hinit]; exact Hhv0.2.1
  exact ⟨Hhash.2.1.trans hc, Hhash.2.2.trans hr, hv, hc, hr, Hhv, by rw [← hinit], Hhash.1⟩

end proof

end EtcdGrove
end Perennial
