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
  -- `h.exactKeep = exactKeep`: the hasher with the flag set (`kvHasherOk` reads only its `hash`)
  ihave Hok : mvcc.kvHasherOk ({ hv0 with exactKeep' := exactKeep } : kvHasher) $$ [Hok]
  · iunfold mvcc.kvHasherOk; iexists []; iExactEq Hok; rfl
  have Hhv : ({ hv0 with exactKeep' := exactKeep } : kvHasher).keep' = keep := Hhv0.2.2
  generalize ({ hv0 with exactKeep' := exactKeep } : kvHasher) = hv at Hhv ⊢
  ihave #Hsch : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave Hsi : (go_etcd_io.etcd.server.v3.storage.schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hsch
  icases Hsi with ⟨-, -, -, ⟨%bK, #HKeyG, -⟩, -⟩
  wp_auto
  ihave #Hfe2 := Hfe $$ %bK %(fun (_ : Nat) => iprop(h_ptr ↦ hv ∗ mvcc.kvHasherOk hv ∗ ownMap keep dq K))
    %(fun (_ : Nat) (_ : GoInterface) => iprop(⌜False⌝))
  wp_apply Hfe2 $$ [$HKeyG $Htok h Hok Hkeep] as %err ⟨Htok, Hr⟩
  · simp only
    iframe
    iintro !> %i %k %v %ks %vs %dk %dv %Hi
    iclear Hfe Hfe2
    wp_start as ⟨⟨Hh, Hok, Hkeep⟩, Hk, Hv⟩
    have Hkb : mvcc.bucketKeyOk k := Hks (k, v) (List.mem_of_getElem? Hi)
    wp_auto
    iunfold mvcc.kvHasherOk at Hok
    icases Hok with ⟨%bs, Hok⟩
    wp_apply (hWKV h_ptr hv keep dq K ks vs k v dk dv bs) $$ [$Hh $Hok $Hkeep $Hk $Hv]
      as ⟨Hh, Hok, Hkeep, Hk, Hv⟩
    · ipureintro; exact ⟨Hkb, Hhv⟩
    ihave Hok : mvcc.kvHasherOk hv $$ [Hok]
    · iunfold mvcc.kvHasherOk; iexists _; iexact Hok
    (try wp_auto)
    iapply HΦ
    iframe Hk Hv
    ileft
    isplitr
    · ipureintro; rfl
    iframe
  -- the visitor never fails (its error `nil`), so neither does the walk
  icases Hr with (⟨%Herr, Hh, Hok, Hkeep⟩ | ⟨%i, -, %hf⟩)
  rotate_left
  · exact hf.elim
  iclear Hfe Hfe2
  (try wp_auto)
  iunfold mvcc.kvHasherOk at Hok
  icases Hok with ⟨%bs, Hok⟩
  wp_apply (hHash h_ptr hv bs) $$ [$Hh $Hok] as %r ⟨Hh, Hok, -⟩
  ihave Hok : mvcc.kvHasherOk hv $$ [Hok]
  · iunfold mvcc.kvHasherOk; iexists _; iexact Hok
  (try wp_auto)
  iapply HΦ
  isplitr
  · ipureintro; exact Herr
  iframe Htok Hkeep

end proof

end EtcdGrove
end Perennial
