/-
mvcc's lessor contract (`mvcc.isLessor`) and the txn package's (`txn.isTxnLessor`, with
`Lookup`) derived from the lessor's proofs (2026-10-13, unit 8). Lean-first (no Rocq
counterpart); see `InvLessor.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__GetLease
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Attach
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Detach
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__SetRangeDeleter
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Lookup
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Defs
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lease

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- **mvcc's lessor contract, of the real lessor**: the lessor at `lp` (`lessorInv`) is the
store's `isLessor` (its `GetLease`, `Attach`, `Detach`, `SetRangeDeleter`). -/
theorem isLessor_of_lessorInv
    (hGL : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (hAt : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (hDt : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (hSRD : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (lp : Loc) (γl : GName) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ lessorInv lp γl ⊢
      mvcc.isLessor (lessorIface lp) γl := by
  iintro ⟨#Hpkg, #Hinv⟩
  ihave #Hinv' := Hinv
  iunfold lessorInv at Hinv'
  icases Hinv' with ⟨%Hlp, #Hpin, -, -⟩
  iunfold mvcc.isLessor
  iexists lp
  isplitr
  · ipureintro; rfl
  iframe Hpin
  isplitr
  · iintro !> %item %L %I %w %Φ !> ⟨Hrd, Hown⟩ HΦ
    iapply (hGL lp γl item L I w) $$ [Hrd Hown] HΦ
    iframe Hpkg Hinv Hrd Hown
  isplitr
  · iintro !> %id %items %l %dq %L %I %w %Φ !> ⟨Hown, %Hws, %Hin, %Hl, %Hsh, Hitems⟩ HΦ
    iapply (hAt lp γl id items l dq L I w) $$ [Hown Hitems] HΦ
    iframe Hpkg Hinv Hown Hitems
    ipureintro; exact ⟨Hws, Hin, Hl, Hsh⟩
  isplitr
  · iintro !> %id %items %l %dq %L %I %w %Φ !> ⟨Hown, %Hws, %Hne, %Hl, Hitems⟩ HΦ
    iapply (hDt lp γl id items l dq L I w) $$ [Hown Hitems] HΦ
    iframe Hpkg Hinv Hown Hitems
    ipureintro; exact ⟨Hws, Hne, Hl⟩
  · iintro !> %f0 %f %Φ !> Hro HΦ
    iapply (hSRD lp γl f0 f) $$ [Hro] HΦ
    iframe Hpkg Hinv Hro

/-- **The txn package's lessor contract, of the real lessor**: mvcc's, and `Lookup(id)` by the
lease owner (`lessorUser γl L`) returns nil or a lease of the live set `L`. -/
theorem isTxnLessor_of_lessorInv
    (hGL : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (hAt : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (hDt : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (hSRD : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (lp : Loc) (γl : GName) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ lessorInv lp γl ⊢
      txn.isTxnLessor (lessorIface lp) γl := by
  iintro ⟨#Hpkg, #Hinv⟩
  iunfold txn.isTxnLessor
  isplitl []
  · iapply isLessor_of_lessorInv hGL hAt hDt hSRD lp γl $$ [$Hpkg $Hinv]
  iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty, #lp⟩
  isplitr
  · ipureintro; rfl
  ihave #Hinv' := Hinv
  iunfold lessorInv at Hinv'
  icases Hinv' with ⟨%Hlp, #Hpin, -, #Hrdi⟩
  isplitl []; rotate_left
  · iunfold winWitOk
    iintro !> %L %I %w Hown
    iapply (win_wit γl L I w ⊤ (by simp)) $$ [$Hrdi $Hown]
  iintro !> %id %L %I %w %Φ !> Hu HΦ
  iunfold lessorUserW at Hu
  icases Hu with ⟨Hown, Hrdo, Hrvk⟩
  iunfold lessorRdOf at Hrdo
  icases Hrdo with ⟨%lp', #Hpin', Hrd⟩
  ihave %Heq := lessorPin_agree γl lp lp' $$ [$Hpin $Hpin']
  subst Heq
  ihave ⟨Hown, #Hlb⟩ := leaseOwnW_lb γl L I w $$ Hown
  iapply (hLk lp γl id 0 (some (L, I)) w) $$ [Hrd Hown]
  · iframe Hpkg Hinv Hrd Hlb; rw [lookupViewW_some]; iexact Hown
  iintro !> %l ⟨Hrd, -, Ho⟩
  ihave ⟨%Hl, Ho⟩ : iprop(⌜l = null ↔ id ∉ L⌝ ∗
      ((⌜l = null⌝ ∗ leaseOwnW γl L I w) ∨ leaseOwnOpenW γl L I id l w)) $$ [Ho]
  · rw [← lookupViewAfterW_some]; iexact Ho
  iapply HΦ
  isplitl [Hrd Ho Hrvk]
  · iunfold lessorUserOpenW
    icases Ho with (⟨%Hn, Hown⟩ | Ho)
    · ileft
      isplitr
      · ipureintro; exact Hn
      iunfold lessorUserW; iframe Hown Hrvk
      iunfold lessorRdOf; iexists lp; iframe Hpin Hrd
    · iright; iframe Ho Hrvk
      iunfold lessorRdOf; iexists lp; iframe Hpin Hrd
  ipureintro; exact Hl

end proof

end lease
end EtcdGrove
end Perennial
