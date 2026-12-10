/-
`membership.RaftCluster.Members` (`cluster.go`: under `c`'s mutex, a clone of each member, sorted
by id). Lean-first (no Rocq counterpart); unit P1b (2026-10-14): `isRaftCluster`, and the
result's members; (#85 A9, 2026-12-10, coordinator-E #85 7590459570 Q3) the clones with their values, and,
with no member removed, exactly the lock's (`membersExactOk`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MemberVals

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `c.Members()` (`c` a cluster at the URLs `U`, `isRaftClusterGU`) returns a slice of fresh members,
owned with their values (`memberOwnV`: `Clone` copies the fields), each with its attribute addresses
non-null (`ownMember`'s); and, at the removed map `rm` the lock held (of which the side condition gives
`Pr`): if no member is removed, the members exactly `U`'s, in increasing id order (`MembersByID`), each
with `U`'s peer URLs (`membersExactOk`; the lock invariant's `memExactStatic`, I5). -/
abbrev membership.RaftCluster.Members.spec : Prop :=
  -- (D43 M4, 2026-10-26) at any side condition of the lock invariant (`isRaftClusterGU`)
  ∀ (c : Loc) (RM : membership.RcSide GF) (U : w64 → Option (List GoString)) (Pr : GMap w64 Bool → Prop),
  (∀ lid ms mem rm, RM lid ms mem rm ⊢ ⌜Pr rm⌝ ∗ RM lid ms mem rm) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftClusterGU c RM U }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"Members")) (Val #()))
  {{ (sl : GoSlice), RET #sl; ∃ l : List (Loc × apply.MemberM), sl ↦* l.map Prod.fst ∗
      ([∗list] p ∈ l, membership.memberOwnV p.1 p.2) ∗
      ⌜(∀ p ∈ l, membership.mRaftAttrAddr p.1 ≠ null ∧ membership.mAttrAddr p.1 ≠ null) ∧
        ∃ rm, Pr rm ∧ (rm = ∅ → membership.membersExactOk U l)⌝ }}

/-- At any side condition, owned members (`membersAt`). -/
theorem membership.RaftCluster.Members.spec_G (h : membership.RaftCluster.Members.spec (GF := GF) (hG := hG))
    (c : Loc) (RM : membership.RcSide GF) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗ membership.isRaftClusterG c RM }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"Members")) (Val #()))
  {{ (sl : GoSlice), RET #sl; ∃ ms : List Loc, membership.membersAt sl ms }} := by
  iintro %Φ ⟨#Hpkg, Hrc⟩ HΦ
  iunfold membership.isRaftClusterG at Hrc
  icases Hrc with ⟨%U, Hrc⟩
  iapply (h c RM U (fun _ => True) (fun lid ms mem rm => by
    iintro H
    isplitr
    · ipureintro; trivial
    iexact H)) $$ [Hrc]
  · iframe Hpkg Hrc
  iintro %sl
  inext
  iintro ⟨%l, Hsl, Hl, %Hp⟩
  iapply HΦ
  iexists l.map Prod.fst
  iunfold membership.membersAt
  iframe Hsl
  iapply (membership.membersOwnV_own l Hp.1) $$ Hl

/-- The static cluster's (`isRaftCluster`, `isRaftCluster_static`). -/
theorem membership.RaftCluster.Members.spec_static (h : membership.RaftCluster.Members.spec (GF := GF) (hG := hG))
    (c : Loc) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗ membership.isRaftCluster c }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"Members")) (Val #()))
  {{ (sl : GoSlice), RET #sl; ∃ ms : List Loc, membership.membersAt sl ms }} := by
  rw [(membership.isRaftCluster_static c).to_eq]
  exact membership.RaftCluster.Members.spec_G h c _

/-- **The static cluster at the URLs `U`** (`isRaftClusterU`; #85 A9): no member removed, so the members
exactly `U`'s (`membersExactOk`). -/
theorem membership.RaftCluster.Members.spec_staticU (h : membership.RaftCluster.Members.spec (GF := GF) (hG := hG))
    (c : Loc) (U : w64 → Option (List GoString)) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗ membership.isRaftClusterU c U }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"Members")) (Val #()))
  {{ (sl : GoSlice), RET #sl; ∃ l : List (Loc × apply.MemberM), sl ↦* l.map Prod.fst ∗
      ([∗list] p ∈ l, membership.memberOwnV p.1 p.2) ∗
      ⌜(∀ p ∈ l, membership.mRaftAttrAddr p.1 ≠ null ∧ membership.mAttrAddr p.1 ≠ null) ∧
        membership.membersExactOk U l⌝ }} := by
  rw [(membership.isRaftClusterU_static c U).to_eq]
  iintro %Φ Hpre HΦ
  iapply (h c membership.rcStatic U (fun rm => rm = ∅)
    (fun lid ms mem rm => by
      unfold membership.rcStatic
      iintro %H
      isplitr <;> ipureintro
      · exact H.2.1
      · exact H)) $$ Hpre
  iintro %sl
  inext
  iintro ⟨%l, Hsl, Hl, %Hp⟩
  obtain ⟨hn, rm, hrm, hex⟩ := Hp
  iapply HΦ
  iexists l
  iframe Hsl Hl
  ipureintro; exact ⟨hn, hex hrm⟩

end spec

end EtcdGrove
end Perennial
