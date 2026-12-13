/-
**`membersRead_persist`**, moved out of the proof module `buildConfStateFromV3store.lean` unchanged (name and statement)
so that the defs module `MetaReadRBackend` can use it without importing a proof (CLAUDE.md, "Import tiers"; robust-int
round 2, 2026-12-12). I-B: the member records the backend read hands back, made read-only. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.buildConfStateFromV3store
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.NewMembershipBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.confStateFromMembers


@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.raft.v3

section membersRead
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The read members' IDs and learner flags, made read-only**: each record of the backend's read at `bk`
(`membership.membersRead`) has its key as its ID and `membership.learnerOfBk bk` of it as its flag. -/
theorem membersRead_persist (mp : Loc) (bk : GMap GoString backend.BktData) :
    membership.membersRead (GF := GF) mp (membership.membersOfBk bk).1 ⊢ |==> ∃ ml : GMap w64 Loc,
      mp ↦$ ml ∗ ⌜∀ k, (ml !! k).isSome = ((membership.membersOfBk bk).1 !! k).isSome⌝ ∗
      □ (∀ (key : w64) (p : Loc), ⌜ml !! key = some p⌝ -∗
        membership.mIDAddr p ↦□ id key ∗ membership.mIsLearnerAddr p ↦□ membership.learnerOfBk bk key) := by
  iintro Hr
  iunfold membership.membersRead at Hr
  icases Hr with ⟨%ml, Hmp, %hdom, Hbig⟩
  imod (big_sepM_mono_bupd
    (fun k l => iprop(∃ (pus : List GoString) (il : Bool),
      ⌜(membership.membersOfBk bk).1 !! k = some (pus, il)⌝ ∗ membership.memberReadAt (GF := GF) l k pus il))
    (fun k l => iprop(membership.mIDAddr l ↦□ id k ∗
      membership.mIsLearnerAddr l ↦□ membership.learnerOfBk bk k))
    ml (emp : IProp GF)) $$ [] [Hbig] with ⟨-, #Hbig⟩
  · iintro !> %k %l %_ ⟨-, %pus, %il, %hk, Hm⟩
    iunfold membership.memberReadAt at Hm
    icases Hm with ⟨%pu, %_, Hid, -, -, Hil⟩
    ipersist Hid
    ipersist Hil
    have hl : membership.learnerOfBk bk k = il := by
      unfold membership.learnerOfBk; rw [hk]; rfl
    rw [hl]
    imodintro
    isplitr; · iempintro
    simp only [id]
    iframe Hid Hil
  · isplitr; · iempintro
    iexact Hbig
  imodintro
  iexists ml
  iframe Hmp
  isplitr; · ipureintro; exact hdom
  iintro !> %key %p %hp
  iapply (BigSepM.bigSepM_lookup (Φ := fun k l => iprop(membership.mIDAddr l ↦□ id k ∗
      membership.mIsLearnerAddr l ↦□ membership.learnerOfBk bk k)) hp) $$ Hbig


end membersRead

end EtcdGrove
end Perennial
