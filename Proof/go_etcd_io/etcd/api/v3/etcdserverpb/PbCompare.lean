/-
**`etcdserverpb.Compare` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbCmpC`, and its owned predicates `pbCmpO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbCmpC` and `PbOwnedOk pbCmpC pbCmpO` are proved (`PbCompareCodecOk.lean`).

- **Frozen** (`cmpRoC l c`): the visible fields `↦□` (`cmpCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `cmpSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`cmpOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`cmpOwnC_intro`).
- **Decoded** (`cmpDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `cmpDecSt_own` makes it the owned object.
- **The oneof** (`cmpTUAt iv dq db t`, the batch's oneof shape: `notes/decisions.md`, "stage S4.3 batch C"):
  the interface `TargetUnion` holds `nil` for an unset oneof, else a non-nil pointer to the set member's
  wrapper struct (`*Compare_Version`, ...), its field at `dq` (`□` frozen, any fraction owned, `1` while
  decoded: the decoder writes into a wrapper of the same member in place) and a `value`'s bytes at `db`. A
  typed nil wrapper (which the encoder skips) is not an object of any content: neither the decoder nor
  `Clone` makes one, and a client's literal holds `nil` or a wrapper. The store (`cmpTree`) leaves the oneof
  unset (`VTree` has no interface node), so `Sat` at a model with a member set is not provable, as at
  one with unknown fields.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompareWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbBytesNil

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.Compare :=
  ⟨etcdserverpb.Compare.ty⟩

namespace EtcdPb

/-! ## The oneof's member types are distinct -/

theorem cmpTy_version_createRevision [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_Version.ty = go.GoType.PointerType etcdserverpb.Compare_CreateRevision.ty) = False := by
  unfold etcdserverpb.Compare_Version.ty etcdserverpb.Compare_CreateRevision.ty; simp

theorem cmpTy_version_modRevision [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_Version.ty = go.GoType.PointerType etcdserverpb.Compare_ModRevision.ty) = False := by
  unfold etcdserverpb.Compare_Version.ty etcdserverpb.Compare_ModRevision.ty; simp

theorem cmpTy_version_value [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_Version.ty = go.GoType.PointerType etcdserverpb.Compare_Value.ty) = False := by
  unfold etcdserverpb.Compare_Version.ty etcdserverpb.Compare_Value.ty; simp

theorem cmpTy_version_lease [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_Version.ty = go.GoType.PointerType etcdserverpb.Compare_Lease.ty) = False := by
  unfold etcdserverpb.Compare_Version.ty etcdserverpb.Compare_Lease.ty; simp

theorem cmpTy_createRevision_version [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_CreateRevision.ty = go.GoType.PointerType etcdserverpb.Compare_Version.ty) = False := by
  unfold etcdserverpb.Compare_CreateRevision.ty etcdserverpb.Compare_Version.ty; simp

theorem cmpTy_createRevision_modRevision [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_CreateRevision.ty = go.GoType.PointerType etcdserverpb.Compare_ModRevision.ty) = False := by
  unfold etcdserverpb.Compare_CreateRevision.ty etcdserverpb.Compare_ModRevision.ty; simp

theorem cmpTy_createRevision_value [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_CreateRevision.ty = go.GoType.PointerType etcdserverpb.Compare_Value.ty) = False := by
  unfold etcdserverpb.Compare_CreateRevision.ty etcdserverpb.Compare_Value.ty; simp

theorem cmpTy_createRevision_lease [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_CreateRevision.ty = go.GoType.PointerType etcdserverpb.Compare_Lease.ty) = False := by
  unfold etcdserverpb.Compare_CreateRevision.ty etcdserverpb.Compare_Lease.ty; simp

theorem cmpTy_modRevision_version [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_ModRevision.ty = go.GoType.PointerType etcdserverpb.Compare_Version.ty) = False := by
  unfold etcdserverpb.Compare_ModRevision.ty etcdserverpb.Compare_Version.ty; simp

theorem cmpTy_modRevision_createRevision [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_ModRevision.ty = go.GoType.PointerType etcdserverpb.Compare_CreateRevision.ty) = False := by
  unfold etcdserverpb.Compare_ModRevision.ty etcdserverpb.Compare_CreateRevision.ty; simp

theorem cmpTy_modRevision_value [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_ModRevision.ty = go.GoType.PointerType etcdserverpb.Compare_Value.ty) = False := by
  unfold etcdserverpb.Compare_ModRevision.ty etcdserverpb.Compare_Value.ty; simp

theorem cmpTy_modRevision_lease [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_ModRevision.ty = go.GoType.PointerType etcdserverpb.Compare_Lease.ty) = False := by
  unfold etcdserverpb.Compare_ModRevision.ty etcdserverpb.Compare_Lease.ty; simp

theorem cmpTy_value_version [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_Value.ty = go.GoType.PointerType etcdserverpb.Compare_Version.ty) = False := by
  unfold etcdserverpb.Compare_Value.ty etcdserverpb.Compare_Version.ty; simp

theorem cmpTy_value_createRevision [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_Value.ty = go.GoType.PointerType etcdserverpb.Compare_CreateRevision.ty) = False := by
  unfold etcdserverpb.Compare_Value.ty etcdserverpb.Compare_CreateRevision.ty; simp

theorem cmpTy_value_modRevision [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_Value.ty = go.GoType.PointerType etcdserverpb.Compare_ModRevision.ty) = False := by
  unfold etcdserverpb.Compare_Value.ty etcdserverpb.Compare_ModRevision.ty; simp

theorem cmpTy_value_lease [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_Value.ty = go.GoType.PointerType etcdserverpb.Compare_Lease.ty) = False := by
  unfold etcdserverpb.Compare_Value.ty etcdserverpb.Compare_Lease.ty; simp

theorem cmpTy_lease_version [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_Lease.ty = go.GoType.PointerType etcdserverpb.Compare_Version.ty) = False := by
  unfold etcdserverpb.Compare_Lease.ty etcdserverpb.Compare_Version.ty; simp

theorem cmpTy_lease_createRevision [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_Lease.ty = go.GoType.PointerType etcdserverpb.Compare_CreateRevision.ty) = False := by
  unfold etcdserverpb.Compare_Lease.ty etcdserverpb.Compare_CreateRevision.ty; simp

theorem cmpTy_lease_modRevision [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_Lease.ty = go.GoType.PointerType etcdserverpb.Compare_ModRevision.ty) = False := by
  unfold etcdserverpb.Compare_Lease.ty etcdserverpb.Compare_ModRevision.ty; simp

theorem cmpTy_lease_value [GooseExts] [GoGlobalContext] :
    (go.GoType.PointerType etcdserverpb.Compare_Lease.ty = go.GoType.PointerType etcdserverpb.Compare_Value.ty) = False := by
  unfold etcdserverpb.Compare_Lease.ty etcdserverpb.Compare_Value.ty; simp

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The oneof `TargetUnion` holding the member `t`** (see the file header): its wrapper's field at `dq`,
a `value`'s bytes at `db`. -/
def cmpTUAt (iv : GoInterface) (dq db : DFrac) : Option CmpTU → IProp GF
  | none => iprop(⌜iv = interface.nil⌝)
  | some (.version v) => iprop(∃ p : Loc, ⌜iv = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Version.ty) #p ∧ p ≠ null⌝ ∗
      p.[etcdserverpb.Compare_Version, go!"Version"] ↦{dq} v)
  | some (.createRevision v) => iprop(∃ p : Loc, ⌜iv = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_CreateRevision.ty) #p ∧ p ≠ null⌝ ∗
      p.[etcdserverpb.Compare_CreateRevision, go!"CreateRevision"] ↦{dq} v)
  | some (.modRevision v) => iprop(∃ p : Loc, ⌜iv = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_ModRevision.ty) #p ∧ p ≠ null⌝ ∗
      p.[etcdserverpb.Compare_ModRevision, go!"ModRevision"] ↦{dq} v)
  | some (.value bs) => iprop(∃ (p : Loc) (s : GoSlice), ⌜iv = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Value.ty) #p ∧ p ≠ null⌝ ∗
      p.[etcdserverpb.Compare_Value, go!"Value"] ↦{dq} s ∗ s ↦*{db} bs)
  | some (.lease v) => iprop(∃ p : Loc, ⌜iv = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Lease.ty) #p ∧ p ≠ null⌝ ∗
      p.[etcdserverpb.Compare_Lease, go!"Lease"] ↦{dq} v)

instance cmpTUAt_persistent (iv : GoInterface) (t : Option CmpTU) :
    Persistent (cmpTUAt (GF := GF) iv DFrac.discard DFrac.discard t) := by
  rcases t with _ | (v | v | v | bs | v) <;> unfold cmpTUAt <;> infer_instance

instance cmpTUAt_timeless (iv : GoInterface) (dq db : DFrac) (t : Option CmpTU) :
    Timeless (cmpTUAt (GF := GF) iv dq db t) := by
  rcases t with _ | (v | v | v | bs | v) <;> unfold cmpTUAt <;> infer_instance

/-- **A `*Compare`'s visible fields at `dq`**, the bytes fields' slices and the oneof's interface. -/
def cmpFields (l : Loc) (dq : DFrac) (s3 s4 : GoSlice) (iv : GoInterface) (c : CmpC) : IProp GF :=
  iprop(l.[etcdserverpb.Compare, go!"Result"] ↦{dq} c.result ∗
    l.[etcdserverpb.Compare, go!"Target"] ↦{dq} c.target ∗
    l.[etcdserverpb.Compare, go!"Key"] ↦{dq} s3 ∗
    l.[etcdserverpb.Compare, go!"RangeEnd"] ↦{dq} s4 ∗
    l.[etcdserverpb.Compare, go!"TargetUnion"] ↦{dq} iv)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def cmpCells (l : Loc) (c : CmpC) : IProp GF :=
  iprop(∃ (s3 s4 : GoSlice) (iv : GoInterface), cmpFields l DFrac.discard s3 s4 iv c ∗ s3 ↦*□ c.key ∗
    s4 ↦*□ c.rangeEnd ∗ cmpTUAt iv DFrac.discard DFrac.discard c.targetUnion)

instance cmpFields_persistent (l : Loc) (s3 s4 : GoSlice) (iv : GoInterface) (c : CmpC) :
    Persistent (cmpFields (GF := GF) l DFrac.discard s3 s4 iv c) := by
  unfold cmpFields; infer_instance

instance cmpCells_persistent (l : Loc) (c : CmpC) : Persistent (cmpCells (GF := GF) l c) := by
  unfold cmpCells; infer_instance

instance cmpCells_timeless (l : Loc) (c : CmpC) : Timeless (cmpCells (GF := GF) l c) := by
  unfold cmpCells cmpFields; infer_instance

include sem in
theorem cmpTU_mkOk_inj {A B : go.GoType} {p q : Loc} (h : interface.mkOk A #p = interface.mkOk B #q) :
    A = B ∧ p = q := by
  simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at h
  exact ⟨h.1, go.intoVal_inj h.2⟩

open Iris.ProofMode in
/-- Two frozen views of the oneof agree. -/
theorem cmpTUAt_agree (iv : GoInterface) (t1 t2 : Option CmpTU) :
    cmpTUAt (GF := GF) iv DFrac.discard DFrac.discard t1 ⊢ cmpTUAt iv DFrac.discard DFrac.discard t2 -∗ ⌜t1 = t2⌝ := by
  rcases t1 with _ | (v1 | v1 | v1 | b1 | v1) <;> rcases t2 with _ | (v2 | v2 | v2 | b2 | v2) <;> unfold cmpTUAt
  · iintro %h1 %h2
    ipureintro; rfl
  · iintro %h1 ⟨%p2, %h2, H2⟩
    exfalso; simp [h1] at h2
  · iintro %h1 ⟨%p2, %h2, H2⟩
    exfalso; simp [h1] at h2
  · iintro %h1 ⟨%p2, %h2, H2⟩
    exfalso; simp [h1] at h2
  · iintro %h1 ⟨%p2, %s2, %h2, H2, HB2⟩
    exfalso; simp [h1] at h2
  · iintro %h1 ⟨%p2, %h2, H2⟩
    exfalso; simp [h1] at h2
  · iintro ⟨%p1, %h1, H1⟩ %h2
    exfalso; simp [h2] at h1
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    subst hp
    ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H2
    ipureintro; rw [h]
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %s2, %h2, H2, HB2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %h1, H1⟩ %h2
    exfalso; simp [h2] at h1
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    subst hp
    ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H2
    ipureintro; rw [h]
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %s2, %h2, H2, HB2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %h1, H1⟩ %h2
    exfalso; simp [h2] at h1
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    subst hp
    ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H2
    ipureintro; rw [h]
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %s2, %h2, H2, HB2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %s1, %h1, H1, HB1⟩ %h2
    exfalso; simp [h2] at h1
  · iintro ⟨%p1, %s1, %h1, H1, HB1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %s1, %h1, H1, HB1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %s1, %h1, H1, HB1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %s1, %h1, H1, HB1⟩ ⟨%p2, %s2, %h2, H2, HB2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    subst hp
    ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H2
    subst h
    ihave %e := ownSlice_agree _ _ _ _ _ $$ HB1 HB2
    ipureintro; rw [e]
  · iintro ⟨%p1, %s1, %h1, H1, HB1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %h1, H1⟩ %h2
    exfalso; simp [h2] at h1
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %s2, %h2, H2, HB2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    exfalso; simp only [cmpTy_version_createRevision, cmpTy_version_modRevision, cmpTy_version_value, cmpTy_version_lease, cmpTy_createRevision_version, cmpTy_createRevision_modRevision, cmpTy_createRevision_value, cmpTy_createRevision_lease, cmpTy_modRevision_version, cmpTy_modRevision_createRevision, cmpTy_modRevision_value, cmpTy_modRevision_lease, cmpTy_value_version, cmpTy_value_createRevision, cmpTy_value_modRevision, cmpTy_value_lease, cmpTy_lease_version, cmpTy_lease_createRevision, cmpTy_lease_modRevision, cmpTy_lease_value] at hT
  · iintro ⟨%p1, %h1, H1⟩ ⟨%p2, %h2, H2⟩
    obtain ⟨hT, hp⟩ := cmpTU_mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    subst hp
    ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H2
    ipureintro; rw [h]


open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem cmpCells_agree (l : Loc) (c1 c2 : CmpC) :
    cmpCells (GF := GF) l c1 ⊢ cmpCells l c2 -∗ ⌜c1.result = c2.result ∧ c1.target = c2.target ∧ c1.key = c2.key ∧ c1.rangeEnd = c2.rangeEnd ∧ c1.targetUnion = c2.targetUnion⌝ := by
  unfold cmpCells cmpFields
  iintro ⟨%s3, %s4, %iv, ⟨HF1, HF2, HF3, HF4, HF5⟩, HB3, HB4, HT⟩ ⟨%s3', %s4', %iv', ⟨HF1', HF2', HF3', HF4', HF5'⟩, HB3', HB4', HT'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HF3 HF3'
  ihave %h4 := typedPointsto_agree_wand _ _ _ _ _ $$ HF4 HF4'
  ihave %h5 := typedPointsto_agree_wand _ _ _ _ _ $$ HF5 HF5'
  subst h3 h4 h5
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HB3 HB3'
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ HB4 HB4'
  ihave %e5 := cmpTUAt_agree _ _ _ $$ HT HT'
  ipureintro; exact ⟨h1, h2, e3, e4, e5⟩

theorem cmpSize_congr (c1 c2 : CmpC) (h : c1.result = c2.result ∧ c1.target = c2.target ∧ c1.key = c2.key ∧ c1.rangeEnd = c2.rangeEnd ∧ c1.targetUnion = c2.targetUnion) (hu : c1.uf = c2.uf) :
    cmpSize c1 = cmpSize c2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold cmpSize
  rw [h1, h2, h3, h4, h5, hu]

end defs

open Iris.ProofMode in
/-- **`Compare`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_cmp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.Compare where
  cells l uf n := iprop(∃ c : CmpC, cmpCells l c ∗ ⌜c.uf = uf ∧ cmpSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := cmpCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact cmpSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_cmp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.Compare l uf n =
      iprop(∃ c : CmpC, cmpCells l c ∗ ⌜c.uf = uf ∧ cmpSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*Compare` holding exactly `c`** (see the file header). -/
def cmpRoC (l : Loc) (c : CmpC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ cmpCells l c ∗ pbMsg etcdserverpb.Compare l c.uf ∗ ⌜ufWire cmpSchema c.uf⌝)

instance cmpRoC_persistent (l : Loc) (c : CmpC) : Persistent (cmpRoC (GF := GF) l c) := by
  unfold cmpRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbCmpC`'s `PbCodecOk` witness). -/
def cmpFresh (l : Loc) (c : CmpC) : IProp GF :=
  pbFresh etcdserverpb.Compare l c.uf (cmpSize c)

instance cmpFresh_persistent (l : Loc) (c : CmpC) : Persistent (cmpFresh (GF := GF) l c) := by
  unfold cmpFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `Compare`'s visible fields are its carrier at its size. -/
theorem cmpRoC_cells (l : Loc) (c : CmpC) :
    cmpRoC (GF := GF) l c ⊢ pbCells etcdserverpb.Compare l c.uf (cmpSize c) := by
  rw [pbCells_cmp]
  unfold cmpRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def cmpOwnV (v : etcdserverpb.Compare) (c : CmpC) : IProp GF :=
  iprop((∃ d, v.Key' ↦*{d} c.key) ∗ (∃ d, v.RangeEnd' ↦*{d} c.rangeEnd) ∗ (∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    (∃ dt db, cmpTUAt v.TargetUnion' dt db c.targetUnion) ∗
    ⌜v.Result' = c.result ∧ v.Target' = c.target ∧ ufWire cmpSchema c.uf⌝)

/-- **An owned `*Compare` holding `c`, its size cache `sc`.** -/
def cmpOwnAt (l : Loc) (c : CmpC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.Compare, l ↦ v ∗ cmpOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*Compare` holding `c` (any size cache): `PbOwned`'s `ownC`. -/
def cmpOwnC (l : Loc) (c : CmpC) : IProp GF := iprop(∃ sc, cmpOwnAt l c sc)

/-- **A decoded struct's `bytes` fields are `nil` when empty** (`CopyBytesOrNil`, and the zero struct's). -/
def cmpNilV (v : etcdserverpb.Compare) (c : CmpC) : Prop :=
  (c.key = [] → v.Key' = slice.nil) ∧ (c.rangeEnd = [] → v.RangeEnd' = slice.nil)

/-- **The decoded `*Compare` holding `c`** (`PbModelC`'s `decC`): the owned object whose empty `bytes` fields are
`nil` (#37 (B), 2026-12-04). -/
def cmpDecC (l : Loc) (c : CmpC) : IProp GF :=
  iprop(∃ v : etcdserverpb.Compare, l ↦ v ∗ cmpOwnV v c ∗ ⌜cmpNilV v c⌝)

open Iris.ProofMode in
/-- **The decoded object is owned** (`PbOwnedOk`'s first law, by `pbOwned_dec_of_ent`). -/
theorem cmpDecC_own (l : Loc) (c : CmpC) : cmpDecC (GF := GF) l c ⊢ cmpOwnC l c := by
  unfold cmpDecC cmpOwnC cmpOwnAt
  iintro ⟨%v, Hl, Hv, -⟩
  iexists v.sizeCache', v
  iframe Hl Hv
  ipureintro; rfl

/-- **A frozen `*Compare`'s `Key` and `RangeEnd` slices, `nil` when `c`'s are empty** (persistent; what
`cmpDecC_freeze` gives with the frozen object: a decoded compare's empty `bytes` fields are `nil`). -/
def cmpBytesNil (l : Loc) (c : CmpC) : IProp GF :=
  iprop(∃ s1 s2 : GoSlice, l.[etcdserverpb.Compare, go!"Key"] ↦□ s1 ∗
    l.[etcdserverpb.Compare, go!"RangeEnd"] ↦□ s2 ∗
    ⌜(c.key = [] → s1 = slice.nil) ∧ (c.rangeEnd = [] → s2 = slice.nil)⌝)

instance cmpBytesNil_persistent (l : Loc) (c : CmpC) : Persistent (cmpBytesNil (GF := GF) l c) := by
  unfold cmpBytesNil; infer_instance

/-- Any owned `*Compare` (`PbOwned`'s `anyC`). -/
def cmpAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.Compare, l ↦ v)

/-- **The store of a `Compare`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them), nor is the oneof (`VTree` has no interface node: the file
header). -/
def cmpTree (m : CmpC) : VTree :=
  .strct etcdserverpb.Compare.ty
    [(go!"Result", etcdserverpb.Compare_CompareResult.ty), (go!"Target", etcdserverpb.Compare_CompareTarget.ty), (go!"Key", go.GoType.SliceType go.byte), (go!"RangeEnd", go.GoType.SliceType go.byte)]
    [.leaf #m.result, .leaf #m.target, bytesTree go.byte m.key, bytesTree go.byte m.rangeEnd]

open Iris.ProofMode in
/-- **`Compare` at its wire content: the data** (no axiom). Its model is its content. -/
def pbCmpM : PbModelC GF where
  ty := etcdserverpb.Compare.ty
  M := CmpC
  ro l m := iprop(∃ c, cmpRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := cmpDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.Compare))
  dec l m := iprop(∃ c, cmpOwnC l c ∗ ⌜id c = m⌝)
  C := CmpC
  roC := cmpRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(cmpSchema, c.uf)]
  size := cmpSize
  tree := cmpTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold cmpRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := cmpDecC
  decC_dec l c _ := by
    iintro H
    iexists c
    isplitl
    · iapply cmpDecC_own; iexact H
    ipureintro; rfl

/-- **`Compare`'s encoder**: `cmpEnc`, whose `enc_ok` is the round trip with `cmpEnc_length` (a
theorem: no axiom). -/
def pbCmpC : PbTypeC GF where
  data := pbCmpM
  encd := { enc := cmpEnc
            enc_ok := fun c _ hu hs => by
              have hl := cmpEnc_length c
              have hs' : cmpSize c < 2 ^ 63 := hs
              have h3 : c.key.length < 2 ^ 64 := by have := cmpSize_key_le c; omega
              have h4 : c.rangeEnd.length < 2 ^ 64 := by have := cmpSize_rangeEnd_le c; omega
              refine ⟨?_, hl⟩
              show cmpDecodeC (cmpEnc c) = some c
              exact cmpDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) h3 h4 (cmpSize_tu_ok c (by omega)) }

/-- **`Compare`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbCmpO : PbOwned (pbCmpC (GF := GF)) where
  ownC := cmpOwnC
  ownCFresh l c := cmpOwnAt l c (cacheStore (cmpSize c))
  anyC := cmpAny

@[simp] theorem pbEncC_pbCmpC (c : CmpC) : pbEncC (pbCmpC (GF := GF)) c = cmpEnc c := rfl
@[simp] theorem pbCmpC_ty : (pbCmpC (GF := GF)).data.ty = etcdserverpb.Compare.ty := rfl
@[simp] theorem pbCmpC_roC : (pbCmpC (GF := GF)).data.roC = cmpRoC := rfl
@[simp] theorem pbCmpC_size : (pbCmpC (GF := GF)).data.size = cmpSize := rfl
@[simp] theorem pbCmpC_decC (l : Loc) (c : CmpC) :
    (pbCmpC (GF := GF)).data.decC l c = cmpDecC l c := rfl
@[simp] theorem pbCmpC_blank (l : Loc) :
    (pbCmpC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.Compare)) := rfl
theorem pbCmpC_ufValid (c : CmpC) :
    (pbCmpC (GF := GF)).data.ufValid c ↔ ufWire cmpSchema c.uf := by
  simp [PbModelC.ufValid, pbCmpC, pbCmpM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `Compare`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem cmpOwnC_intro (l : Loc) (v : etcdserverpb.Compare) (d3 : DFrac) (d4 : DFrac) (du : DFrac)
    (dt db : DFrac) (b3 : List w8) (b4 : List w8) (t : Option CmpTU) (uf : List w8) (hu : ufWire cmpSchema uf) :
    l ↦ v ∗ v.Key' ↦*{d3} b3 ∗ v.RangeEnd' ↦*{d4} b4 ∗ cmpTUAt v.TargetUnion' dt db t ∗
      v.unknownFields' ↦*{du} uf ⊢
      cmpOwnC (GF := GF) l
        ⟨v.Result', v.Target', b3, b4, t, uf⟩ := by
  iintro ⟨Hl, HB3, HB4, HT, Hu⟩
  unfold cmpOwnC cmpOwnAt cmpOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [HB3 HB4 HT Hu]
  · isplitl [HB3]
    · iexists d3; iexact HB3
    isplitl [HB4]
    · iexists d4; iexact HB4
    isplitl [Hu]
    · iexists du; iexact Hu
    isplitl [HT]
    · iexists dt, db; iexact HT
    ipureintro; exact ⟨rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem cmpOwnC_any (l : Loc) (c : CmpC) : cmpOwnC (GF := GF) l c ⊢ cmpAny l := by
  unfold cmpOwnC cmpOwnAt cmpAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem cmpOwnC_uf (l : Loc) (c : CmpC) :
    cmpOwnC (GF := GF) l c ⊢ ⌜ufWire cmpSchema c.uf⌝ := by
  unfold cmpOwnC cmpOwnAt cmpOwnV
  iintro ⟨%sc, %v, -, ⟨-, -, -, -, %H⟩, -⟩
  ipureintro; exact H.2.2

open Iris.ProofMode in
theorem cmpOwnAt_ownC (l : Loc) (c : CmpC) (sc : w32) :
    cmpOwnAt (GF := GF) l c sc ⊢ cmpOwnC l c := by
  unfold cmpOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

open Iris.ProofMode in
theorem cmpTUAt_none_elim (iv : GoInterface) (dq db : DFrac) :
    cmpTUAt (GF := GF) iv dq db none ⊢ ⌜iv = interface.nil⌝ := by
  unfold cmpTUAt; iintro H; iexact H

open Iris.ProofMode in
theorem cmpTUAt_version_elim (iv : GoInterface) (dq db : DFrac) (v : w64) :
    cmpTUAt (GF := GF) iv dq db (some (.version v)) ⊢ ∃ p : Loc,
      ⌜iv = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Version.ty) #p ∧ p ≠ null⌝ ∗ p.[etcdserverpb.Compare_Version, go!"Version"] ↦{dq} v := by
  unfold cmpTUAt; iintro H; iexact H

open Iris.ProofMode in
theorem cmpTUAt_createRevision_elim (iv : GoInterface) (dq db : DFrac) (v : w64) :
    cmpTUAt (GF := GF) iv dq db (some (.createRevision v)) ⊢ ∃ p : Loc,
      ⌜iv = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_CreateRevision.ty) #p ∧ p ≠ null⌝ ∗ p.[etcdserverpb.Compare_CreateRevision, go!"CreateRevision"] ↦{dq} v := by
  unfold cmpTUAt; iintro H; iexact H

open Iris.ProofMode in
theorem cmpTUAt_modRevision_elim (iv : GoInterface) (dq db : DFrac) (v : w64) :
    cmpTUAt (GF := GF) iv dq db (some (.modRevision v)) ⊢ ∃ p : Loc,
      ⌜iv = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_ModRevision.ty) #p ∧ p ≠ null⌝ ∗ p.[etcdserverpb.Compare_ModRevision, go!"ModRevision"] ↦{dq} v := by
  unfold cmpTUAt; iintro H; iexact H

open Iris.ProofMode in
theorem cmpTUAt_value_elim (iv : GoInterface) (dq db : DFrac) (bs : List w8) :
    cmpTUAt (GF := GF) iv dq db (some (.value bs)) ⊢ ∃ (p : Loc) (s : GoSlice),
      ⌜iv = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Value.ty) #p ∧ p ≠ null⌝ ∗ p.[etcdserverpb.Compare_Value, go!"Value"] ↦{dq} s ∗
        s ↦*{db} bs := by
  unfold cmpTUAt; iintro H; iexact H

open Iris.ProofMode in
theorem cmpTUAt_lease_elim (iv : GoInterface) (dq db : DFrac) (v : w64) :
    cmpTUAt (GF := GF) iv dq db (some (.lease v)) ⊢ ∃ p : Loc,
      ⌜iv = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Lease.ty) #p ∧ p ≠ null⌝ ∗ p.[etcdserverpb.Compare_Lease, go!"Lease"] ↦{dq} v := by
  unfold cmpTUAt; iintro H; iexact H

open Iris.ProofMode in
/-- A fresh `*Compare_Version` is the oneof at its member. -/
theorem cmpTUAt_version_intro (p : Loc) (v : w64) (db : DFrac) :
    p ↦ etcdserverpb.Compare_Version.mk v ⊢
      cmpTUAt (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Version.ty) #p) (DFrac.own 1) db (some (.version v)) := by
  iintro H
  icases typedPointsto_not_null_dup _ _ _ $$ H with ⟨H, %hp⟩
  iStructNamed H
  unfold cmpTUAt
  iexists p
  iframe
  ipureintro; exact ⟨rfl, hp⟩

open Iris.ProofMode in
/-- A `*Compare_Version` written in place is the oneof at its member. -/
theorem cmpTUAt_version_field (p : Loc) (v : w64) (db : DFrac) (hp : p ≠ null) :
    p.[etcdserverpb.Compare_Version, go!"Version"] ↦ v ⊢
      cmpTUAt (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Version.ty) #p) (DFrac.own 1) db (some (.version v)) := by
  iintro H
  unfold cmpTUAt
  iexists p
  iframe
  ipureintro; exact ⟨rfl, hp⟩

open Iris.ProofMode in
/-- A fresh `*Compare_CreateRevision` is the oneof at its member. -/
theorem cmpTUAt_createRevision_intro (p : Loc) (v : w64) (db : DFrac) :
    p ↦ etcdserverpb.Compare_CreateRevision.mk v ⊢
      cmpTUAt (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_CreateRevision.ty) #p) (DFrac.own 1) db (some (.createRevision v)) := by
  iintro H
  icases typedPointsto_not_null_dup _ _ _ $$ H with ⟨H, %hp⟩
  iStructNamed H
  unfold cmpTUAt
  iexists p
  iframe
  ipureintro; exact ⟨rfl, hp⟩

open Iris.ProofMode in
/-- A `*Compare_CreateRevision` written in place is the oneof at its member. -/
theorem cmpTUAt_createRevision_field (p : Loc) (v : w64) (db : DFrac) (hp : p ≠ null) :
    p.[etcdserverpb.Compare_CreateRevision, go!"CreateRevision"] ↦ v ⊢
      cmpTUAt (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_CreateRevision.ty) #p) (DFrac.own 1) db (some (.createRevision v)) := by
  iintro H
  unfold cmpTUAt
  iexists p
  iframe
  ipureintro; exact ⟨rfl, hp⟩

open Iris.ProofMode in
/-- A fresh `*Compare_ModRevision` is the oneof at its member. -/
theorem cmpTUAt_modRevision_intro (p : Loc) (v : w64) (db : DFrac) :
    p ↦ etcdserverpb.Compare_ModRevision.mk v ⊢
      cmpTUAt (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_ModRevision.ty) #p) (DFrac.own 1) db (some (.modRevision v)) := by
  iintro H
  icases typedPointsto_not_null_dup _ _ _ $$ H with ⟨H, %hp⟩
  iStructNamed H
  unfold cmpTUAt
  iexists p
  iframe
  ipureintro; exact ⟨rfl, hp⟩

open Iris.ProofMode in
/-- A `*Compare_ModRevision` written in place is the oneof at its member. -/
theorem cmpTUAt_modRevision_field (p : Loc) (v : w64) (db : DFrac) (hp : p ≠ null) :
    p.[etcdserverpb.Compare_ModRevision, go!"ModRevision"] ↦ v ⊢
      cmpTUAt (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_ModRevision.ty) #p) (DFrac.own 1) db (some (.modRevision v)) := by
  iintro H
  unfold cmpTUAt
  iexists p
  iframe
  ipureintro; exact ⟨rfl, hp⟩

open Iris.ProofMode in
/-- A fresh `*Compare_Value` holding an owned slice is the oneof at its member. -/
theorem cmpTUAt_value_intro (p : Loc) (s : GoSlice) (bs : List w8) :
    p ↦ etcdserverpb.Compare_Value.mk s ⊢ s ↦* bs -∗
      cmpTUAt (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Value.ty) #p) (DFrac.own 1) (DFrac.own 1) (some (.value bs)) := by
  iintro H HB
  icases typedPointsto_not_null_dup _ _ _ $$ H with ⟨H, %hp⟩
  iStructNamed H
  unfold cmpTUAt
  iexists p, s
  iframe
  ipureintro; exact ⟨rfl, hp⟩

open Iris.ProofMode in
/-- A `*Compare_Value` written in place is the oneof at its member. -/
theorem cmpTUAt_value_field (p : Loc) (s : GoSlice) (bs : List w8) (hp : p ≠ null) :
    p.[etcdserverpb.Compare_Value, go!"Value"] ↦ s ⊢ s ↦* bs -∗
      cmpTUAt (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Value.ty) #p) (DFrac.own 1) (DFrac.own 1) (some (.value bs)) := by
  iintro H HB
  unfold cmpTUAt
  iexists p, s
  iframe
  ipureintro; exact ⟨rfl, hp⟩

open Iris.ProofMode in
/-- A fresh `*Compare_Lease` is the oneof at its member. -/
theorem cmpTUAt_lease_intro (p : Loc) (v : w64) (db : DFrac) :
    p ↦ etcdserverpb.Compare_Lease.mk v ⊢
      cmpTUAt (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Lease.ty) #p) (DFrac.own 1) db (some (.lease v)) := by
  iintro H
  icases typedPointsto_not_null_dup _ _ _ $$ H with ⟨H, %hp⟩
  iStructNamed H
  unfold cmpTUAt
  iexists p
  iframe
  ipureintro; exact ⟨rfl, hp⟩

open Iris.ProofMode in
/-- A `*Compare_Lease` written in place is the oneof at its member. -/
theorem cmpTUAt_lease_field (p : Loc) (v : w64) (db : DFrac) (hp : p ≠ null) :
    p.[etcdserverpb.Compare_Lease, go!"Lease"] ↦ v ⊢
      cmpTUAt (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Lease.ty) #p) (DFrac.own 1) db (some (.lease v)) := by
  iintro H
  unfold cmpTUAt
  iexists p
  iframe
  ipureintro; exact ⟨rfl, hp⟩

/-- **A `*Compare` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to); its `bytes` fields `nil` when empty (`bytesNilOwn`). -/
def cmpDecSt (l : Loc) (c : CmpC) : IProp GF :=
  iprop(∃ v : etcdserverpb.Compare,
    l ↦ v ∗ bytesNilOwn v.Key' c.key ∗ bytesNilOwn v.RangeEnd' c.rangeEnd ∗ ⌜v.Result' = c.result ∧ v.Target' = c.target⌝ ∗
    cmpTUAt v.TargetUnion' (DFrac.own 1) (DFrac.own 1) c.targetUnion ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the decoded object** (`decC`; its unknown fields valid). -/
theorem cmpDecSt_dec (l : Loc) (c : CmpC) (hu : ufWire cmpSchema c.uf) :
    cmpDecSt (GF := GF) l c ⊢ cmpDecC l c := by
  unfold cmpDecSt cmpDecC cmpOwnV bytesNilOwn
  iintro ⟨%v, Hl, ⟨HB3, %Hn1⟩, ⟨HB4, %Hn2⟩, %Hs, HT, Hu, -⟩
  iexists v
  iframe Hl
  isplitl
  · isplitl [HB3]
    · iexists (DFrac.own 1); iexact HB3
    isplitl [HB4]
    · iexists (DFrac.own 1); iexact HB4
    isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    isplitl [HT]
    · iexists (DFrac.own 1), (DFrac.own 1); iexact HT
    ipureintro; exact ⟨Hs.1, Hs.2, hu⟩
  · ipureintro; exact ⟨Hn1, Hn2⟩

open Iris.ProofMode in
theorem cmpDecSt_any (l : Loc) (c : CmpC) : cmpDecSt (GF := GF) l c ⊢ cmpAny l := by
  unfold cmpDecSt cmpAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
