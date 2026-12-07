/-
The extension list of the distributed examples that hash (`swiftpaxos`'s replicas, `crypto/sha256`)
and its machines' ghost state: `netShaExts`, the net extension (`Net.netExt`, `netExts`'s,
`Adequacy.lean`) and Perennial's SHA-256 extension with `sha256NoCollisionFilter` (a hash step that
would return the hash of another input hashed before is an `AngelicExit`), then Go's reflection, with
its semantics, ghost state and `HasExt`/`HasSha256` instances, under the lab's names (namespace `Dsv`),
and the machines' ghost state `netDistGF`. Until 2026-12-01 swiftpaxos's kit's `Exts.lean`
(`Dsverify/`); here, beside `netExts`, for every example over the net extension that hashes
(notes/swiftpaxos-plain-plan.md, Q5).
-/
module

public import Perennial.GooseLang.Ext.Reflect.Specs
public import Perennial.GooseLang.Ext.Clock.Specs
public import GooseLang.Ext.Net.Adequacy
public import GooseLang.Ext.Net.Proto
public import Perennial.GooseLang.Ext.Sha256.Specs
public import Perennial.Proof.crypto.sha256
public import Iris.Instances.Lib.NaInvariants

@[expose] public section

noncomputable section

namespace Perennial

namespace Dsv

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net

/-! ## The extension list: TCP and SHA-256 -/

/-- The extensions of the machines: TCP, and SHA-256 with `sha256NoCollisionFilter`. Last, Go's reflection (`reflectExt`, stateless: it steps only on
`internal/reflectcore`'s primitive calls), as for every Go program. -/
@[reducible] def netShaExts : GooseExts := ⟨[netExt, sha256Ext sha256NoCollisionFilter, reflectExt, clockExt]⟩

/-- The semantics of `netShaExts`. -/
@[reducible] def netShaExtsSemantics : @GooseSemantics netShaExts :=
  letI := netShaExts
  ⟨(net_semantics, sha256_semantics sha256NoCollisionFilter, reflect_semantics, clock_semantics, ⟨⟩)⟩

/-- The ghost state of `netShaExts`. -/
@[reducible] def netShaExtsInterp : @GooseInterp netShaExts :=
  letI := netShaExts
  ⟨(net_interp, sha256_interp sha256NoCollisionFilter, reflect_interp, clock_interp, ⟨⟩)⟩

set_option linter.defProp false in
/-- `netShaExts` has the TCP extension. -/
@[reducible] def netShaExts_has :
    @HasExt netShaExts netShaExtsSemantics netShaExtsInterp netExt _ _ :=
  letI := netShaExts; letI := netShaExtsSemantics; letI := netShaExtsInterp
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

set_option linter.defProp false in
/-- `netShaExts` has the SHA-256 extension. -/
@[reducible] def netShaExts_hasSha :
    @HasExt netShaExts netShaExtsSemantics netShaExtsInterp (sha256Ext sha256NoCollisionFilter) _ _ :=
  letI := netShaExts; letI := netShaExtsSemantics; letI := netShaExtsInterp
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

/-- The SHA-256 extension has the filter `sha256NoCollisionFilter`. -/
theorem netShaExts_hasSha256 :
    @HasSha256 netShaExts netShaExtsSemantics netShaExtsInterp sha256NoCollisionFilter :=
  letI := netShaExts; letI := netShaExtsSemantics; letI := netShaExtsInterp
  ⟨netShaExts_hasSha⟩

set_option linter.defProp false in
/-- `netShaExts` has Go's reflection extension (`reflectExt`, stateless: it steps only on
`internal/reflectcore`'s primitive calls). -/
@[reducible] def netShaExts_hasReflect :
    @HasExt netShaExts netShaExtsSemantics netShaExtsInterp reflectExt _ _ :=
  letI := netShaExts; letI := netShaExtsSemantics; letI := netShaExtsInterp
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

set_option linter.defProp false in
/-- The programs have the clock extension (`clockExt`, Perennial's: the machines' monotonic
clocks, which `time.now` reads; by computation). -/
@[reducible] def netShaExts_hasClock :
    @HasExt netShaExts netShaExtsSemantics netShaExtsInterp clockExt _ _ :=
  letI := netShaExts; letI := netShaExtsSemantics; letI := netShaExtsInterp
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

/-- Collision resistance holds of the filter (Perennial's). -/
theorem netSha_noCollision : Sha256NoCollision sha256NoCollisionFilter :=
  sha256NoCollisionFilter_noCollision

section gf
attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp netShaExts_hasReflect netShaExts_hasClock

/-- The ghost state of a machine of the deployment (the lab's `netDistGF`): remote's `remoteGF`
(`Net`'s `netGF` with iris-lean's non-atomic invariants at slot 8, which remote's `Check` needs,
`NaInvG`) over the values of `netShaExts` (the heap's and the prophecies' slots name `val`, which
depends on the extension list, so `remoteGF`, over `netExts`'s, does not do), whose universal slot
holds the ghost state of both extensions. -/
def netDistGF : BundledGFunctors := fun
  | 0 => ⟨AllURF⟩
  | 1 => ⟨InvMapF⟩
  | 2 => ⟨constOF CoPsetDisjL⟩
  | 3 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 4 => ⟨Auth.AuthURF (constOF Credit)⟩
  | 5 => ⟨constOF (NaHeapUR Loc val)⟩
  | 6 => ⟨constOF (HeapView proph_id (Agree (DiscreteO (List val))) (GMap proph_id))⟩
  | 7 => ⟨GhostVarF (GMap GoString Bool)⟩
  | 8 => ⟨NaInvF⟩
  | _ => ⟨constOF Unit⟩

/-- `netDistGF`'s slots for `netShaExts`: both extensions' ghost state in the universal slot 0. -/
instance netShaGpreS : GooseGpreS netDistGF where
  goose_preG_iris := ⟨⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨4, rfl⟩⟩⟩
  goose_preG_heap := ⟨⟨5, rfl⟩⟩
  goose_preG_proph := ⟨⟨⟨6, rfl⟩⟩⟩
  goosePreGExts := (⟨allGOfSlot 0 rfl⟩, allGOfSlot 0 rfl, (), (allGOfSlot 0 rfl), PUnit.unit)
  goose_preG_go_state := ⟨@GhostVarG.mk _ _ ⟨7, rfl⟩⟩
  goosePreGAllG := allGOfSlot 0 rfl

/-- Its non-atomic invariants (remote's `Check`). -/
instance netDistGF_naInvG : NaInvG netDistGF := ⟨⟨8, rfl⟩⟩

end gf

end Dsv

end Perennial
