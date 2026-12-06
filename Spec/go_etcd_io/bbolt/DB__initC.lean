/-
`db.init()` in crash mode (B7, `notes/bbolt-durability-core.md`): an internal spec of `Open`'s crash
mode (its `needsInit` branch), over the writer's share while `init` runs (`bFileI`,
`Inv/BFileInit.lean`). The file `p` (at most four pages, unmapped) in its crash invariant at phase
`init`; `init` succeeds (crash mode records `FsNoErr`) and leaves `initImg`, synced, in bbolt's idle
shares at `initC` (`bMeta p initC []`, `bBytes`).

Proof: `Proof/go_etcd_io/bbolt/DB__initC.lean` (`DB.init.wp_proofC`).
-/
module

public import Proof.go_etcd_io.bbolt.Inv.BFileInit
public import Proof.go_etcd_io.bbolt.Inv.Locks

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- **`db.init()` in crash mode** (see the file header): the file `p` of at most four pages, unmapped,
in its crash invariant `c` at phase `init` (`bFileI`); `init` succeeds and leaves `initImg`, in bbolt's
idle shares at `initC`. -/
abbrev DB.init.specC : Prop :=
  ∀ (db f : Loc) (fd : w64) (p : BFile) (c : CsN) (m : OsMeta) (xs : List ByteG) (dqf dqw : DFrac),
  db ≠ null → p.cs = some c → bNsOk p → m.size ≤ 16384 → m.maps = ∅ →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗ bCsInv p ∗
      db.[DB, go!"pageSize"] ↦□ W64 4096 ∗
      (db.[DB, go!"ops"]).[dbOps, go!"writeAt"] ↦{dqw}
        methods (go.GoType.PointerType os.File.ty) go!"WriteAt" #f ∗
      db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path (DFrac.own 1) ∗
      osFd fd (DFrac.own 1) (dbFd p.ino) ∗ bFileI p c m xs }}
    (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"init")) (Val #()))
  {{ (err : GoInterface), RET #err;
      (db.[DB, go!"ops"]).[dbOps, go!"writeAt"] ↦{dqw}
        methods (go.GoType.PointerType os.File.ty) go!"WriteAt" #f ∗
      db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path (DFrac.own 1) ∗
      osFd fd (DFrac.own 1) (dbFd p.ino) ∗ ⌜err = interface.nil⌝ ∗
      ∃ (m' : OsMeta) (xs' : List ByteG), bMeta p initC [] m' ∗ bBytes p 0 (DFrac.own 1) xs' ∗
        ⌜m'.maps = ∅ ∧ xs'.length = m'.size ∧ xs'.map Prod.fst = initImg ∧ m'.lo = m'.size ∧
          m'.hi = m'.size⌝ }}

end spec

end bbolt
end EtcdGrove
end Perennial
