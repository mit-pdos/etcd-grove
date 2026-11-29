/-
`DB.poisonInvalidMeta` (bbolt, internal; the fork's c7bf5a9, T1b): `Open`'s repair of the meta
slots before its first `fdatasync`, in `Open`'s owned phase (U11, `notes/bbolt-proof-plan.md`):
both meta pages read; if exactly one holds a valid meta, the other's checksum set to the
complement of the one its fields need and the page written back (`Open/PoisonPure.poisonFile`), so
that no torn write over it later validates (`poison_mix_invalid`).
Proof: `Proof/go_etcd_io/bbolt/DB__poisonInvalidMeta.lean`. This is the plain (non-crash) spec: the
file's bytes held whole with its `OsMeta`, written by `os.File.WriteAt.spec`.
-/
module

public import Proof.go_etcd_io.bbolt.Open.PoisonPure
public import Proof.go_etcd_io.bbolt.Open.ReadHeld
public import Proof.go_etcd_io.bbolt.Inv.Locks
public import Proof.go_etcd_io.bbolt.PkgInit
public import Spec.os.File__WriteAt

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

/-- **`db.poisonInvalidMeta()`** on an unmapped file `p` of at least two pages, its bytes `xs` held
whole with its `OsMeta` `m`, the page size `4096`: no error, the file of the same size holding
`poisonFile` of its bytes (unchanged unless exactly one meta slot validates; then the other slot's
checksum complemented, `poisonImg`), still unmapped; or an error (`fmt` formats it) of a file system
that can fail, only the file's `OsMeta` left. (The code also returns `nil` on a file shorter than
two pages, which the premise excludes.) -/
abbrev DB.poisonInvalidMeta.spec : Prop :=
  ∀ (db f : Loc) (fd : w64) (p : BFile) (dqf dqp dqw : DFrac) (m : OsMeta) (xs : List ByteG),
  8192 ≤ xs.length → xs.length = m.size → m.size < 2 ^ 62 → m.maps = ∅ →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗
      db.[DB, go!"file"] ↦{dqf} f ∗ db.[DB, go!"pageSize"] ↦{dqp} W64 4096 ∗
      (db.[DB, go!"ops"]).[dbOps, go!"writeAt"] ↦{dqw}
        methods (go.GoType.PointerType os.File.ty) go!"WriteAt" #f ∗
      fileOwn f fd p.path (DFrac.own 1) ∗ osFd fd (DFrac.own 1) (dbFd p.ino) ∗
      osMeta p.ino (DFrac.own 1) m ∗ osBytes p.ino 0 (DFrac.own 1) xs }}
    (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"poisonInvalidMeta")) (Val #()))
  {{ (err : GoInterface), RET #err;
      db.[DB, go!"file"] ↦{dqf} f ∗ db.[DB, go!"pageSize"] ↦{dqp} W64 4096 ∗
      (db.[DB, go!"ops"]).[dbOps, go!"writeAt"] ↦{dqw}
        methods (go.GoType.PointerType os.File.ty) go!"WriteAt" #f ∗
      fileOwn f fd p.path (DFrac.own 1) ∗ osFd fd (DFrac.own 1) (dbFd p.ino) ∗
      ((⌜err = interface.nil⌝ ∗ ∃ (m' : OsMeta) (ys : List ByteG),
          osMeta p.ino (DFrac.own 1) m' ∗ osBytes p.ino 0 (DFrac.own 1) ys ∗
          ⌜m'.maps = ∅ ∧ ys.length = m'.size ∧ m'.size = m.size ∧
            ys.map Prod.fst = poisonFile (xs.map Prod.fst)⌝) ∨
       (⌜err ≠ interface.nil ∧ ¬ FsNoErr⌝ ∗ fmtErrorOk err ∗
          ∃ m' : OsMeta, osMeta p.ino (DFrac.own 1) m')) }}

end spec

end bbolt
end EtcdGrove
end Perennial
