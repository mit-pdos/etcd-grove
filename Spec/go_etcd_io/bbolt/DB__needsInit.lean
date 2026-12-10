/-
`DB.needsInit` (bbolt, internal; the fork's crash-safe `init`, `issues/bbolt-init-not-crash-safe.md`):
whether `Open` initializes the file, in `Open`'s owned phase (U11, `notes/bbolt-proof-plan.md`).
Proof: `Proof/go_etcd_io/bbolt/DB__needsInit.lean`; `Open/InitPartial.lean` shows that a well-formed
file it accepts holds no data.
-/
module

public import Spec.go_etcd_io.bbolt.DB__initImage
public import Spec.go_etcd_io.bbolt.DB__validMetaOverPages
public import Proof.go_etcd_io.bbolt.Open.ReadHeld
public import Proof.go_etcd_io.bbolt.Inv.Locks
public import Proof.go_etcd_io.bbolt.PkgInit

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

/-- **`db.needsInit(size)`**, `size` the file's size (`Stat`'s), the file's bytes `xs` held from
offset 0, the page size `4096` and `readOnly` any value: no error, initialization for an empty
file, and initialization only for an empty file or bytes an interrupted `init` can leave
(`initPartial`: at most four pages, each byte zero or `initImg`'s), and either one of whose two meta
pages is not in it or does not validate (the fork's 8ca0aa7, #88: a torn `init`'s lone meta is not kept,
`issues/bbolt-init-torn-meta-reader-pages-reused.md`) or none of whose metas is a valid meta over the
pages it names (`metaOverPages`; the fork's 2c660ee, W6: such a file is a database); and conversely,
not read-only, initialization for an empty file and for such bytes one of whose two meta pages is not in
it or does not validate (#88 B7: `Open` then re-initializes a partly initialized file), and for such bytes
none of whose metas is a valid meta over its pages (#85 A4, ledger 2026-12-10: the leftover of an interrupted
`init`, `initLeft`, is re-initialized whatever its metas); or a read error
(`fmt` formats it). (The code also refuses `initImg` itself and, read-only, every nonempty file; the spec
does not say so.) -/
abbrev DB.needsInit.spec : Prop :=
  ∀ (db f : Loc) (fd : w64) (p : BFile) (dqdb dqf dq dqb : DFrac) (d : OsFd) (ro : Bool)
    (xs : List ByteG),
  d.readable = true → d.ino = p.ino → xs.length < 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗
      db.[DB, go!"file"] ↦{dqdb} f ∗ db.[DB, go!"pageSize"] ↦{dqdb} W64 4096 ∗
      db.[DB, go!"readOnly"] ↦{dqdb} ro ∗
      fileOwn f fd p.path dqf ∗ osFd fd dq d ∗ osBytes p.ino 0 dqb xs }}
    (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"needsInit"))
      (Val #(W64 (xs.length : Int))))
  {{ (z : Bool) (err : GoInterface), RET (PairV #z #err);
      db.[DB, go!"file"] ↦{dqdb} f ∗ db.[DB, go!"pageSize"] ↦{dqdb} W64 4096 ∗
      db.[DB, go!"readOnly"] ↦{dqdb} ro ∗
      fileOwn f fd p.path dqf ∗ osFd fd dq d ∗ osBytes p.ino 0 dqb xs ∗
      ((⌜err = interface.nil ∧ (xs.length = 0 → z = true) ∧
          (z = true → xs.length = 0 ∨ initPartial (xs.map Prod.fst)) ∧
          (z = true → (∃ i < 2, ¬ (i < (xs.map Prod.fst).length / 4096 ∧
              metaValid (metaOf (bytesAt (xs.map Prod.fst) (4096 * i) 4096)))) ∨
            ∀ i < 2, ¬ metaOverPages (xs.map Prod.fst) i) ∧
          (ro = false → (xs.length = 0 ∨ (initPartial (xs.map Prod.fst) ∧
              ∃ i < 2, ¬ (i < (xs.map Prod.fst).length / 4096 ∧
                metaValid (metaOf (bytesAt (xs.map Prod.fst) (4096 * i) 4096))))) → z = true) ∧
          (ro = false → initPartial (xs.map Prod.fst) →
            (∀ i < 2, ¬ metaOverPages (xs.map Prod.fst) i) → z = true)⌝) ∨
       (⌜err ≠ interface.nil ∧ ¬ FsNoErr⌝ ∗ fmtErrorOk err)) }}

end spec

end bbolt
end EtcdGrove
end Perennial
