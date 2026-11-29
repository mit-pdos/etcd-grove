/-
`DB.poisonInvalidMeta` (bbolt `c7bf5a9`, internal; T1b), its spec in crash mode: `Open`'s call,
right before its early `fdatasync`, on the file in its crash invariant idle at the committed state
`C` (the opened file's facts: its bytes an image of `C`, the size not moved since the last sync).
Proof: `Proof/go_etcd_io/bbolt/DB__poisonInvalidMetaC.lean`. The plain-mode spec is
`Spec/go_etcd_io/bbolt/DB__poisonInvalidMeta.lean`'s.
-/
module

public import Proof.go_etcd_io.bbolt.Inv.Ctx
public import Proof.go_etcd_io.bbolt.Open.PoisonC

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- **`db.poisonInvalidMeta()` in crash mode**: the file (bbolt's share of all of its bytes `xs`,
an image of the committed state `C`) in its crash invariant, idle at `C` with nothing written since
the last sync and the size not moved since. It succeeds (crash mode records `FsNoErr`); either both
meta slots validate and nothing is written (still idle at `C`), or the slot `pzSlot C` (not the
current meta's) does not, and its poisoned page `pg` (`PzPg`) is written whole: the crash invariant
in its `poison` phase (`bMetaPz`), the page's bytes beside the rest of the file's, ready for
`Open`'s `fdatasync` (`fdatasync.specPz`). -/
abbrev DB.poisonInvalidMeta.spec_ownC : Prop :=
  ∀ (db f : Loc) (fd : w64) (p : BFile) (c : CsN) (C : CommitSt) (m : OsMeta) (xs : List ByteG),
  p.cs = some c → bNsOk p → FsNoErr →
  fileImage (xs.map Prod.fst) C → C.metaOk → xs.length = m.size → 12288 ≤ m.size →
  m.size < 2 ^ 62 → m.maps = ∅ → m.lo = m.size → m.hi = m.size →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗ bCsInv p ∗
      db.[DB, go!"file"] ↦ f ∗ db.[DB, go!"pageSize"] ↦□ W64 4096 ∗
      (db.[DB, go!"ops"]).[dbOps, go!"writeAt"] ↦
        methods (go.GoType.PointerType os.File.ty) go!"WriteAt" #f ∗
      fileOwn f fd p.path (DFrac.own 1) ∗ osFd fd (DFrac.own 1) (dbFd p.ino) ∗
      bMeta p C [] m ∗ bBytes p 0 (DFrac.own 1) xs }}
    (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"poisonInvalidMeta")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜err = interface.nil⌝ ∗
      db.[DB, go!"file"] ↦ f ∗
      (db.[DB, go!"ops"]).[dbOps, go!"writeAt"] ↦
        methods (go.GoType.PointerType os.File.ty) go!"WriteAt" #f ∗
      fileOwn f fd p.path (DFrac.own 1) ∗ osFd fd (DFrac.own 1) (dbFd p.ino) ∗
      ((bMeta p C [] m ∗ bBytes p 0 (DFrac.own 1) xs) ∨
       (∃ (pg : List w8) (m' : OsMeta) (ys : List ByteG),
          ⌜PzPg C pg ∧ m'.size = m.size ∧ m'.maps = m.maps ∧ ys.map Prod.fst = pg⌝ ∗
          bMetaPz p C pg [(4096 * pzSlot C, 4096)] m' ∗
          bBytes p (4096 * pzSlot C) (DFrac.own 1) ys ∗
          bBytes p 0 (DFrac.own 1) (xs.take (4096 * pzSlot C)) ∗
          bBytes p (4096 * pzSlot C + 4096) (DFrac.own 1) (xs.drop (4096 * pzSlot C + 4096)))) }}

end spec

end bbolt
end EtcdGrove
end Perennial
