/-
**The defragmentation's temporary names** (#92 landing 2a, 2026-12-18; `notes/defrag-proof/plan.md`):
the names `os.CreateTemp(dir, "db.tmp.*")` can give the temporary database (`createDefragTmpDB`,
`backend.go:520`), and the claim on them its caller provides (`tmpNames`). **`defragTmpList` (with `decStr`
and `defragTmpName`, which define it) is trusted** since row 6b-2 (2026-12-19, #98): the snapshot directory's
invariant's open arm claims every name but `snap.snapDirNames ++ defragTmpList` (`snap.snapDirOwnAtC`), and the
defragmentation cell's share is the claim on exactly these names (`snap.defragTmpOwn`); both are read by trust-boundary
axioms (`snapDirInvH` in `SaveDBFrom.implOk`/`ReleaseSnapDBs.implOk`, `bootstrap.wp_proofRestart`'s contract), so
which names the list holds is part of what those axioms mean. It must be exactly the names `os.CreateTemp` can give
(below): a name missing from it would stay in the invariant's claim, one too many would be carved out of it. The
claim `tmpNames` and `dfgDir` below stay untrusted. `dfgDir` bundles the claim with the shared path and a share of
the directory's call permission. Lean-first (no Rocq counterpart).

`NameSet` admits only finite sets and their complements, and a prefix set (`db.tmp.` and anything) is
neither; but `os.CreateTemp`'s names are finitely many: `db.tmp.` and the random part, a `uint32` in
decimal (Go's `os/tempfile.go`, `nextRandom`: `itoa.Uitoa(uint(uint32(runtime_rand())))`), so `2 ^ 32`
names, which `defragTmpList` lists (chosen, as `snap.allW64`: the kernel then never unfolds the list).
-/
module

public import GooseLang.Ext.Fs.TreeShared
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt
public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.internal.strconv.FormatBasics

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Fs

/-- `n` in decimal, without leading zeros (Go's `itoa.Uitoa`): Perennial's `FormatUint(n, 10)` (`fmtUint`, the name
form `os.CreateTemp`'s spec states; ledger 2026-12-18), for the `uint32`s `defragTmpName` uses. -/
def decStr (n : Nat) : GoString := internal.strconv.fmtUint (W64 n) (W64 10)

/-- **`bn` is a name `os.CreateTemp(dir, "db.tmp.*")` can choose**: `db.tmp.` and a `uint32` in decimal
(`os/tempfile.go`: `prefix + nextRandom() + suffix`, the pattern's `*` replaced). -/
def defragTmpName (bn : GoString) : Prop :=
  ∃ n : Nat, n < 2 ^ 32 ∧ bn = go!"db.tmp." ++ decStr n

/-- A list of exactly the temporary names exists (`(List.range (2 ^ 32)).map _`). -/
theorem defragTmpList_exists : ∃ l : List GoString, ∀ b, b ∈ l ↔ defragTmpName b := by
  refine ⟨(List.range (2 ^ 32)).map (fun n => go!"db.tmp." ++ decStr n), fun b => ?_⟩
  constructor
  · intro hb
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hb
    exact ⟨n, List.mem_range.1 hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩

/-- **Every temporary name** (`defragTmpName`), listed: chosen, so that the kernel never unfolds the
`2 ^ 32`-element list (as `snap.allW64`, claim #34). -/
def defragTmpList : List GoString := Classical.choose defragTmpList_exists

theorem mem_defragTmpList (b : GoString) : b ∈ defragTmpList ↔ defragTmpName b :=
  Classical.choose_spec defragTmpList_exists b

section claim
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- **The claim on the free temporary names of the directory `j`**, at the share `q`, as the history `h`
has them: the claim (`osNames`) on every temporary name (`defragTmpList`) but those of `E` (the ones
already taken out, each with a claim of its own). `createDefragTmpDB` takes it whole (`q = 1`), takes one
name `bn ∉ E` out of it for its file and gives the rest back, `tmpNames j (bn :: E) 1 _`; the name's claim
merges back once the file is gone or renamed away (`osNames_merge`). The caller provides it; row 6 carves
it out of `snap.snapDirOwn`'s claim (`osNames_split` at `defragTmpList`, none of whose names is in
`snap.snapDirNames`). -/
def tmpNames [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (j : Ino) (E : List GoString) (q : Qp)
    (h : NamesH) : IProp GF :=
  osNames j ((NameSet.only defragTmpList).diff E) (DFrac.own q) h

/-- **The database file's directory and the free temporary names** for the defrag caller. -/
def dfgDir (path : GoString) (j : Ino) (h : NamesH) : IProp GF :=
  onFs iprop(∃ (R : Roots) (d bn : GoString) (qd qr : Qp), ⌜path = child d bn ∧ NameOk bn⌝ ∗ osInv ∗ osSharedInv R ∗
    osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qr ∗ tmpNames j [] 1 h)

end claim

end backend
end EtcdGrove
end Perennial
