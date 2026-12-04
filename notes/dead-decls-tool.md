# `etc/dead-decls.py`: two caveats for its readers (#87, 2026-12-04)

Found while deleting #87's batches 1-4 (Rabia, SwiftPaxos, Gryff, Epaxos). The script is unchanged.

1. **"Modules no root imports" has false positives.** The list is the modules none of whose
   declarations appear in the Lean run's output (`seen_mods`), not the modules outside the roots'
   import closure. A module that declares nothing of its own is listed even when roots import it:
   a module that only re-exports others (`SwiftPaxos/.../swift/ChainHash.lean`, `Epaxos/.../Model/Proof/Laws.lean`,
   `Epaxos/.../wire/Varint.lean`), a `Results.lean` holding only `#print axioms`. Before deleting a
   listed module, check that no module imports it (`grep -rl "import <Module>$"`).

2. **The plain listing includes generated code and elaboration-only declarations.** Among the
   "unused declarations" are a driver's generated `BootTable`/`PkgTable` lemmas (`wfO_*`, `gOff_*`,
   `getIsPkgInit_wf`), the generated `Init.lean`'s `wp_initialize'`, derived instances
   (`instDecidableEq…`, `.decEq`), notation unexpanders (`_aux_…_unexpand_…`), and the files
   `etc/gen-*` / `etc/copy-part.py` write. None can be deleted by hand: change the generator, or leave
   them. Also listed, and needed although no term references them, are what elaboration uses
   without a trace: `rfl` lemmas in a simp set (`@[simp]`, `@[local goose_wp_simp_extra]`, or a
   `simp only [..]` argument), and instances the proof mode consults (`Persistent`, `Timeless`). The
   batches therefore deleted only declarations with no attribute, no `instance`, and whose name
   occurs nowhere else in the tree's `.lean` files (the translations aside), and rebuilt everything.
