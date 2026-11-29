/-
Lean-first (no Rocq counterpart). #33 parity B2 (`notes/antithesis-parity-design.md` §3.5, §4; the
vocabulary is `HarnessDur.lean`'s): the spec of `(*node).reads(rd)`, `node.reads.specB2`.
(Until 2026-11-28 it was in `SpecsB2.lean`, beside B1's spec of this file, removed with B1's proofs.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessDur

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

/-- **The `read` reports of the read states `rss` under B2, kill-aware** (`readsAfter`'s): at the kill
fields `dead fuse` before the next `emit`, each report's update asked for only when that `emit` records
(`emitStep`), its continuation the rest; where an `emit` does not record, the caller's state `Q rss`
with `rss` the read states left unreported (`Q []`: all reported). -/
def readsAfterB2 (γr : GName) (nm : AntCheck.Str) (Q : List ReadStateM → IProp GF) :
    Bool → w64 → List ReadStateM → IProp GF
  | _, _, [] => Q []
  | d, f, r :: rs =>
    if (emitStep d f).1 then
      iprop(⧗ 2 -∗ reports γr [atNode nm (readEvM r)]
        (readsAfterB2 γr nm Q (emitStep d f).2.1 (emitStep d f).2.2 rs))
    else Q (r :: rs)

/-- **`(*node).reads(rd)` under B2**: per read state, `reportCause` (the handled message's `recv`, the
first time) and `emit(read)`, each of which may kill (`causeStep`, `emitStep`): the updates asked for
only where they record (`readsAfterB2`), the caller's state given back at the first that does not
(`Q (rss.drop k)`, `k` the read states reported), all of them while alive. -/
abbrev node.reads.specB2 : Prop :=
  ∀ (c : Loc) (γ : AntNamesB2) (n : Loc) (j : Fin γ.R.N) (rd : go_etcd_io.raft.v3.Ready)
    (rss : List ReadStateM) (cl : Loc) (o : Option AntCheck.Event) (Q : List ReadStateM → IProp GF)
    (dead : Bool) (fuse : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.antithesis ∗
      antClusterB2 c γ ∗ nodeROB2 c γ n j ∗ killOwn n dead fuse ∗ readStatesPts rd.ReadStates' rss ∗
      n.[H.node, go!"cause"] ↦ cl ∗ pendingCause cl o ∗
      (if rss = [] then Q [] else
        if (causeStep o dead fuse).1 then
          reports γ.strm (o.toList.map (atNode (AntSim.nameOf (AntSim.nodeId j))))
            (readsAfterB2 γ.strm (AntSim.nameOf (AntSim.nodeId j)) Q (causeStep o dead fuse).2.1
              (causeStep o dead fuse).2.2 rss)
        else Q rss) }}
    (App (Val (n @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.ty @!! go!"reads")) (Val #rd))
  {{ (dead' : Bool) (fuse' : w64) (k : Nat), RET #(); killOwn n dead' fuse' ∗
      readStatesPts rd.ReadStates' rss ∗
      (if rss = [] then n.[H.node, go!"cause"] ↦ cl ∗ pendingCause cl o else n.[H.node, go!"cause"] ↦ null) ∗
      Q (rss.drop k) ∗
      ⌜(dead' = false → k = rss.length) ∧ (dead = true → dead' = true) ∧
        (uint.Z fuse = 0 → dead' = dead ∧ fuse' = fuse)⌝ }}

end spec

end AntHarness
end EtcdGrove
end Perennial
