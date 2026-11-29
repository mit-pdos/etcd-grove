/-
Lean-first (no Rocq counterpart). #33 parity B2 (`notes/antithesis-parity-design.md` §3.5, §4; the
vocabulary is `HarnessDur.lean`'s): the spec of `(*node).parts(hs, ents)`, `node.parts.specB2`.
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

/-- **`(*node).parts(hs, ents)` under B2**: one write (`Split = 0`, B1's), or `splitTermEntriesCommit`'s
up to three: the term and vote with the old commit, the entries, the commit (each part's `after` the
hard state on disk after it). -/
abbrev node.parts.specB2 : Prop :=
  ∀ (c : Loc) (γ : AntNamesB2) (n : Loc) (j : Fin γ.R.N) (hp hp0 : Loc) (sl : GoSlice) (h h0 : HardStateM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.antithesis ∗
      antClusterB2 c γ ∗ nodeROB2 c γ n j ∗ n.[H.node, go!"hs"] ↦ hp0 ∗ hsRO hp h ∗ hsRO hp0 h0 ∗
      ⌜γ.mode.Split' = W64 0 ∨ γ.mode.Split' = W64 1⌝ }}
    (App (App (Val (n @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.ty @!! go!"parts")) (Val #hp)) (Val #sl))
  {{ (out : GoSlice) (ps : List H.part), RET #out; n.[H.node, go!"hs"] ↦ hp0 ∗ out ↦* ps ∗
      ⌜γ.mode.Split' = W64 0 → ps = [({ hs' := if hp = hp0 then null else hp, ents' := sl, after' := hp } : H.part)]⌝ ∗
      ⌜γ.mode.Split' = W64 1 → ps.length ≤ 3 ∧ ∀ p ∈ ps, p.ents' = sl ∨ p.ents' = slice.nil⌝ ∗
      [∗list] p ∈ ps, ∃ (ha : HardStateM) (oh : Option HardStateM),
        hsRO p.after' ha ∗ hsOptRO p.hs' oh ∗
        ⌜ha = h ∨ ha = h0 ∨ (ha.Term' = h.Term' ∧ ha.Vote' = h.Vote' ∧ ha.Commit' = h0.Commit')⌝ ∗
        ⌜∀ h', oh = some h' → h' = ha⌝ }}

end spec

end AntHarness
end EtcdGrove
end Perennial
