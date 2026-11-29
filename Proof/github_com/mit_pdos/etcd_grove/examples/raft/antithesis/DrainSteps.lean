/-
Lean-first (no Rocq counterpart). #33 parity B1, driver group E (`node.drain`): **the drain's
per-report Sim steps**, in the shape `HarnessReport.report_upd` takes (`hstep`), over the Sim's
`_in` theorems at `mskB1` (S4's `DrainSteps`, over `Fin R.N`, `xnet` and `SimStep`):
- `inMask_b1_of`, `rnLe_scopeMd_b1`: a run of B1's off bits is within `mskB1` (`InMask`), from its
  relation (`AntSim`: every message sent under the run's mask);
- `FactsLe`, `globalOk_mono`: raft's facts grown, which keeps `GlobalOk` (new leaders past the boot
  term in a bootstrapped run, the acknowledgements unchanged);
- `readyHstep` (`antSim_ready_in`, over the `.loop` phase's `Reach` through `reachIn_b1`),
  `sendHstep` (`antSim_send_in`), `sendXHstep` (`antSim_sendX_in`), `applyHstep`
  (`antSim_apply_in`), `readHstep` (`antSim_read_in`).
`antSim_readyA.law`: `antSim_ready_in`'s statement at any `Adm` (the `.loop` phase's `Reach` is at
`AdmFold`; the Sim's proof reads `Adm` nowhere: `rdCtx_of` goes through `ReachIn.toP`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainBridge
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.ReadyMain
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.ReadyWin
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.Stmts
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.Send
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.XMsgs
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.Apply
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.Reads

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-! ## The run within `mskB1` -/

/-! ## Raft's facts grown -/

/-- **Raft's facts `G'` extend `G`** (S4's `RaftFacts.Le` at `R`): every list grown, the committed
log extended, a new leader past the boot term in a bootstrapped run. -/
def FactsLe (R : AntSim.RunCfg) (G G' : AntSim.RaftFacts) : Prop :=
  (∀ x ∈ G.leaders, x ∈ G'.leaders) ∧
  (∀ x ∈ G'.leaders, x ∉ G.leaders → R.boot = true → 2 ≤ uint.Z x.2) ∧
  (∀ x ∈ G.votes, x ∈ G'.votes) ∧ (∀ x ∈ G.logs, x ∈ G'.logs) ∧ (∀ x ∈ G.camps, x ∈ G'.camps) ∧
  G.committed <+: G'.committed ∧ (∀ x ∈ G.commits, x ∈ G'.commits)

theorem FactsLe.refl (R : AntSim.RunCfg) (G : AntSim.RaftFacts) : FactsLe R G G :=
  ⟨fun _ h => h, fun _ h h' => absurd h h', fun _ h => h, fun _ h => h, fun _ h => h,
    List.prefix_refl _, fun _ h => h⟩

/-- **`GlobalOk` is kept by larger facts** (S4's `globalOk_mono`). -/
theorem globalOk_mono {R : AntSim.RunCfg} {S : AntCheck.State} {net : List Msg}
    {G G' : AntSim.RaftFacts} (hG : AntSim.GlobalOk R S net G) (hle : FactsLe R G G') :
    AntSim.GlobalOk R S net G' := by
  obtain ⟨hl, hv, hlog, hled, ⟨c, hc, hch⟩, htl, happ, ⟨hbl, hbt⟩⟩ := hG
  obtain ⟨hL, hLn, hV, hLg, hC, hP, hCs⟩ := hle
  refine ⟨?_, ?_, ?_, ?_, ⟨c, ?_, ?_⟩, ?_, ?_, ⟨hLg _ hbl, ?_⟩⟩
  · intro l h
    rcases hl l h with h0 | ⟨j, t, hm, h1, h2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨j, t, hL _ hm, h1, h2⟩
  · intro x h
    obtain ⟨a, t, c, hm, h1, h2, h3⟩ := hv x h
    exact ⟨a, t, c, hV _ hm, h1, h2, h3⟩
  · intro n
    obtain ⟨l, hm, h1⟩ := hlog n
    exact ⟨l, hLg _ hm, h1⟩
  · intro p h
    rcases hled p h with h0 | ⟨l, hm, h1, t, l0, h2, h3, h4⟩
    · exact Or.inl h0
    · exact Or.inr ⟨l, hLg _ hm, h1, t, l0, h2, hC _ h3, h4⟩
  · exact Nat.le_trans hc hP.length_le
  · rw [hch]
    obtain ⟨d, hd⟩ := hP
    rw [← hd, List.take_append_of_le_length hc]
  · intro p h
    obtain ⟨h0, x, h1, h2⟩ := htl p h
    exact ⟨h0, x, h1, hCs _ h2⟩
  · intro m hm hty
    obtain ⟨l, hl', h1⟩ := happ m hm hty
    exact ⟨l, hLg _ hl', h1⟩
  · intro hb j t hjt
    by_cases hin : (j, t) ∈ G.leaders
    · exact hbt hb j t hin
    · exact hLn (j, t) hjt hin hb

/-- Node `j`'s view replaced by one with a certified full log keeps every view's certified. -/
theorem setV_logs {R : AntSim.RunCfg} {V : Fin R.N → AntSim.NodeView} {j : Fin R.N}
    {v' : AntSim.NodeView} {G0 G : AntSim.RaftFacts}
    (hlogs : ∀ i : Fin R.N, (V i).r.full ∈ G0.logs) (hle : ∀ x ∈ G0.logs, x ∈ G.logs)
    (hv' : v'.r.full ∈ G.logs) : ∀ i : Fin R.N, (AntSim.setV V j v' i).r.full ∈ G.logs := by
  intro i
  unfold AntSim.setV
  split
  · exact hv'
  · exact hle _ (hlogs i)

/-! ## The reports' steps -/

/-- The view after a `send` report of its next pending message (`rest` left). -/
abbrev sendView (v : AntSim.NodeView) (rest : List Msg) : AntSim.NodeView :=
  { v with pend := rest, undo := none, made := true }

/-- The view after a transfer message's `send` report. -/
abbrev sendXView (v : AntSim.NodeView) (rest : List XMsg) : AntSim.NodeView :=
  { v with xpend := rest, undo := none, made := true }

/-- The view after the `apply` report. -/
abbrev applyView (v : AntSim.NodeView) : AntSim.NodeView :=
  { v with delivered := v.delivered ++ v.ce, ce := [], undo := none, made := true }

/-- The view after a `read` report of its next read state `rs` (`rest` left). -/
abbrev readView (v : AntSim.NodeView) (rs : ReadStateM) (rest : List ReadStateM) : AntSim.NodeView :=
  { v with rpend := rest, reads := v.reads.filter (fun p => decide (p.1 ≠ rs.RequestCtx')) }

/-! ### A transfer message's destination -/

/-- **A `Ready`'s transfer message is to a server**: its certificates' maps (`isRaftMsg_xdst`: a
`MsgTimeoutNow`'s destination has an acknowledgement map, a stamped `MsgTransferLeader`'s a winners
map) and `antCluster`'s names facts (those maps named for the run's servers only); a
`MsgTransferLeader` stamped (`XReadyOk`). `xPendOk_of`'s `htn`/`htr`. -/
theorem xdst_server {R : AntSim.RunCfg} {γr : RaftNames} {st : MsgSt} {x : XMsg}
    (hx : xmsgOf st = some x)
    (hcert : (st.msg.Type' = MsgTimeoutNow → (γr.reAcks !! st.msg.To').isSome) ∧
      (st.msg.Type' = MsgTransferLeader → st.msg.Term' ≠ W64 0 → (γr.reWins !! st.msg.To').isSome))
    (hacks : ∀ a : w64, (γr.reAcks !! a).isSome → ∃ j : Fin R.N, a = AntSim.nodeId j)
    (hwins : ∀ a : w64, (γr.reWins !! a).isSome → ∃ j : Fin R.N, a = AntSim.nodeId j)
    (htl : x.ty = .transferLeader → x.term ≠ W64 0) :
    ∃ j : Fin R.N, x.dst = AntSim.nodeId j := by
  unfold xmsgOf at hx
  by_cases h1 : st.msg.Type' = MsgTimeoutNow
  · rw [if_pos h1] at hx; cases hx; exact hacks _ (hcert.1 h1)
  · rw [if_neg h1] at hx
    by_cases h2 : st.msg.Type' = MsgTransferLeader
    · rw [if_pos h2] at hx; cases hx; exact hwins _ (hcert.2 h2 (htl rfl))
    · rw [if_neg h2] at hx; cases hx

end pure

end AntHarness
end EtcdGrove
end Perennial
