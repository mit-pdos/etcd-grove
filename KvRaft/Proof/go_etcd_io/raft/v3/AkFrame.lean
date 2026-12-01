-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/AkFrame.lean` (etc/copy-part.py; rerun it, do not edit).
/-
(2026-11-30, #66 tier 2, T2 stage 2) `raft.Step.spec`'s frames with the append-response record
(`NGhost.ak`): `"%Hframe"` is `NetFrame` but for `gh.ak`, which a leader's `MsgAppResp` may grow by its
sender and the node's term (`AkStep`). The names of its two parts, and the ways back to `NetFrame`.
-/
module

public import KvRaft.Spec.go_etcd_io.raft.v3.raft__Step

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3

variable [GooseExts]

/-- How a step moves `NGhost.ak`: not at all, or (a leader's append response) by its sender and the
node's term (not the leader's own response). -/
abbrev AkStep (id : w64) (m : MessageM) (s s' : NState) : Prop :=
  s'.gh.ak = s.gh.ak ∨ (m.Type' = MsgAppResp ∧ m.From' ≠ id ∧ s.role = .leader ∧
    s'.gh.ak = insert (m.From', s.term) s.gh.ak)

/-- `raft.Step.spec`'s `"%Hframe"` conclusion: `NetFrame` but for `gh.ak`, which moves by `AkStep`. -/
abbrev NetFrameAk (id : w64) (m : MessageM) (s s' : NState) : Prop :=
  NetFrame s { s' with gh := s.gh } ∧ s'.gh = { s.gh with ak := s'.gh.ak } ∧ AkStep id m s s'

theorem NetFrame.toAk {id : w64} {m : MessageM} {s s' : NState} (H : NetFrame s s') : NetFrameAk id m s s' := by
  have hg := H.ns
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, a9, a10⟩ := H
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, rfl, a9, a10⟩, by rw [hg], .inl (by rw [hg])⟩

/-- Back to `NetFrame` when `ak` did not move. -/
theorem NetFrameAk.netFrame {id : w64} {m : MessageM} {s s' : NState} (H : NetFrameAk id m s s')
    (h : s'.gh.ak = s.gh.ak) : NetFrame s s' := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, -, a9, a10⟩, hg, -⟩ := H
  have hg' : s'.gh = s.gh := by rw [hg, h]
  exact ⟨a1, a2, a3, a4, a5, a6, a7, hg', a9, a10⟩

/-- Back to `NetFrame` at a type other than `MsgAppResp`. -/
theorem NetFrameAk.of_ne {id : w64} {m : MessageM} {s s' : NState} (H : NetFrameAk id m s s')
    (h : m.Type' ≠ MsgAppResp) : NetFrame s s' :=
  H.netFrame (H.2.2.resolve_right (fun h' => h h'.1))

/-- Back to `NetFrame` at the node's own response. -/
theorem NetFrameAk.of_self {id : w64} {m : MessageM} {s s' : NState} (H : NetFrameAk id m s s')
    (h : m.Type' = MsgAppResp → m.From' = id) : NetFrame s s' :=
  H.netFrame (H.2.2.resolve_right (fun h' => h'.2.1 (h h'.1)))

/-- Back to `NetFrame` at a non-leader. -/
theorem NetFrameAk.of_role {id : w64} {m : MessageM} {s s' : NState} (H : NetFrameAk id m s s')
    (h : s.role ≠ .leader) : NetFrame s s' :=
  H.netFrame (H.2.2.resolve_right (fun h' => h h'.2.2.1))

/-- The ghost state but `ak` kept, and the rest of `NetFrame`. -/
theorem NetFrameAk.gh {id : w64} {m : MessageM} {s s' : NState} (H : NetFrameAk id m s s') :
    s'.gh = { s.gh with ak := s'.gh.ak } := H.2.1

end EtcdGrove
end Perennial
