/-
Lean-first (no Rocq counterpart).

# Parity B2: a reported `Ready`'s vote against the disk's (#33 parity B2, Sim round 28)

A reported `Ready` of a sync, unbatched node with no write queued is of a `ReadyKind` (`kindD_of`, the
derivation of `ldCtxD_of` at the binding's state before `GC`: it reads only the views and the
network); every kind keeps the term or raises it, and at the same term keeps the vote but for a node
with none (`kind_vote`). So the `Ready`'s vote clashes with no disk vote (`readyD_noClash`): what
`plusG` needs of the `Ready`'s certified vote (`antSim_memP_in`) and of the disk vote it replaces
(`antSim_readyS_in`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.MemCtx

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace AntSim

open GMap go_etcd_io.raft.v3 AntCheck

section kindVote
variable [GooseExts]

/-- **A kind's term and vote**: the term kept or raised; at the same term the vote kept, but for a
node with none. -/
theorem kind_vote {cf : CfgM} {id : w64} {net : List Msg} {xnet : List XMsg} {v : NodeView} {ps₁ : PState}
    {rd : ReadyD} (hk : ReadyKind cf id net xnet v ps₁ rd) (htb : uint.Z v.ps.term + 1 < 2 ^ 64) :
    uint.Z v.ps.term ≤ uint.Z ps₁.term ∧ (ps₁.term = v.ps.term → ps₁.vote = v.ps.vote ∨ v.ps.vote = W64 0) := by
  cases hk with
  | camp ht =>
    have e : uint.Z ps₁.term = uint.Z v.ps.term + 1 := by rw [ht]; word
    refine ⟨by omega, fun h => ?_⟩
    rw [h] at e; omega
  | grant m _ _ hc _ ht hv =>
    rcases hc with hc | ⟨hc, hv0, -⟩
    · refine ⟨by rw [ht]; omega, fun h => ?_⟩
      rw [ht] at h; rw [h] at hc; omega
    · exact ⟨by rw [ht, hc]; exact Int.le_refl _, fun _ => .inr hv0⟩
  | adopt m _ hlt ht hv =>
    refine ⟨by rw [ht]; omega, fun h => ?_⟩
    rw [ht] at h; rw [h] at hlt; omega
  | follow _ ht hv => exact ⟨by rw [ht]; exact Int.le_refl _, fun _ => .inl hv⟩
  | store m _ _ hft ht =>
    rcases hft with ⟨hlt, hv⟩ | ⟨he, -, hv⟩
    · refine ⟨by rw [ht]; omega, fun h => ?_⟩
      rw [ht] at h; rw [h] at hlt; omega
    · exact ⟨by rw [ht, he]; exact Int.le_refl _, fun _ => .inl hv⟩
  | hb m _ _ hft ht =>
    rcases hft with ⟨hlt, hv⟩ | ⟨he, -, hv⟩
    · refine ⟨by rw [ht]; omega, fun h => ?_⟩
      rw [ht] at h; rw [h] at hlt; omega
    · exact ⟨by rw [ht, he]; exact Int.le_refl _, fun _ => .inl hv⟩
  | win src rej mt _ _ _ _ hL =>
    have ht : ps₁.term = v.ps.term := by rw [hL.2.1]; rfl
    have hv : ps₁.vote = v.ps.vote := by rw [hL.2.2.1]; rfl
    exact ⟨by rw [ht]; exact Int.le_refl _, fun _ => .inl hv⟩
  | prop es _ _ _ _ _ _ ht hv => exact ⟨by rw [ht]; exact Int.le_refl _, fun _ => .inl hv⟩
  | cmt _ _ ht hv => exact ⟨by rw [ht]; exact Int.le_refl _, fun _ => .inl hv⟩
  | adoptX x _ _ _ _ hlt ht =>
    refine ⟨by rw [ht]; omega, fun h => ?_⟩
    rw [ht] at h; rw [h] at hlt; omega

/-- **A reported `Ready`'s kind** at the binding's state `S` (before `GC`): `ldCtxD_of`'s derivation,
which reads only the views and the network. -/
theorem kindD_of {msk : SimMask} (hmsk : msk ≤ mskB2) {R : RunCfg} {dec : CCDec} {S : State}
    {V : Fin R.N → NodeView} {net : List Msg} {xnet : List XMsg}
    {n : Fin R.N} {r₁ : RState} {rd : ReadyD} {Adm : List EntryM → CCState → Prop}
    (hin : InMask msk R net xnet) (hs1 : AntSimD R dec S V net xnet)
    (ha : R.md.async = false) (hbat : R.drv.batch = false)
    (hm : (V n).mems = []) (hparts : (V n).parts = [])
    (hr : ReachIn msk R dec Adm net xnet n (V n) r₁) (hro : ReadyOutP R n (V n) r₁ rd)
    (hrep : Reported (V n) rd) :
    ReadyKind (CfgM.simple R.voters0 ∅) (nodeId n) net xnet (V n) r₁.p rd ∧ (V n).dur = durOf (V n).r := by
  have hmsk' := SimMask.b1Of_le hmsk
  have hin' := hin.syncOff
  obtain ⟨hmd, hbt, hpar', hspl, -, -⟩ := hin'.b1 hmsk'
  have hsh := hs1.1
  have hvD := hs1.2.2.2.2 n
  have hu : (V n).undo ≠ none → (V n).made = false :=
    hvD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha hbat
  have hd : (V n).dur = durOf (V n).r := by
    have := hvD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hparts
    rw [hm] at this; exact this
  have hqn : S.queue[n.val]! = [] := by
    have hqi : QueueIs S n (V n) := hvD.2.2.2.2.1
    unfold QueueIs at hqi; rw [hqi, hm]; rfl
  have hv0 : NodeOk R.syncOff dec S net n (V n) := nodeOkD_syncOff ha hbat hm hparts hd hu hvD
  have hv : NodeOk R.syncOff dec (liftC S) net n (V n) := nodeOk_liftC hqn hv0
  have hnet : NetOk R.syncOff (liftC S) net := netOkD_toB1L ha hsh.2.2.2.2.2.1 hs1.2.2.1
  have hr' := hr.syncOff
  have hsn0 := hv.facts.snap0 (by rw [hmd])
  have hfp0 : (V n).r.fp = [] := hsn0.2.1
  have hdl : (V n).dur.log = (V n).ps.log := by
    rw [hd]; show (V n).r.fp ++ (V n).r.p.log = _; rw [hfp0]; rfl
  have hfp : r₁.fp = [] := (reach_keep hmsk' hin' hv hr').1.2.1.trans hfp0
  have hfl : r₁.full = r₁.p.log := by unfold RState.full; rw [hfp]; rfl
  have hro' := hro
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hsnapC, -, -⟩ := hro'
  have hsnr : rd.snap = none := (hsnapC (by rw [show R.md = R.syncOff.md from rfl, hmd])).2.1
  have hcf : (V n).r.cfg.cfg = CfgM.simple R.voters0 ∅ := (hv.facts.conf0 (by rw [hmd])).1
  have hrP := ReachIn.toP hmsk' hin' hnet hv hr'
  rw [hcf] at hrP
  have d7 : (V n).ps.outbox = [] := hv.facts.outbox
  have d8 : (V n).ps.base = base0 := hsn0.1
  have hin2 : ∀ m ∈ net, RdTy m.ty → InMsg m := fun m hm h4 => ⟨h4, hnet.2.2.1 m hm⟩
  have hqs : ∀ q ∈ (V n).qs, q.ty ≠ .preVoteResp → SelfMsg (nodeId n) (V n).ps.term q :=
    fun q hq hne => (hv.qs q hq).self hne
  have hqc : (V n).ps.role = .candidate → ∀ q ∈ (V n).qs, q.ty ≠ .preVoteResp → q.ty = .voteResp :=
    fun hc q hq hne => by
      rcases ((hv.qs q hq).notPre hne).2.2.2.2 with ⟨-, hl, -⟩ | ⟨h, -⟩
      · rw [hc] at hl; cases hl
      · exact h
  refine ⟨?_, hd⟩
  by_cases hch : Changed (V n) r₁.p
  · exact ready_kind hrP hro hfl hdl hsnr hch d8 (nodeId_ne_zero n) hv.voteSelf hin2 hqs hqc d7
  · exact kind_preFlag hro hfl hdl hch hrep hd hsnr hv.facts.preRole

/-- **A reported `Ready`'s vote clashes with no disk vote**, nor does its node's disk vote clash with
the `Ready`'s: at the disk's term (raft's, sync) the `Ready` keeps a nonzero vote. -/
theorem readyD_noClash {msk : SimMask} (hmsk : msk ≤ mskB2) {R : RunCfg} {dec : CCDec} {S : State}
    {V : Fin R.N → NodeView} {net : List Msg} {xnet : List XMsg}
    {n : Fin R.N} {r₁ : RState} {rd : ReadyD} {Adm : List EntryM → CCState → Prop}
    (hin : InMask msk R net xnet) (hs1 : AntSimD R dec S V net xnet)
    (ha : R.md.async = false) (hbat : R.drv.batch = false)
    (hm : (V n).mems = []) (hparts : (V n).parts = [])
    (hr : ReachIn msk R dec Adm net xnet n (V n) r₁) (hro : ReadyOutP R n (V n) r₁ rd)
    (hrep : Reported (V n) rd) (htb : TermRoom (V n)) :
    uint.Z (V n).dur.term ≤ uint.Z r₁.p.term ∧
      (r₁.p.term = (V n).dur.term → (V n).dur.vote ≠ W64 0 → r₁.p.vote = (V n).dur.vote) := by
  obtain ⟨hk, hd⟩ := kindD_of hmsk hin hs1 ha hbat hm hparts hr hro hrep
  obtain ⟨k1, k2⟩ := kind_vote hk htb
  have et : (V n).dur.term = (V n).ps.term := by rw [hd]; rfl
  have ev : (V n).dur.vote = (V n).ps.vote := by rw [hd]; rfl
  refine ⟨by rw [et]; exact k1, fun h1 h2 => ?_⟩
  rw [et] at h1; rw [ev] at h2 ⊢
  exact (k2 h1).resolve_right h2

end kindVote

end AntSim
end EtcdGrove
end Perennial
