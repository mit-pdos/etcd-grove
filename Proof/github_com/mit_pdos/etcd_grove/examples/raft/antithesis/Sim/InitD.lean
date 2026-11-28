/-
Lean-first (no Rocq counterpart).

# The refinement to Antithesis's binding: the initial state, B2 (#33 parity B2)

`antSim_initD` (`StmtsB2.lean`): B1's `antSim_init` over `AntSimD` and `GlobalOkV`, at the same state
`initS` (`antSim_initS`). Its B2 bookkeeping holds at the start: no undo record, no announced write, no
storage job or apply queued, nothing sent, every node a follower with commit 0; and `certPart` removes
nothing (`initS` records no vote). Bootstrapped, a fresh view's disk is its own state, the boot state
(term 1, the boot log), so `NodeFactsD`'s boot-length bound holds with equality.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.Init
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.BindM

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace AntSim

open AntCheck

open GMap

section initD
variable [GooseExts]

/-- `initS` records no vote, so `certPart` keeps it. -/
theorem certPart_initS {R : RunCfg} (V : Fin R.N → NodeView) : certPart V (initS R) = initS R := rfl

/-- The B2 restart facts at `initS`: no undo record, nothing recorded. -/
theorem undoBindOk_initS (R : RunCfg) : UndoBindOk R.N (initS R) := by
  have hu : ∀ j : Fin R.N, (initS R).undo[j.val]! = none := fun j => rep_get (R := R) (none : Option Pre) j
  have hconf : ∀ n : Fin R.N, (initS R).confirmed[n.val]! =
      (if R.boot then { term := 1, index := 1 } else {}) := fun n => rep_get _ n
  refine ⟨fun T hT => (by change 0 < tlOld [] T at hT; simp [tlOld] at hT), fun j => ?_,
    fun j u hu' => (by rw [hu j] at hu'; cases hu'),
    ⟨fun j u hu' => (by rw [hu j] at hu'; cases hu'), fun r hr => (by cases hr), fun f hf => (by cases hf),
      fun j r hr => (by cases hr)⟩⟩
  rw [hconf]
  cases hb : R.boot
  · left; rfl
  · right; left; rw [initS_ledLog, hb]; simp [TermFn.has]

/-- A fresh view's `NodeOkD` from its `NodeOk` at `initS`. -/
theorem nodeOkD_initS {R : RunCfg} {dec : CCDec} (n : Fin R.N) (v : NodeView)
    (hV : FreshView R v ∧ v.jobs = [] ∧ v.ajobs = []) (h : NodeOk R dec (initS R) [] n v) :
    NodeOkD R dec (initS R) [] n v := by
  obtain ⟨⟨⟨hterm, -, -, hrole, -, -, -, hlog0, hcommit, -, -, -, -, -, -, hfp, -⟩, hdel, hdur, hundo, hmems,
    -, -, -, -, -, ⟨-, hpend, -, hce, -⟩, -, -, -⟩, hj, haj⟩ := hV
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, hf, -, -, hp, hx, hqs, ht, hca, hxc, hlo, hvs⟩ := h
  obtain ⟨f1, f2, f3, f4, f5, -, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩ := hf
  have hfull : v.r.full = bootLog R := by rw [RState.full, hfp, hlog0]; rfl
  refine ⟨d1, d2, d3, d4, d5, d6, d7,
    ⟨fun _ => f1, f2, f3, f4, f5, fun _ => ?_, f7, f8, f9, f10, f11, f12, f13, f14, f15,
      fun hc => ?_, ?_, fun hl => ?_, fun _ => ?_⟩,
    fun hl => ?_, fun hc => ?_, fun _ => hp, fun _ _ q hq => ?_, hx, fun q hq => .inl (hqs q hq), ht, hca,
    hxc, hlo, hvs, fun d hd => ?_, fun _ => ?_, ?_, fun _ => ?_, fun _ _ hu => absurd hundo hu, fun _ => ?_,
    fun _ _ m hm => ?_⟩
  · rw [hdel, hce]; exact Nat.zero_le _
  · rw [hrole] at hc; cases hc
  · intro e he
    rw [hlog0] at he; rw [hterm]
    unfold bootLog at he
    cases hb : R.boot <;> simp [hb] at he
    subst he; simp [bootEnt]
  · rw [hrole] at hl; cases hl
  · rw [hdur]; simp only [durOf]; rw [hfull]; exact Nat.le_refl _
  · rw [hrole] at hl; cases hl
  · rw [hrole] at hc; cases hc
  · rw [hpend] at hq; cases hq
  · rw [hundo] at hd; cases hd
  · rw [hmems]; exact hdur
  · refine ⟨fun _ => ⟨hj, haj⟩, (by rw [hj]; simp), (by rw [haj]; simp), fun _ _ => (by rw [hmems, hj]; rfl),
      fun j hj' => (by rw [hj] at hj'; cases hj'), fun _ q hq => (by rw [hpend] at hq; cases hq)⟩
  · simp only; rw [hdel, haj]; simp [logOf]
  · refine ⟨?_, ?_, .inl hcommit⟩
    · rw [hcommit]; simp
    · rw [hcommit]; simp
  · rw [hmems] at hm; cases hm

/-- **The initial state, B2** (B 755-764). -/
theorem antSim_initD : antSim_initD.stmt := by
  intro R dec V hV
  obtain ⟨⟨hsh, hb, -, -, hn⟩, hg⟩ := antSim_initS R dec V (fun n => (hV n).1)
  have hx : XNetOkD R (initS R) [] := fun x hx => by cases hx
  refine ⟨initS R, prefix_init R, ⟨hsh, ⟨bindingOkM_of_B1 (fun i => rep_get _ i) hb, undoBindOk_initS R⟩,
    ?_, hx, fun n => nodeOkD_initS n (V n) (hV n) (hn n)⟩, fun G hG => ?_⟩
  · unfold NetOkD HbCommitOkD NetShape LeadCommitMsgOkD NetUndoOk
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro m hm <;> cases hm
  · unfold GlobalOkV; rw [certPart_initS]; exact hg G hG

end initD

end AntSim
end EtcdGrove
end Perennial
