/-
Lean-first (no Rocq counterpart).

# Parity B2: a fresh node's `boot` over `AntSimD` (`antSim_bootD_in`, #33 parity B2, Sim round 28)

B1's `antSim_boot` (`Boot.lean`) over the B2 relation: after `GC` (`antSim_gcD`), `Boot` (B 162-194) of a
fresh node takes the current branch (its variables are the boot state's) and changes only its pending
message (its undo record is already empty, `UndoIs`), which only its `told` clause reads.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.BootR
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.Boot

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace AntSim

open AntCheck

section bootD
variable [GooseExts]

/-- **`boot` of a fresh node** over `AntSimD` (`antSim_bootD_in.stmt`). -/
theorem antSim_bootD_in : antSim_bootD_in.stmt := by
  intro msk hmsk R dec S V net xnet evs G n hin hpre hfv
  refine simStepD_adapt hpre (diskVote_setV rfl rfl) fun hpreG => ?_
  obtain ⟨hp, hs, hl, hgo⟩ := hpreG
  obtain ⟨-, hbat⟩ := hin.b2sync hmsk
  obtain ⟨S1, hgc, hs1, hgo1⟩ := antSim_gcD hbat hs hl hgo
  obtain ⟨hsh, hb, hn, hxn, hno⟩ := hs1
  have hc : S1.cfg = R.cfg := hsh.1
  obtain ⟨hd, hm, -, hU, hQ, hRd, -⟩ := hno n
  obtain ⟨⟨hterm, hvote, _, hrole, _, _, _, hlog, hcommit, _, _, _, _, _, _, hfp, -⟩, hdel, hdur, hundo, hmems,
    hcv, hca, hpre', hreads, _, _, htold, _, _⟩ := hfv
  have hct : S1.currentTerm[n.val]! = bootT R := by
    rw [hd.1, hdur]; simp only [durOf]; rw [hterm]; unfold bootT; cases R.boot <;> rfl
  have hvt : S1.vote n.val = [] := by rw [hd.2.1, hdur]; simp only [durOf]; rw [hvote, nameOf_zero]
  have hci : S1.commitIndex[n.val]! = 0 := by rw [hd.2.2.2, hdur]; simp only [durOf]; rw [hcommit]; rfl
  have hlg : S1.log[n.val]! = logOf (bootLog R) := by
    rw [hd.2.2.1, hdur]; simp only [durOf]; rw [RState.full, hfp, hlog]; rfl
  have hnN : n.val < R.N := n.isLt
  have hun : S1.undo.set n.val none = S1.undo := by
    have : S1.undo[n.val]! = none := by
      cases h : S1.undo[n.val]! with
      | none => rfl
      | some u => exact absurd (hU.1.mpr hundo) (by rw [h]; simp)
    conv => lhs; rw [← this]
    exact set_get!_self (by rw [hsh.2.2.2.2.2.2.2.2.2.2.2.1]; exact hnN)
  have hS2 : { bootRes S1 n.val with i := S1.i + 1 } =
      { S1 with pending := S1.pending.set n.val [], i := S1.i + 1 } := by
    have hq : S1.queue.set n.val [] = S1.queue := by
      have : S1.queue[n.val]! = [] := by
        have hq' : QueueIs S1 n (V n) := hQ
        unfold QueueIs at hq'; rw [hq', hmems]; rfl
      conv => lhs; rw [← this]
      exact set_get!_self (by rw [hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hnN)
    have hr : S1.reads.set n.val [] = S1.reads := by
      have : S1.reads[n.val]! = [] := by
        have h1 := hRd.1; rw [hreads] at h1; exact List.map_eq_nil_iff.mp h1
      conv => lhs; rw [← this]
      exact set_get!_self (by rw [hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hnN)
    have hro : S1.role.set n.val follower = S1.role := by
      have : S1.role[n.val]! = follower := by rw [hm.1, hrole]; rfl
      conv => lhs; rw [← this]
      exact set_get!_self (by rw [hsh.2.2.2.2.2.2.1]; exact hnN)
    have hla : S1.lastApplied.set n.val 0 = S1.lastApplied := by
      have : S1.lastApplied[n.val]! = 0 := by rw [hm.2.1, hdel]; rfl
      conv => lhs; rw [← this]
      exact set_get!_self (by rw [hsh.2.2.2.2.2.2.2.1]; exact hnN)
    have hco : S1.config.set n.val S1.initConf = S1.config := by
      have : S1.config[n.val]! = S1.initConf := by
        rw [hm.2.2.1, hcv, confView_c0]; unfold State.initConf; rw [hc]
      conv => lhs; rw [← this]
      exact set_get!_self (by rw [hsh.2.2.2.2.2.2.2.2.1]; exact hnN)
    have hca' : S1.confAt.set n.val 0 = S1.confAt := by
      have : S1.confAt[n.val]! = 0 := by rw [hm.2.2.2, hca]; rfl
      conv => lhs; rw [← this]
      exact set_get!_self (by rw [hsh.2.2.2.2.2.2.2.2.2.1]; exact hnN)
    unfold bootRes
    rw [hq, hr, hro, hla, hco, hca', hun]
  have hstep := boot_eq n hc hct hvt hci hlg
  rw [hS2] at hstep
  obtain ⟨sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8, sh9, sh10, sh11, sh12, sh13, sh14⟩ := hsh
  have hgo2 : GlobalOk R { S1 with pending := S1.pending.set n.val [], i := S1.i + 1 } net _ := hgo1
  have hrel : AntSimD R dec { S1 with pending := S1.pending.set n.val [], i := S1.i + 1 }
      (setV V n { V n with alive := true }) net xnet := by
    refine ⟨⟨sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8, sh9, sh10, sh11,
      by simpa using sh12, sh13, sh14⟩, hb, hn, hxn, fun j => ?_⟩
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20,
      d21, d22, d23, d24, d25, d26⟩ := hno j
    by_cases hj : j = n
    · subst hj
      rw [show setV V j { V j with alive := true } j = { V j with alive := true } by simp [setV]]
      refine ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, ?_, d16, d17, d18, d19, d20,
        d21, d22, d23, d24, d25, d26⟩
      intro ht; change (V j).told = true at ht; rw [htold] at ht; cases ht
    · rw [show setV V n { V n with alive := true } j = V j by simp [setV, hj]]
      have hne : j.val ≠ n.val := fun h => hj (Fin.ext h)
      refine ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, ?_, d16, d17, d18, d19, d20,
        d21, d22, d23, d24, d25, d26⟩
      intro ht
      rw [show (S1.pending.set n.val [])[j.val]! = S1.pending[j.val]! from get!_set_ne _ _ hne]
      exact d15 ht
  exact ⟨_, Prefix.snoc hp hgc hstep (violated_nil hb.1.1 hl hgo2), hrel, hgo2⟩

end bootD

end AntSim
end EtcdGrove
end Perennial
