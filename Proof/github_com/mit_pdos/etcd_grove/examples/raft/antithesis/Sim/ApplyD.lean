/-
Lean-first (no Rocq counterpart).

# Parity B2: `apply` of a sync, unbatched node (`antSim_applyD_in`)

B1's `apply` (`Apply.lean`) over `AntSimD`: with no write queued and no split write in progress, after
`GC` (`antSim_gcD`), `Apply` (B 598-609, `apply_eq`) hands the committed entries out; its state is
`wrote`'s (the undo record goes: `wrote_relD`) with the applied index set, which only the node's own
`MemIs` reads (#33 parity B2, Sim round 23).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.WroteP
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.Apply

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace AntSim

open GMap go_etcd_io.raft.v3 AntCheck

section applyD
variable [GooseExts]

set_option maxHeartbeats 1000000 in
/-- **`apply`, sync B2** (`antSim_applyD_in.stmt`). -/
theorem antSim_applyD_in : antSim_applyD_in.stmt := by
  intro msk _ R dec S V net xnet evs G n hpre ha hbat hm hpar0 hce
  refine simStepD_adapt hpre (diskVote_setV rfl rfl) fun hpreG => ?_
  obtain ⟨hp, hs, hl, hgo⟩ := hpreG
  obtain ⟨S1, hgc, hs1, hgo1⟩ := antSim_gcD hbat hs hl hgo
  have hc : S1.cfg = R.cfg := hs1.1.1
  have hb := hs1.2.1.1
  obtain ⟨d1, d2, -, -, d5, -, -, d8, -⟩ := hs1.2.2.2.2 n
  have f4 : LogIdx (V n).dur.log := d8.2.2.2.1
  have f5 : (V n).delivered ++ (V n).ce <+: (V n).dur.log := d8.2.2.2.2.1
  have f6 := d8.2.2.2.2.2.1 ha
  rw [hm, hpar0] at f6
  obtain ⟨hcl, hag⟩ := hb.2.2.1 n
  have hmc : (((V n).delivered ++ (V n).ce).length : Int) ≤ S1.commitIndex[n.val]! := by
    rw [d1.2.2.2]
    have h1 : ((uint.nat (V n).dur.commit : Nat) : Int) = uint.Z (V n).dur.commit := by word
    have : ((V n).delivered ++ (V n).ce).length ≤ uint.nat (V n).dur.commit := f6
    omega
  have hag' : S1.chain.take ((V n).delivered ++ (V n).ce).length =
      (S1.log[n.val]!).take ((V n).delivered ++ (V n).ce).length := by
    have e : ((V n).delivered ++ (V n).ce).length =
        min ((V n).delivered ++ (V n).ce).length (S1.commitIndex[n.val]!).toNat := by omega
    rw [e, ← List.take_take, ← List.take_take, hag]
  have hq : S1.queue[n.val]! = [] := by
    have h5 : QueueIs S1 n (V n) := d5
    unfold QueueIs at h5; rw [h5, hm]; rfl
  have hstep := apply_eq n (V n) hc hce d2.2.1 d1.2.2.1 f4 f5 (by omega) hag' hq hmc
  let L : Int := (((V n).delivered ++ (V n).ce).length : Int)
  have hW := wrote_relD n hbat hs1
  obtain ⟨⟨sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8, sh9, sh10, sh11, sh12, sh13, sh14⟩, hbW, hnW, hxW,
    hnoW⟩ := hW
  have hgo2 : GlobalOk R (applyS S1 n.val L) net _ := hgo1
  have hn7 : n.val < S1.lastApplied.length := by rw [hs1.1.2.2.2.2.2.2.2.1]; exact n.isLt
  have hrel : AntSimD R dec (applyS S1 n.val L)
      (setV V n { V n with delivered := (V n).delivered ++ (V n).ce, ce := [], undo := none,
                           made := true }) net xnet := by
    refine ⟨⟨sh0, sh1, sh2, sh3, sh4, sh5, sh6, by simpa [applyS, sendS] using sh7, sh8, sh9, sh10,
      sh11, sh12, sh13, sh14⟩, hbW, hnW, hxW, fun k => ?_⟩
    by_cases hk : k = n
    · subst hk
      have h := hnoW k
      simp only [setV, ite_true] at h ⊢
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20,
        e21, e22, -, e24, e25, e26⟩ := h
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := e8
      refine ⟨e1, ⟨e2.1, ?_, e2.2.2⟩, e3, e4, e5, e6, e7, ⟨g1, g2, g3, g4, by simpa using g5,
        fun h => by simpa using g6 h, g7⟩, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20,
        e21, e22, fun h => absurd h (by rw [ha]; decide), e24, e25, e26⟩
      change (S1.lastApplied.set k.val L)[k.val]! = _
      rw [get!_set_self _ hn7]
    · have h := hnoW k
      simp only [setV, hk, ite_false] at h ⊢
      have hne : k.val ≠ n.val := fun h => hk (Fin.ext h)
      obtain ⟨e1, e2, e3⟩ := h
      refine ⟨e1, ⟨e2.1, ?_, e2.2.2⟩, e3⟩
      rw [show (applyS S1 n.val L).lastApplied[k.val]! = S1.lastApplied[k.val]! from get!_set_ne _ _ hne]
      exact e2.2.1
  exact ⟨_, Prefix.snoc hp hgc hstep (violated_nil hb.1 hl hgo2), hrel, hgo2⟩

end applyD

end AntSim
end EtcdGrove
end Perennial
