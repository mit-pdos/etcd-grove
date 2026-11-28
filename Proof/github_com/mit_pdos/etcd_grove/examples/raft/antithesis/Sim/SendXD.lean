/-
Lean-first (no Rocq counterpart).

# Parity B2: `send` of a transfer message over `AntSimD` (`antSim_sendXD_in`)

B1's `antSim_sendX_in` (`XMsgs.lean`) over the B2 relation: the step is `sendS` with the facts and
confirmations kept, which clears the sender's undo record (B 510-524); `EffTerm` only rises
(`effTerm_sendS_ge`), so C4 and the restart facts carry over, and the new transfer message's term is
the sender's (`XPendOk`, its disk raft's state) (#33 parity B2, Sim round 25). The statement is the
harness's `antSim_sendXD_in.law` (`DrainB2SendWp.lean`), written out here so that the Sim imports no
harness module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.SendD
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.XMsgs

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace AntSim

open GMap go_etcd_io.raft.v3 AntCheck

section sendXD
variable [GooseExts]

/-- C4 after clearing node `n`'s undo record (`sendS` with the facts and confirmations kept). -/
theorem netOkD_clearU {R : RunCfg} {S : State} {net : List Msg} {n : Fin R.N}
    (hn : n.val < S.undo.length) (hnet : NetOkD R S net) :
    NetOkD R (sendS S n.val S.msgs S.confirmed) net := by
  have hge := effTerm_sendS_ge (M := S.msgs) (C := S.confirmed) hn
  obtain ⟨h1, hhb, h3, h4, h5, h6, h7, h8⟩ := hnet
  refine ⟨fun m hm => ?_, fun m hm hty j hdst => ⟨(hhb m hm hty j hdst).1, fun u hu hm' hut => ?_⟩,
    h3, h4, h5, h6, h7, h8.clear hn⟩
  · obtain ⟨hty, ⟨i, hsrc, k2, k3⟩, j, hdst, hj⟩ := h1 m hm
    refine ⟨hty, ⟨i, hsrc, k2.imp id (fun ⟨k, hk⟩ => ⟨k, Int.le_trans hk (hge k.val)⟩), k3⟩, j, hdst,
      fun hle => ?_⟩
    obtain ⟨r1, r2, r3, r4⟩ := hj (Int.le_trans (hge j.val) hle)
    exact ⟨r1, r2, r3, fun ht i hi => AckInD.sendS hn (fun f hf => hf) (r4 ht i hi)⟩
  · obtain ⟨-, hu'⟩ := sendS_undo_some hn hu
    exact (hhb m hm hty j hdst).2 u hu' hm' hut

/-- The restart facts after clearing node `n`'s undo record. -/
theorem undoBindOk_clearU {R : RunCfg} {S : State} {n : Fin R.N} (hn : n.val < S.undo.length)
    (hu : UndoBindOk R.N S) : UndoBindOk R.N (sendS S n.val S.msgs S.confirmed) := by
  obtain ⟨hu1, hu2, hu3, hu4⟩ := hu
  refine ⟨fun T hT => (hu1 T hT).imp id (fun h i => Int.lt_of_lt_of_le (h i) (effTerm_sendS_ge hn i.val)),
    fun j => (hu2 j).imp id (fun h => h.imp id (fun h i => Int.lt_of_lt_of_le (h i)
      (effTerm_sendS_ge hn i.val))), fun j u hu hm => ?_, hu4.clear hn⟩
  obtain ⟨-, hu'⟩ := sendS_undo_some hn hu
  exact hu3 j u hu' hm

/-- A node part after clearing node `n`'s undo record (`NodeOkD.sendD` with no message sent): the
pending transfer messages `xs` fewer, the undo record `u` and `made` `b` the caller's. -/
theorem NodeOkD.clearU {R : RunCfg} {dec : CCDec} {S : State} {net : List Msg} {k n : Fin R.N}
    {v : NodeView} (hn : n.val < S.undo.length) (hbat : R.drv.batch = false)
    (h : NodeOkD R dec S net k v) (xs : List XMsg) (hxs : ∀ x ∈ xs, x ∈ v.xpend) (u : Option DurW)
    (b : Bool)
    (hu : UndoIs (sendS S n.val S.msgs S.confirmed) k { v with xpend := xs, undo := u, made := b })
    (hsd : SyncDisk R { v with xpend := xs, undo := u, made := b })
    (huf : UndoFacts R { v with xpend := xs, undo := u, made := b })
    (hum : R.md.async = false → R.drv.batch = false → u ≠ none → b = false) :
    NodeOkD R dec (sendS S n.val S.msgs S.confirmed) net k { v with xpend := xs, undo := u, made := b } := by
  obtain ⟨d1, d2, -, -, d5, d6, d7, d8, d9, d10, d11, -, d13, d14, d15, d16, d17, d18, d19, -, d21,
    d22, d23, -, d25⟩ := h
  refine ⟨d1, d2, hsd, hu, d5, d6, d7, d8, ?_, d10, d11, fun hb' => (by rw [hbat] at hb'; cases hb'),
    fun x hx => d13 x (hxs x hx), d14, d15, d16, d17, d18, d19, huf, d21, d22, d23, hum, d25⟩
  intro hl
  obtain ⟨l1, l2, l3, l4, l5⟩ := d9 hl
  exact ⟨l1, l2, fun j i h1 h2 => AckInX.sendS hn (fun f hf => hf) (l3 j i h1 h2),
    fun j hj => (l4 j hj).imp id (AckInX.sendS hn (fun f hf => hf)), l5⟩

/-- **`send` of a transfer message over `AntSimD`** (`antSim_sendXD_in.law`, `DrainB2SendWp.lean`):
sync storage, no batching, no `mem` queued and no split write. -/
theorem antSim_sendXD_in :
    ∀ (msk : SimMask), msk ≤ mskB2 →
    ∀ (R : RunCfg) (dec : CCDec) (S : AntCheck.State) (V : Fin R.N → NodeView)
      (net : List Msg) (xnet : List XMsg) (evs : List AntCheck.Event) (G : RaftFacts)
      (n : Fin R.N) (x : XMsg) (rest : List XMsg),
      InMask msk R net xnet → SimPreD R dec S V net xnet evs G → R.md.async = false →
      R.drv.batch = false → (V n).xpend = x :: rest → Told (V n) → (V n).parts = [] →
      (V n).mems = [] →
      SimStepD R dec evs G (evSendX (nodeId n) (V n).byE x)
        (setV V n { V n with xpend := rest, undo := none, made := true }) net (xnet ++ [x]) := by
  intro msk _ R dec S V net xnet evs G n x rest _ hpre _ hbat hxp _ hparts hm
  refine simStepD_adapt hpre (diskVote_setV rfl rfl) fun hpreG => ?_
  obtain ⟨hp, hs, hl, hgo⟩ := hpreG
  obtain ⟨S1, hgc, hs1, hgo1⟩ := antSim_gcD hbat hs hl hgo
  obtain ⟨hsh, ⟨hb, hub⟩, hnet, hxn, hno⟩ := hs1
  have hc : S1.cfg = R.cfg := hsh.1
  have hv := hno n
  have hx : XPendOk R.N (nodeId n) (V n).ps x :=
    hv.2.2.2.2.2.2.2.2.2.2.2.2.1 x (by rw [hxp]; exact List.mem_cons_self ..)
  obtain ⟨hne, ⟨j, hj⟩, hle, hsrc⟩ := id hx
  have hsrv : S1.cfg.server.has (nameOf x.dst) = true := by
    rw [hc, R.server_eq, hj]; exact server_has j
  have hne' : (nameOf x.dst != nameOf (nodeId n)) = true := by
    rw [bne_iff_ne]; intro h; exact hne (nameOf_inj h)
  have hstep := sendX_eq n x (V n).byE hc hsrv hne' hsrc
  have hd : (V n).dur = durOf (V n).r := by
    have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hparts
    rw [hm] at this; exact this
  have hct : S1.currentTerm[n.val]! = uint.Z (V n).ps.term := by rw [hv.1.1, hd]; rfl
  obtain ⟨sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8, sh9, sh10, sh11, sh12, sh13, sh14⟩ := hsh
  have hn : n.val < S1.undo.length := by rw [sh11]; exact n.isLt
  have hgo2 : GlobalOk R (sendS S1 n.val S1.msgs S1.confirmed) net _ := hgo1
  have hrel : AntSimD R dec (sendS S1 n.val S1.msgs S1.confirmed)
      (setV V n { V n with xpend := rest, undo := none, made := true }) net (xnet ++ [x]) := by
    refine ⟨⟨sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8, sh9, sh10, by simpa [sendS] using sh11,
      sh12, sh13, sh14⟩, ⟨hb, undoBindOk_clearU hn hub⟩, netOkD_clearU hn hnet, fun y hy => ?_,
      fun k => ?_⟩
    · rcases List.mem_append.mp hy with hy | hy
      · exact (hxn y hy).imp fun i hi => Int.le_trans hi (effTerm_sendS_ge hn i.val)
      · rw [List.mem_singleton] at hy; subst hy
        exact ⟨n, by rw [effTerm_sendS_self hn, hct]; exact hle⟩
    · by_cases hk : k = n
      · subst hk
        simp only [setV, ite_true]
        have hsy := (hno k).2.2.1
        refine NodeOkD.clearU hn hbat (hno k) rest
          (fun y hy => by rw [hxp]; exact List.mem_cons_of_mem _ hy) none true ⟨?_, ?_⟩
          (fun a b c d => ⟨(hsy a b c d).1, (hsy a b c d).2.1, fun h => absurd rfl h⟩)
          (fun d hd => by simp at hd) (fun _ _ h => absurd rfl h)
        · change ((S1.undo.set k.val none)[k.val]!).isNone = true ↔ (none : Option DurW) = none
          rw [get!_set_self _ hn]; simp
        · intro p hp
          change (S1.undo.set k.val none)[k.val]! = some p at hp
          rw [get!_set_self _ hn] at hp; cases hp
      · simp only [setV, hk, ite_false]
        have hne2 : k.val ≠ n.val := fun h => hk (Fin.ext h)
        have hu : UndoIs (sendS S1 n.val S1.msgs S1.confirmed) k (V k) := by
          unfold UndoIs
          rw [show (sendS S1 n.val S1.msgs S1.confirmed).undo[k.val]! = S1.undo[k.val]! from
            get!_set_ne _ _ hne2]
          exact (hno k).2.2.2.1
        obtain ⟨-, -, d3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, d20, -, -, -, d24, -⟩ := hno k
        exact NodeOkD.clearU (v := V k) hn hbat (hno k) (V k).xpend (fun y hy => hy) (V k).undo
          (V k).made hu d3 d20 d24
  exact ⟨_, Prefix.snoc hp hgc hstep (violated_nil hb.1 hl hgo2), hrel, hgo2⟩

end sendXD

end AntSim
end EtcdGrove
end Perennial
