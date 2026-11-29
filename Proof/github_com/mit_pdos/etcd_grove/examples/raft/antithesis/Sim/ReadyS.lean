/-
Lean-first (no Rocq counterpart).

# Parity B2: a sync, unbatched `ready` over `AntSimD` (`readyS_step`)

A reported `Ready` of a node with no write queued and no split write in progress, in a sync,
unbatched run: its context (`rdCtxD_of`: `ldCtxD_of` for the run with the driver modes off, the new
view's kind-independent fields `afterOk_loc`, the leaders' own records, C4's announced commits), B1's
kind proofs (`ready_nonleader` with `ready_win`, `ready_prop`, `ready_cmt`: `Ready`'s evaluation and
`ReadyOk`, node-local since Sim round 25), the node's B2 part at the new state (`nodeOkD_ofB1` of B1's
`rd_node_self1`; its leader part `readyS_leaderPart`), then `ready_relD` (#33 parity B2, Sim round 25).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.ReadyRelD
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.ReadyMain
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.ReadyWin
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.Stmts
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.CandLt
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.KindVote

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace AntSim

open GMap go_etcd_io.raft.v3 AntCheck

section readyS
variable [GooseExts]

/-- `ReadyOk` reads no driver mode: the run with them off has the same. -/
theorem ReadyOk.ofSyncOff {R : RunCfg} {dec : CCDec} {S : State} {V : Fin R.N → NodeView}
    {net : List Msg} {G : RaftFacts} {n : Fin R.N} {w : NodeView} {t1 : Int} {vo : Option Str}
    {L1 : List Entry} {c : Int} {ro : List Str} {cf : Confirmed} {M : List Fact} {Vs : List VoteRec}
    {ld : List LeaderRec} {ll : TermFn (List Entry)} {p : Pre} {ch : List Entry} {tl : TermFn Int}
    {vi : SSet} {r : MemResult}
    (h : ReadyOk R.syncOff dec S V net G n w t1 vo L1 c ro cf M Vs ld ll p ch tl vi r) :
    ReadyOk R dec S V net G n w t1 vo L1 c ro cf M Vs ld ll p ch tl vi r := by
  obtain ⟨⟩ := h
  constructor <;> assumption

/-- **`RdCtx` over `AntSimD`** (no write queued, no split write in progress, sync, unbatched): `GC`
to `S1`, `AntSimD` and `GlobalOk` there, and the context of the run with the driver modes off. -/
theorem rdCtxD_of {msk : SimMask} (hmsk : msk ≤ mskB2) {R : RunCfg} {dec : CCDec} {S : State}
    {V : Fin R.N → NodeView} {net : List Msg} {xnet : List XMsg} {evs : List Event} {G : RaftFacts}
    {n : Fin R.N} {r₁ : RState} {rd : ReadyD} {Adm : List EntryM → CCState → Prop}
    (hin : InMask msk R net xnet) (hpre : SimPreG R dec S V net xnet evs G)
    (ha : R.md.async = false) (hbat : R.drv.batch = false)
    (hm : (V n).mems = []) (hparts : (V n).parts = [])
    (hr : ReachIn msk R dec Adm net xnet n (V n) r₁) (hro : ReadyOutP R n (V n) r₁ rd)
    (hrep : Reported (V n) rd) (htold : Told (V n)) (hrf : ReadyFacts G (nodeId n) r₁)
    (htb : TermRoom (V n)) :
    ∃ S1, gcLoop (gcFuel S) S = .ok (S1, none) ∧ AntSimD R dec S1 V net xnet ∧
      GlobalOk R S1 net G ∧ RdCtx R.syncOff dec V net xnet G n r₁ rd S1 := by
  obtain ⟨S1, hgc, hs1, hgo1, hx⟩ := ldCtxD_of hmsk hin hpre ha hbat hm hparts hr hro hrep htold hrf htb
  refine ⟨S1, hgc, hs1, hgo1, {
    toLdCtx := hx
    ha := afterOk_loc (SimMask.b1Of_le hmsk) hin.syncOff hx.hnet (nodeOk_liftC hx.hq0 hx.hv) hr.syncOff hro
    hlk := fun k hk => ?_
    hlc := hs1.2.2.1.2.2.2.1
    hxn := xnetOkD_toB1 (R := R.syncOff) hs1.2.2.2.1 }⟩
  have hv := hs1.2.2.2.2 k
  have hvk : (V k).ps.role = .leader := by
    have h := hv.2.1.1
    rw [hk] at h
    exact (roleOf_leader_iff _).mp h.symm
  rw [leader_ct hs1 hvk]
  exact (hv.2.2.2.2.2.2.2.2.1 hvk).1

/-- **The leader part after a sync `ready`** (B2): B1's `LeaderPart` at the new state for its
leaders record, leader log and confirmation; the `Match` facts outside the other nodes' unmade writes
(`AckInX`) from the `mem` kinds' (`memLead_lpWin`, `memLead_lpProp`, `memLead_lpCmt`: they read the
binding's facts and undo records, which `InMemory` keeps), carried to the new state (`rd_ackInX`). -/
theorem readyS_leaderPart {R : RunCfg} {dec : CCDec} {S1 : State} {V : Fin R.N → NodeView}
    {net : List Msg} {xnet : List XMsg} {G : RaftFacts} {n : Fin R.N} {r₁ : RState} {rd : ReadyD}
    {t1 : Int} {vo : Option Str} {L1 : List Entry} {c1 : Int} {ro : List Str} {cf : Confirmed}
    {M : List Fact} {Vs : List VoteRec} {ld : List LeaderRec} {ll : TermFn (List Entry)} {p : Pre}
    {ch : List Entry} {tl : TermFn Int} {vi : SSet} {r : MemResult}
    (hs1 : AntSimD R dec S1 V net xnet) (hx : RdCtx R.syncOff dec V net xnet G n r₁ rd S1)
    (ha : R.md.async = false) (hbat : R.drv.batch = false)
    (hm : (V n).mems = []) (hparts : (V n).parts = [])
    (hok : ReadyOk R dec S1 V net G n ((V n).afterReady r₁ rd) t1 vo L1 c1 ro cf M Vs ld ll p ch tl vi r)
    (hd : ReadyOkD S1 n M p tl) :
    LeaderPartD (readyS S1 n.val t1 vo L1 c1 ro cf M Vs ld ll p ch tl vi r) n ((V n).afterReady r₁ rd) := by
  intro hl
  have hrl1 : r₁.p.role = .leader := hl
  obtain ⟨l1, l2, -, -, l5⟩ := hok.lpart hl
  -- the `Match` facts at `S1`, from the `mem` kinds'
  have hA : (∀ (j : Fin R.N) (k : w64), uint.Z k ≤ uint.Z (matchOf (accepted r₁).p (nodeId j)) →
        plogTermAt (accepted r₁).p.base (accepted r₁).p.log k = some (accepted r₁).p.term →
        AckInX S1 n j (uint.Z (accepted r₁).p.term) (uint.Z k)) ∧
      (∀ j : Fin R.N, j ≠ n → matchOf (accepted r₁).p (nodeId j) = W64 0 ∨
        AckInX S1 n j (uint.Z (accepted r₁).p.term) (uint.Z (matchOf (accepted r₁).p (nodeId j)))) := by
    have hnormF : EntsNormal r₁.full := (hx.ha.facts.conf0 hx.hcc).2.1
    have hk := hx.hk
    cases hk with
    | camp _ _ hr' => cases hrl1.symm.trans hr'
    | grant _ _ _ _ _ _ _ hr' => cases hrl1.symm.trans hr'
    | adopt _ _ _ _ _ hr' => cases hrl1.symm.trans hr'
    | follow hr' => cases hrl1.symm.trans hr'
    | store _ _ _ _ _ hr' => cases hrl1.symm.trans hr'
    | hb _ _ _ _ _ hr' => cases hrl1.symm.trans hr'
    | adoptX _ _ _ _ _ _ _ _ hr' => cases hrl1.symm.trans hr'
    | win src rej mt hvc hsrc hq hlm hL hents hpc =>
      obtain ⟨r', -, -, hok', hrll, hplog, hmo, hct, hT0, hpt⟩ :=
        memOk_win hs1 hx.toLdCtx R.hKpar hnormF src rej mt hvc hsrc hq hlm hL hents hpc
      obtain ⟨-, -, h3, h4, -⟩ := memLead_lpWin (it := default) (i := 0) (P := [])
        hs1 hok' hx.toLdCtx hvc hrll hplog hmo hct hT0 hpt hrl1
      exact ⟨h3, h4⟩
    | prop es hby hvl hne hents hplog hpl hpt hpv hpc =>
      have hnorm : ∀ x ∈ rd.ents, x.Type' = W32 0 := fun x hxe =>
        hnormF x (by rw [hx.hfl, hplog]; exact List.mem_append_right _ hxe)
      obtain ⟨r', -, -, hok', hrll, hmt⟩ :=
        memOk_prop hs1 hx.toLdCtx hnorm es hby hvl hne hents hplog hpl hpt hpv hpc
      obtain ⟨-, -, h3, h4, -⟩ := memLead_lpProp (it := default) (i := 0) (P := [])
        hs1 hok' hx.toLdCtx hvl hrll hmt hplog hpt hrl1
      exact ⟨h3, h4⟩
    | cmt hvl hpl hpt hpv hplog hents hlt hcm hns =>
      obtain ⟨r', -, -, -, hlead, hrll, -⟩ := memOk_cmt hs1 hx.toLdCtx hvl hpl hpt hpv hplog hents hlt hcm hns
      obtain ⟨-, -, h3, h4, -⟩ := memLead_lpCmt (it := default) (i := 0) (P := [])
        hs1 hx.toLdCtx ha hbat hm hparts hvl hpl hpt hplog hlead hrll hrl1
      exact ⟨h3, h4⟩
  refine ⟨l1, l2, fun j k hk hkt => rd_ackInX hs1.1 hok hd (hA.1 j k hk hkt),
    fun j hj => (hA.2 j hj).imp_right (rd_ackInX hs1.1 hok hd), fun _ => ?_⟩
  have hdl : ((V n).afterReady r₁ rd).dur.log = ((V n).afterReady r₁ rd).r.full := by
    rw [hok.hdur]; rfl
  rw [hdl]; exact l5

/-- **A sync, unbatched `ready` over `AntSimD`**, given the node's leader part at the new state: the
checker's prefix one event longer, `AntSimD` and `GlobalOk` after it. -/
theorem readyS_step {msk : SimMask} (hmsk : msk ≤ mskB2) {R : RunCfg} {dec : CCDec} {S : State}
    {V : Fin R.N → NodeView} {net : List Msg} {xnet : List XMsg} {evs : List Event} {G : RaftFacts}
    {n : Fin R.N} {r₁ : RState} {rd : ReadyD} {Adm : List EntryM → CCState → Prop}
    (hin : InMask msk R net xnet) (hpre : SimPreG R dec S V net xnet evs G)
    (ha : R.md.async = false) (hbat : R.drv.batch = false)
    (hm : (V n).mems = []) (hparts : (V n).parts = [])
    (hr : ReachIn msk R dec Adm net xnet n (V n) r₁) (hro : ReadyOutP R n (V n) r₁ rd)
    (hrep : Reported (V n) rd) (htold : Told (V n)) (hrf : ReadyFacts G (nodeId n) r₁)
    (htb : TermRoom (V n)) (hlt : LogTermsLe r₁.p) (hsn : rd.snap = none)
    (hnc2 : r₁.p.term = (V n).dur.term → (V n).dur.vote ≠ W64 0 → r₁.p.vote = (V n).dur.vote) :
    SimStepG R dec evs G
      (evReady (nodeId n) (V n).byE (roleStr rd.pre rd.role) rd.term rd.vote rd.commit rd.ents)
      (setV V n ((V n).afterReady r₁ rd)) net xnet := by
  obtain ⟨S1, hgc, hs1, hgo1, hx⟩ := rdCtxD_of hmsk hin hpre ha hbat hm hparts hr hro hrep htold hrf htb
  have hl := hpre.2.2.1
  obtain ⟨hR, -, hT, hVt, hC, -⟩ := hx.hro
  rw [hR, hT, hVt, hC]
  obtain ⟨t1, vo, L1, c1, ro, cf, M, Vs, ld, ll, p, ch, tl, vi, r, hev, hok⟩ := ready_nonleader hx
    (fun src rej mt hvc hsrc hq hlm hL hents hpc =>
      ready_win hx src rej mt hvc hsrc hq hlm hL hents hpc)
    (fun es hby hvl hne hents hplog hpl hpt hpv hpc =>
      ready_prop hx es hby hvl hne hents hplog hpl hpt hpv hpc)
    (fun hvl hpl hpt hpv hplog hents hlt hcm hns =>
      ready_cmt hx hvl hpl hpt hpv hplog hents hlt hcm hns)
  have hok' : ReadyOk R dec S1 V net G n ((V n).afterReady r₁ rd) t1 vo L1 c1 ro cf M Vs ld ll p ch tl vi
      r := hok.ofSyncOff
  have hd := readyOkD_of hok' hx.hq0
  have hkv : t1 = S1.currentTerm[n.val]! → S1.vote n.val ≠ [] →
      nameOf ((V n).afterReady r₁ rd).ps.vote = S1.vote n.val := by
    intro h1 h2
    have hD := (hs1.2.2.2.2 n).1
    rw [hok.hterm] at h1
    have e : r₁.p.term = (V n).dur.term := uint_Z_inj.mp (by rw [← hD.1]; exact h1)
    rw [hD.2.1] at h2 ⊢
    have hv0 : (V n).dur.vote ≠ W64 0 := fun h => h2 (by rw [h]; unfold nameOf; simp)
    show nameOf r₁.p.vote = _
    rw [hnc2 e hv0]
  have hvD := hs1.2.2.2.2 n
  have hfD := nodeOkD_factsS hvD
  have hcl0 : CandLt (V n).ps := hfD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlt0 : LogTermsLe (V n).ps := hfD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hjo := hvD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbo := (rd_binding hs1 hok' hd ha hbat hkv).1
  have hb := hx.hb
  have hcl : CandLt r₁.p := candLt_reachP hcl0 hlt0 (by have := htb; unfold TermRoom at this; omega) hx.hr
  have hsm : SelfMatchLe (nodeId n) (accepted r₁).p rd.qs :=
    selfMatchLe_ready hfD.selfMatch
      (fun q hq ht => qsD_lead (nodeOkD_qsS hvD q hq) ht) hx.hr hx.hro hx.d7 hx.hv.leadOk.1 hx.hin
      (fun m hm => (hx.hnet.2.2.1 m hm).2.1) hx.hqs
  have hdl : (V n).dur.log = (V n).r.full := by rw [hx.hdn]; rfl
  have huf : UndoFacts R ((V n).afterReady r₁ rd) := by
    intro d hdu
    obtain rfl : (V n).dur = d := Option.some.inj hdu
    refine ⟨by rw [hx.dlog]; exact hx.d9, fun hcc => by rw [hdl]; exact (hx.hv.facts.conf0 hcc).2.1, ?_,
      hfD.bootLen⟩
    have h1 := hok.tge
    rw [hok.hterm, hx.d1] at h1
    rw [hok.hdur, hx.hdn]
    exact h1
  have hbl : BootLen R ((V n).afterReady r₁ rd).dur.log := by
    rw [hok.hdur]; exact (bootLen_ready hro hsn hfD.bootLen : BootLen R r₁.full)
  have hlp' := readyS_leaderPart hs1 hx ha hbat hm hparts hok' hd
  have hw := nodeOkD_ofB1 (w := (V n).afterReady r₁ rd) ha hbat hm hparts (hjo.1 ha).1 (hjo.1 ha).2 huf
    hbo hcl hlt hsm hbl hlp'
    (rd_node_self1 hx.hsh hb.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.1 hx.hv hok)
  exact readyD_finish hpre.1 hgc hs1 hgo1 hl hev hok' hd ha hbat hkv hw

/-- **`antSim_readyS_in`** (`readyS_step`). -/
theorem antSim_readyS_in : antSim_readyS_in.stmt := by
  intro msk hmsk R dec S V net xnet evs G n r₁ rd Adm hin hpre ha hbat hm hparts hr hro _ hsn hrep htold
    hrf hdv htb hlt
  have hnc := readyD_noClash hmsk hin hpre.2.1 ha hbat hm hparts hr hro hrep htb
  have hs := hpre.2.1
  have hd := hs.diskVotes
  have hvc := hs.votesCur
  -- raft's facts with the new views' disk votes (the `Ready`'s vote for node `n`'s)
  have hV'n : setV V n ((V n).afterReady r₁ rd) n = (V n).afterReady r₁ rd := by simp [setV]
  have hV'o : ∀ k, k ≠ n → setV V n ((V n).afterReady r₁ rd) k = V k := fun k hk => by simp [setV, hk]
  have hglob : GlobalOk R S net (plusG (setV V n ((V n).afterReady r₁ rd)) G) := by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hpre.2.2.2
    refine ⟨g1, fun v hv => ?_, g3, g4, g5, g6, g7, g8⟩
    cases hdv' : diskVoteOf V v
    · obtain ⟨a, t, c, hx, h1, h2, h3⟩ := g2 v (certPart_votes.mpr ⟨hv, hdv'⟩)
      refine ⟨a, t, c, plusG_mem hx (clashes_false.mpr fun k e1 e2 e3 => ?_), h1, h2, h3⟩
      simp only at e1 e2 ⊢
      subst e1
      obtain ⟨c1, c2⟩ := hvc k v hv h1
      by_cases hk : k = n
      · subst hk
        rw [hV'n] at e2 e3 ⊢
        change t = r₁.p.term at e2
        change r₁.p.vote ≠ W64 0 at e3
        change c = r₁.p.vote
        have hle := hnc.1
        rw [← e2, (hd k).1.symm.trans rfl] at hle
        have ht : v.term = S.currentTerm[k.val]! := by
          rw [h2, (hd k).1]; rw [h2, (hd k).1] at c1; have := hnc.1; rw [← e2] at this; omega
        obtain ⟨c3, c4⟩ := c2 ht
        rw [h3, (hd k).2] at c4
        have hcd := nameOf_inj c4
        have hv0 : (V k).dur.vote ≠ W64 0 := fun h => c3 (by rw [(hd k).2, h]; unfold nameOf; simp)
        have et : r₁.p.term = (V k).dur.term := by
          rw [← e2]; apply uint_Z_inj.mp; rw [← h2, ht, (hd k).1]
        rw [hcd, hnc.2 et hv0]
      · rw [hV'o k hk] at e2 e3 ⊢
        have ht : v.term = S.currentTerm[k.val]! := by rw [h2, (hd k).1, e2]
        have := (c2 ht).2
        rw [h3, (hd k).2] at this
        exact nameOf_inj this
    · obtain ⟨j, rfl⟩ := diskVoteOf_iff.mp hdv'
      by_cases h0 : (V j).dur.vote = W64 0
      · exfalso
        have ht : (diskVote V j).term = S.currentTerm[j.val]! := (hd j).1.symm
        have := ((hvc j _ hv rfl).2 ht).1
        rw [(hd j).2, h0] at this
        exact this (by unfold nameOf; simp)
      by_cases hj : j = n
      · subst hj
        have hx := hdv h0
        refine ⟨nodeId j, (V j).dur.term, (V j).dur.vote,
          plusG_mem hx (clashes_false.mpr fun k e1 e2 e3 => ?_), rfl, rfl, rfl⟩
        simp only at e1 e2 ⊢
        obtain rfl : j = k := nodeId_inj e1
        rw [hV'n] at e2 e3 ⊢
        change (V j).dur.term = r₁.p.term at e2
        change (V j).dur.vote = r₁.p.vote
        exact (hnc.2 e2.symm h0).symm
      · have e : diskVote V j = diskVote (setV V n ((V n).afterReady r₁ rd)) j := by
          unfold diskVote; rw [hV'o j hj]
        refine ⟨nodeId j, (V j).dur.term, (V j).dur.vote, ?_, rfl, rfl, rfl⟩
        have := plusG_disk (V := setV V n ((V n).afterReady r₁ rd)) (G := G) j (by rw [hV'o j hj]; exact h0)
        rw [hV'o j hj] at this; exact this
  have hrfG : ReadyFacts (plusG (setV V n ((V n).afterReady r₁ rd)) G) (nodeId n) r₁ :=
    ⟨hrf.1, hrf.2.1, hrf.2.2.1, hrf.2.2.2.1, hrf.2.2.2.2, fun hv0 => by
      have := plusG_disk (V := setV V n ((V n).afterReady r₁ rd)) (G := G) n (by rw [hV'n]; exact hv0)
      rw [hV'n] at this; exact this⟩
  have hpreG : SimPreG R dec S V net xnet evs (plusG (setV V n ((V n).afterReady r₁ rd)) G) :=
    ⟨hpre.1, hs, plusG_laws hpre.2.2.1, hglob⟩
  exact simStepD_of_G (readyS_step hmsk hin hpreG ha hbat hm hparts hr hro hrep htold hrfG htb hlt hsn
    (fun e h => hnc.2 e h)) (fun _ => rfl)

end readyS

end AntSim
end EtcdGrove
end Perennial
