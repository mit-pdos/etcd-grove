/-
Lean-first (no Rocq counterpart).

# Parity B2: a sync, unbatched `ready` over `AntSimD` (`readyS_step`)

A reported `Ready` of a node with no write queued and no split write in progress, in a sync,
unbatched run: its context (`rdCtxD_of`: `ldCtxD_of` for the run with the driver modes off, the new
view's kind-independent fields `afterOk_loc`, the leaders' own records, C4's announced commits), B1's
kind proofs (`ready_nonleader` with `ready_win`, `ready_prop`, `ready_cmt`: `Ready`'s evaluation and
`ReadyOk`, node-local since Sim round 25), the node's B2 part at the new state (`nodeOkD_ofB1` of B1's
`rd_node_self1`), then `ready_relD` (#33 parity B2, Sim round 25). The node's leader part at the new
state is a premise (`LeaderPartD`; a non-leader's holds trivially).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.ReadyRelD
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.ReadyAll
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.CandLt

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
    (hin : InMask msk R net xnet) (hpre : SimPreD R dec S V net xnet evs G)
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

/-- **A sync, unbatched `ready` over `AntSimD`**, given the node's leader part at the new state: the
checker's prefix one event longer, `AntSimD` and `GlobalOk` after it. -/
theorem readyS_step {msk : SimMask} (hmsk : msk ≤ mskB2) {R : RunCfg} {dec : CCDec} {S : State}
    {V : Fin R.N → NodeView} {net : List Msg} {xnet : List XMsg} {evs : List Event} {G : RaftFacts}
    {n : Fin R.N} {r₁ : RState} {rd : ReadyD} {Adm : List EntryM → CCState → Prop}
    (hin : InMask msk R net xnet) (hpre : SimPreD R dec S V net xnet evs G)
    (ha : R.md.async = false) (hbat : R.drv.batch = false)
    (hm : (V n).mems = []) (hparts : (V n).parts = [])
    (hr : ReachIn msk R dec Adm net xnet n (V n) r₁) (hro : ReadyOutP R n (V n) r₁ rd)
    (hrep : Reported (V n) rd) (htold : Told (V n)) (hrf : ReadyFacts G (nodeId n) r₁)
    (htb : TermRoom (V n)) (hlt : LogTermsLe r₁.p) (hnl : rd.role ≠ .leader) :
    SimStepD R dec evs G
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
  have hvD := hs1.2.2.2.2 n
  have hfD := nodeOkD_factsS hvD
  have hcl0 : CandLt (V n).ps := hfD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlt0 : LogTermsLe (V n).ps := hfD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hjo := hvD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbo := (rd_binding hs1 hok' hd).1
  have hb := hx.hb
  have hcl : CandLt r₁.p := candLt_reachP hcl0 hlt0 (by have := htb; unfold TermRoom at this; omega) hx.hr
  have hsm : SelfMatchLe (nodeId n) (accepted r₁).p rd.qs :=
    selfMatchLe_ready hfD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (fun q hq ht => qsD_lead (nodeOkD_qsS hvD q hq) ht) hx.hr hx.hro hx.d7 hx.hv.leadOk.1 hx.hin
      (fun m hm => (hx.hnet.2.2.1 m hm).2.1) hx.hqs
  have hdl : (V n).dur.log = (V n).r.full := by rw [hx.hdn]; rfl
  have huf : UndoFacts R ((V n).afterReady r₁ rd) := by
    intro d hdu
    obtain rfl : (V n).dur = d := Option.some.inj hdu
    refine ⟨by rw [hx.dlog]; exact hx.d9, fun hcc => by rw [hdl]; exact (hx.hv.facts.conf0 hcc).2.1, ?_⟩
    have h1 := hok.tge
    rw [hok.hterm, hx.d1] at h1
    rw [hok.hdur, hx.hdn]
    exact h1
  have hlp' : LeaderPartD (readyS S1 n.val t1 vo L1 c1 ro cf M Vs ld ll p ch tl vi r) n
      ((V n).afterReady r₁ rd) :=
    leaderPartD_nonleader (by show r₁.p.role ≠ .leader; rw [← hR]; exact hnl)
  have hw := nodeOkD_ofB1 (w := (V n).afterReady r₁ rd) ha hbat hm hparts (hjo.1 ha).1 (hjo.1 ha).2 huf
    hbo hcl hlt hsm hlp'
    (rd_node_self1 hx.hsh hb.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.1 hx.hv hok)
  exact readyD_finish hpre.1 hgc hs1 hgo1 hl hev hok' hd ha hbat hw

end readyS

end AntSim
end EtcdGrove
end Perennial
