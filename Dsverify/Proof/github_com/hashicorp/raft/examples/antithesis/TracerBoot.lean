/-
Lean-first (no Rocq counterpart).

# #68 H2b: the deployment's `bootLaw` (helper bt, 2026-11-30)

The boot report of server `i` (`Tracer.Boot`, before `NewRaft`), over the report state `antRV`, from the
report protocol's invariant (`antInv`) alone:

* the law's premise `bootP g` (`ServerDefs.lean`): the stores hold the bootstrapped contents (the log the
  configuration entry `g` at `1`, the stable store `sstBoot`) and the log store's first index is `1`
  (`InmemStore`'s `lowIndex`, which its client view `inmemLogsLo` keeps), so the event reported is node `i`'s
  boot at its bootstrapped view, `bootEv i (bootV g)` (`bootEv_eq`);
* the law's one-shot piece: the boot ticket (the taken counter's other half, `Proto/Defs.lean`'s `tkA`) and the
  caller's `Rest`: the ticket finds the node unbooted, hence idle at `0` at its bootstrapped view
  (`ant_registerBoot`), and a second boot impossible;
* the boot's acceptance is `sim_boot.law` (the collector's take: `node_take`'s boot case; the node not ready,
  `ReadyOk`), which mints the node's readiness `Tok.ready`, the law's `Q` with `Rest`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerInv
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerTx
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.ServerDefs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI HraftCheck HraftSim HraftCollect HraftTrace
open github_com.hashicorp.raft github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.examples.antithesis (bootP sstBoot)

section ev
variable [GooseExts]

/-- **The boot report of the bootstrapped stores** is node `i`'s boot at its bootstrapped view. -/
theorem bootEv_eq (i : SID) (g : PEntry) (hg1 : g.term = 1) :
    atNode (nameOf i) (evBootV ((sstBoot.ints.lookup (go!"CurrentTerm" : List w8)).getD (W64 0))
      ((sstBoot.ints.lookup (go!"LastVoteTerm" : List w8)).getD (W64 0))
      (nameV ((sstBoot.bytes.lookup (go!"LastVoteCand" : List w8)).getD [])) (W64 1)
      (LogAbs.empty.store 1 [g]).hi (bootLastTerm (LogAbs.empty.store 1 [g]))) = bootEv i (bootV g) := by
  have h1 : sstBoot.ints.lookup (go!"CurrentTerm" : List w8) = some (W64 1) := by unfold sstBoot; simp
  have h2 : sstBoot.ints.lookup (go!"LastVoteTerm" : List w8) = none := by unfold sstBoot; simp
  have h3 : sstBoot.bytes.lookup (go!"LastVoteCand" : List w8) = none := by unfold sstBoot; simp
  have hhi : (LogAbs.empty.store 1 [g]).hi = W64 1 := by simp [LogAbs.store, LogAbs.empty]
  have hlt : bootLastTerm (LogAbs.empty.store 1 [g]) = W64 1 := by
    unfold bootLastTerm
    rw [hhi, if_neg (by decide), github_com.hashicorp.raft.genesisStore_lookup]
    simp [hg1]
  have hl : lastTerm [g] = 1 := by
    unfold lastTerm
    rw [List.length_singleton, termAt_of_ent (e := g) (by simp [ent]), hg1]
  rw [h1, h2, h3, hhi, hlt]
  simp only [Option.getD, bootEv, bootV, atNode, evBootV, evBoot, hl, List.length_singleton]
  simp [nameV, nameOf]

end ev

section fits
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **A boot report fits** (its vote's name of at most 68 bytes). -/
theorem repFits_boot (sc : SinkCtx GF) (r : Nat) (t vt f l lt : w64) (vf : Str) (hn : sc.name.length ≤ 68)
    (hv : vf.length ≤ 68) : repFits (repOf sc r (evBootV t vt vf f l lt)) := by
  apply repFits_name sc r _ rfl
  have he : (go!"boot" : List w8).length ≤ 16 := by decide
  simp only [evBoundN, evBootV, List.length_nil, logN, entN, List.map_nil, List.sum_nil]
  omega

end fits

section law
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- **The deployment's `bootLaw`** at server `i` (its sink `antSCV`): from the boot ticket and the caller's
`Rest`, the boot report (`ant_registerBoot`), acknowledged and claimed (`antV_ack`); the caller gets the node's
readiness and `Rest` back. -/
theorem ant_bootLaw (ac : AntCtx GF) (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (hsz : AntSizes ac) (hg1 : ac.γg.g.term = 1) (tc : TracerCtx GF)
    (hsc : tc.sc = antSCV ac γa γr k i) (Rest : IProp GF) :
    antInv ac ⊢ bootLaw tc (bootP ac.γg.g) iprop(Rest ∗ monoNatAuthOwn (ac.γ.tk i) (1 : Qp).half 0)
      iprop(tokF ac.γ (.ready (nameOf i)) ∗ Rest) := by
  iintro #Hinv
  unfold bootLaw
  iintro !> %A %B %first %r %hP ⟨HRest, Hbt⟩
  obtain ⟨rfl, rfl, rfl⟩ := hP
  rw [hsc]
  have hev := bootEv_eq i ac.γg.g hg1
  iunfold emitStep
  rw [antSCV_R]
  iintro HR Hrc
  iunfold antRV at HR
  icases HR with ⟨%v, Hidle, Hrs, Harm, Hrole, %hann, -, #Hvt, Happ, Hvf, Hxv⟩
  ihave ⟨%hb, Hrs⟩ := receipt_add_one_lt r $$ [Hrc Hrs]
  · iframe Hrc Hrs
  imod ant_registerBoot ac ⊤ CoPset.subseteq_top k i r v hik $$ [Hinv Hidle Hbt] with ⟨%hrv, Hw, Hsent⟩
  · iframe Hinv Hidle Hbt
  obtain ⟨rfl, rfl⟩ := hrv
  imodintro
  isplitr
  · ipureintro
    refine ⟨by omega, repFits_boot _ _ _ _ _ _ _ _ (antSCV_name ac hsz γa γr k i hik) ?_⟩
    simp [sstBoot, nameV]
  isplitl [Hsent]
  · simp only [antSCV, antProto]
    have hn : uint.nat (W64 ((k + 1 : Nat) : Int)) = k + 1 := by word
    rw [hn, hev]
    iexact Hsent
  iintro #Hok
  ihave Hw : waitTokC ac i (0 + 1) (atNode (nameOf i) (evBootV
      ((sstBoot.ints.lookup (go!"CurrentTerm" : List w8)).getD (W64 0))
      ((sstBoot.ints.lookup (go!"LastVoteTerm" : List w8)).getD (W64 0))
      (nameV ((sstBoot.bytes.lookup (go!"LastVoteCand" : List w8)).getD [])) (W64 1)
      (LogAbs.empty.store 1 [ac.γg.g]).hi (bootLastTerm (LogAbs.empty.store 1 [ac.γg.g]))))
      (bootV ac.γg.g) [Tok.ready (nameOf i)] cpNone $$ [Hw]
  · rw [hev]; iexact Hw
  imod antV_ack ac γa γr k i hik hk 0 _ (bootV ac.γg.g) [Tok.ready (nameOf i)] cpNone $$ [Hinv Hw Hok]
    with ⟨Hidle, #Hnt, -⟩
  · iframe Hinv Hw Hok
  imodintro
  dsimp only
  isplitl [Hidle Hrs Harm Hrole Happ Hvf Hxv]
  · iunfold antRV
    iexists bootV ac.γg.g
    iframe Hidle Hrs Harm Hrole Hvt Happ Hvf Hxv
    isplitr
    · ipureintro; exact hann
    ipureintro; exact ⟨Nat.le_refl 1, by show (1 : Nat) < 2 ^ 63; decide⟩
  · iframe HRest
    iapply tokSet_elem _ _ _ List.mem_cons_self
    iexact Hnt

end law

end HraftAnt
end EtcdGrove
end Perennial
