/- Lean-first (no Rocq counterpart).

vr's top-level result (`Vr/Spec/github_com/tangledbytes/go_vsr/examples/vsrnet/TopLevelRobustness.lean`),
proved over every deployment `d`, as hraft's: a well-formed `d` (`d.WF`, made the class
`VsrWire.Cfg`) by the bridge from the deployment's start (the registry, `d`'s addresses unset:
`robust_of_distProtoRB`; the network's initial state from `Robust`'s own premises, the addresses
distinct and valid from `d.WF`), vr's start (`vr_start`: the ghost layer, the addresses' protocols,
remote's slot map with the serve addresses' call budgets, its pending library over the abstract
state, every machine's share), and each machine's program from its share (`ProgsLinked.lean`:
`vsrnet`'s first-run boot, the deployment's literal, the entry point's spec over the links,
`Link.lean`, at the model's decoder `decRepModel`, `jsonHypsModel`, of its heap); a malformed one by
the same bridge at no address, every machine returning after its check (`wp_*Prog_bad`).
-/
module

public import Vr.Spec.github_com.tangledbytes.go_vsr.examples.vsrnet.TopLevelRobustness
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.Link
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.ProgsLinked
public import Net.Statement.DistBridge
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.Shared

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Robustness
open VsrModel VsrGhost

namespace github_com.tangledbytes.go_vsr.examples.vsrnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote github_com.tangledbytes.go_vsr
open github_com.mit_pdos.etcd_grove.examples.lib.remote.counter (remoteGF)

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasReflect
  GooseGlobalGS.gooseInvGS

/-- **vr, over every deployment** (see the statement's file). -/
theorem vr_robust : vr_robust.spec := by
  intro gctx lctx sem s0 d σ g threads hfresh hg hl
  have hnetG : (extGlobal netExt g.globalWorld).init := hg.1
  have hnetL : ∀ m ∈ vr_dist.machines d σ, (extLocal netExt m.2.world).init :=
    fun m hm => (hl m (by simpa using hm)).1
  by_cases hD : d.WF
  · letI vcfg : VsrWire.Cfg := ⟨d, hD⟩
    refine robust_of_distProtoRB (GF := remoteGF) d.addrs (vr_dist.machines d σ) g threads
      remoteStepBound ?_ ⟨hD.nodup, hD.ok, hnetG, hnetL⟩ hfresh hg hl
    intro G π hrb
    iintro #Hreg Hs
    imod vr_start (GF := remoteGF) (G := G) $$ Hreg Hs with ⟨%ρ, %γ, %γp, Ho, Hcs, Hss⟩
    imodintro
    iexists vrPs (G := G) (ρ := ρ) γ γp d.clients.length
    isplitr
    · ipureintro
      intro i m hm hG hGG hctx _
      obtain ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
      dsimp only at hGG hctx
      subst hGG hctx
      letI hG : HeapGS .hasLC remoteGF := ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩
      letI := encoding.json.decRepModel (hG := hG)
      have hJ := EtcdGrove.vr.jsonHypsModel (GF := remoteGF) (hG := hG)
      letI := encoding.json.encRepModel (hG := hG)
      rcases vr_dist.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨k, hk, rfl, rfl⟩
      · simp only [vrPs, ↓reduceIte]
        iintro HP Hgs
        iapply (wp_orchProg (ρ := ρ) EtcdGrove.vr.wp_Orch γ γp hrb) $$ HP Hgs
      · simp only [vrPs]
        rw [if_neg (by omega), if_pos (by omega), show 1 + c - 1 = c by omega]
        iintro HP Hgs
        iapply (wp_clientProg (ρ := ρ) (EtcdGrove.vr.wp_Client hJ) γ c hc) $$ HP Hgs
      · simp only [vrPs]
        rw [if_neg (by omega), if_neg (by omega),
          show 1 + d.clients.length + k - 1 - d.clients.length = k by omega]
        iintro HP Hgs
        iapply (wp_serverProg (EtcdGrove.vr.wp_Server hJ) γ k hk) $$ HP Hgs
    · iapply vrPs_split (G := G) (ρ := ρ) γ γp σ
      iframe Ho Hcs Hss
  · refine robust_of_distProtoRB (GF := remoteGF) [] (vr_dist.machines d σ) g threads
      remoteStepBound ?_ ⟨List.nodup_nil, by simp, hnetG, hnetL⟩ hfresh hg hl
    intro G π hrb
    iintro - -
    imodintro
    iexists fun _ => (iprop(True) : IProp remoteGF)
    isplitr
    · ipureintro
      intro i m hm hG hGG hctx _
      obtain ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
      dsimp only at hGG hctx
      subst hGG hctx
      letI hG : HeapGS .hasLC remoteGF := ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩
      rcases vr_dist.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨k, hk, rfl, rfl⟩
      · iintro - Hgs
        iapply (wp_orchProg_bad EtcdGrove.vr.wp_WellFormed d hD) $$ Hgs
      · iintro - Hgs
        iapply (wp_clientProg_bad EtcdGrove.vr.wp_WellFormed d hD c) $$ Hgs
      · iintro - Hgs
        iapply (wp_serverProg_bad EtcdGrove.vr.wp_WellFormed d hD k) $$ Hgs
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp remoteGF)) (fun _ _ _ => BI.true_intro))
      iempintro

#print axioms vr_robust

end github_com.tangledbytes.go_vsr.examples.vsrnet
end Perennial
