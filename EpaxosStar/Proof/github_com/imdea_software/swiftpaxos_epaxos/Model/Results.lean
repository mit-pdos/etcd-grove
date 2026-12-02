/-
**M2's results: the EPaxos\* model's invariant** (notes/epaxos-optimized-quorum-plan.md §10.4, §11).

For every configuration `EpN` (`n ≥ 2f + 1`, `n + 1 ≥ 2e + f`, `e ≤ f`) and every command type with
the command laws (`LawfulEpCmd`: `conflict` symmetric and covered by `updateAttributes`'s branches,
`noop` a Nop), every reachable system of the model (`Sys.lean`'s `Step`s from `Sys.init`):

* `epaxosStar_model_safe`: Agreement (one value per committed instance, App. D Inv. 1) and
  Visibility (two committed non-Nop conflicting instances: one is in the other's deps, Inv. 2);
* `epaxosStar_inv`: all 19 conjuncts of `InvDefs.lean`'s `Inv`.

Paxos safety, Agreement, `ackSound` and Visibility come from `safety_of_just` (FastGuard.lean) with
`JustInv` (Just.lean) and `FX` (FastExcl.lean) of every reachable system; the other conjuncts from
their `_reachable` theorems. A linking module (`etc/tier-check.py`): it only collects.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.FastGuard
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.FastExcl
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Just
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.OriginInv

@[expose] public section

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

/-- **EPaxos\* model safety**: every reachable system satisfies Agreement and Visibility. -/
theorem epaxosStar_model_safe {C : Type} [DecidableEq C] [EpCmd C] [LawfulEpCmd C] [EpN] :
    ∀ S : Sys C, Reachable S → agreement S ∧ visibility S := by
  intro S hR
  obtain ⟨-, -, hag, -, hvis⟩ := safety_of_just justInv_reachable fx_reachable S hR
  exact ⟨hag, hvis⟩

/-- **The invariant**: every reachable system satisfies all of `Inv`. -/
theorem epaxosStar_inv {C : Type} [DecidableEq C] [EpCmd C] [LawfulEpCmd C] [EpN] :
    ∀ S : Sys C, Reachable S → Inv S := by
  intro S hR
  obtain ⟨hc, hf, hag, hack, hvis⟩ := safety_of_just justInv_reachable fx_reachable S hR
  exact { agreement := hag, visibility := hvis,
          preAcceptOnce := preAcceptOnce_reachable S hR,
          stableDecided := stableDecided_reachable S hR,
          abalDecided := abalDecided_reachable S hR,
          keepsPayload := keepsPayload_reachable S hR,
          initUnique := initUnique_reachable S hR,
          regCovers := regCovers_reachable S hR,
          fastSeen := fastSeen_reachable S hR,
          preAcceptsCover := preAcceptsCover_reachable S hR,
          chosenSafe := hc, fastSafe := hf,
          decidedOrigin := decidedOrigin_reachable S hR,
          validateFinds := validateFinds_reachable S hR,
          waitingExcludesFast := waitingExcludesFast_reachable S hR,
          ackSound := hack,
          stateRecorded := stateRecorded_reachable S hR,
          ownRowFresh := ownRowFresh_reachable S hR,
          ballotsOwned := ballotsOwned_reachable S hR }

#print axioms epaxosStar_model_safe
#print axioms epaxosStar_inv

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
